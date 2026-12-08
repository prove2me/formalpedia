-- Prove2me | solution 1 for CausalFailureRank.infinite_rank
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-08T16:08:56.961929+00:00
-- url     : https://prove2.me/submissions/b7d68ae3-dc58-4596-b0d4-dc9dde4bf1fe

import Definitions.hex_80.hex_2c.Def_CausalFailureRank_coefficient
import Definitions.hex_b8.hex_c0.Def_CausalFailureRank_step
import Definitions.hex_3b.hex_53.Def_CausalFailureRank_refController
import Definitions.hex_df.hex_bf.Def_CausalFailureRank_V
import Definitions.hex_4e.hex_13.Def_CausalFailureRank_J
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

section

open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace InfiniteRankPK
variable {N q : ℕ}

theorem obsAt_append (I : Instance N q) (i : Fin N) (h k : History I) :
    obsAt I i (h ++ k) = obsAt I i h ++ obsAt I i k := by
  induction h with
  | nil => rfl
  | cons e h ih =>
    cases e <;> simp only [List.cons_append,obsAt] <;> try exact ih
    split <;> simp only [List.cons_append,ih]

theorem obsAt_none_of_old (I : Instance N q) (i : Fin N) (h : History I)
    (H : ∀ y : I.α i, Event.obs i y ∉ h) : obsAt I i h = [] := by
  induction h with
  | nil => rfl
  | cons e h ih =>
    have htail : ∀ y : I.α i, Event.obs i y ∉ h := by
      intro y hy
      exact H y (List.mem_cons_of_mem _ hy)
    cases e <;> simp only [obsAt]
    case obs j y =>
      split
      · rename_i hji
        subst j
        exact (H y (List.mem_cons_self ..)).elim
      · exact ih htail
    all_goals exact ih htail

theorem refMemory_append (I : Instance N q) (m : RefMemory q) (h k : History I) :
    (h ++ k).foldl (refUpdate I) m = k.foldl (refUpdate I) (h.foldl (refUpdate I) m) :=
  List.foldl_append

theorem refUpdate_stage_mono (I : Instance N q) (m : RefMemory q) (e : Event I) :
    m.stage ≤ (refUpdate I m e).stage := by
  cases e <;> simp only [refUpdate] <;> try omega <;> try exact le_rfl
  split <;> dsimp only <;> omega

theorem refFold_stage_mono (I : Instance N q) (m : RefMemory q) (h : History I) :
    m.stage ≤ (h.foldl (refUpdate I) m).stage := by
  induction h generalizing m with
  | nil => exact le_rfl
  | cons e h ih =>
    exact (refUpdate_stage_mono I m e).trans (ih (refUpdate I m e))

noncomputable def refActionCore (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q)) (cap : Option (Fin N → ℕ))
    (m : RefMemory q) (h : History I) : Action N q :=
  if hi : m.stage < N then
    let i : Fin N := ⟨m.stage, hi⟩
    if m.awaiting then
      if db I i m.R = 0 then .stop
      else
        match sel i m.R with
        | some t => .commit t
        | none => .stop
    else if rank I i.val m.R = ⊤ then .write false
    else
      match sprtRule I i (target I i m.R m.r) (obsAt I i h) with
      | some b => .write b
      | none =>
          match cap with
          | some Q => if (obsAt I i h).length < Q i then .review else .stop
          | none => .review
  else .stop

theorem refAction_restart (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q)) (cap : Option (Fin N → ℕ))
    (i₀ i : ℕ) (R₀ R : Finset (Fin q)) (r₀ r : ℝ) (h k : History I)
    (hm : h.foldl (refUpdate I) ⟨i₀,R₀,r₀,none,false⟩ = ⟨i,R,r,none,false⟩)
    (hold : ∀ j : Fin N, i ≤ j.val → obsAt I j h = []) :
    refAction I sel cap i₀ R₀ r₀ (h++k) = refAction I sel cap i R r k := by
  change refActionCore I sel cap ((h++k).foldl (refUpdate I) ⟨i₀,R₀,r₀,none,false⟩) (h++k) =
    refActionCore I sel cap (k.foldl (refUpdate I) ⟨i,R,r,none,false⟩) k
  rw [List.foldl_append,hm]
  let m := k.foldl (refUpdate I) ⟨i,R,r,none,false⟩
  have H : i ≤ m.stage := refFold_stage_mono I ⟨i,R,r,none,false⟩ k
  change refActionCore I sel cap m (h++k) = refActionCore I sel cap m k
  unfold refActionCore
  split
  next hi =>
    have hobs : obsAt I ⟨m.stage,hi⟩ (h++k) = obsAt I ⟨m.stage,hi⟩ k := by
      rw [obsAt_append,hold _ H,List.nil_append]
    simp only [hobs]
  next hi => rfl

end InfiniteRankPK
end CausalFailureRank

end
open CausalFailureRank.InfiniteRankPK

section

open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace InfiniteRankPK
variable {N q : ℕ}

theorem target_pos_le_quarter (I : Instance N q) (i : Fin N) (R : Finset (Fin q))
    (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1/4) :
    0 < target I i R r ∧ target I i R r ≤ 1/4 := by
  unfold target
  split
  · constructor <;> linarith
  · unfold pj
    refine ⟨by positivity,?_⟩
    apply (div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)).mpr
    nlinarith [show (0 : ℝ) ≤ B (db I i R).toNat r by positivity]

theorem reference_bad_risk_range (r p : ℝ) (hr : 0 < r) (hp : 0 < p) :
    0 < min (1/4) (r/(2*p)) ∧ min (1/4) (r/(2*p)) ≤ 1/4 :=
  ⟨lt_min (by norm_num) (div_pos hr (mul_pos (by norm_num) hp)),min_le_left _ _⟩

theorem reference_good_or_abort (r e : ℝ) (hr : 0 ≤ r) (he : 0 ≤ e) (h : e ≤ r/2) :
    (1-e)*(r/2)+e ≤ r := by
  nlinarith [mul_nonneg he hr]

theorem reference_good_or_recover (r p e : ℝ) (hr : 0 ≤ r) (hp : 0 < p)
    (he : 0 ≤ e) (h : e ≤ p) :
    (1-e)*(r/2)+e*min (1/4) (r/(2*p)) ≤ r := by
  have hc : 0 ≤ min (1/4 : ℝ) (r/(2*p)) := le_min (by norm_num)
    (div_nonneg hr (mul_nonneg (by norm_num) hp.le))
  have H := mul_le_mul_of_nonneg_right h hc
  have H' := mul_le_mul_of_nonneg_left (min_le_right (1/4) (r/(2*p))) hp.le
  have E : p*(r/(2*p)) = r/2 := by field_simp [hp.ne']
  rw [E] at H'
  nlinarith [mul_nonneg he hr]

end InfiniteRankPK
end CausalFailureRank

end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace InfiniteRankPK
variable {N q : ℕ}

theorem native_step_stage_mono (I : Instance N q) (κ : Contract) (caps : Caps N)
    (ω : Sample I) (st : State I) (a : Action N q) :
    st.stage ≤ (step I κ caps ω st a).stage := by
  unfold step
  split
  · exact le_rfl
  · cases a <;> simp only [State.atStage] <;> repeat' first | split |
      aesop (add simp [State.halt,State.advance])

theorem native_step_tape_local (I : Instance N q) (κ : Contract) (caps : Caps N)
    (ω ω' : Sample I) (st : State I) (a : Action N q)
    (he : ∀ i : Fin N, i.val = st.stage → ω i = ω' i) :
    step I κ caps ω st a = step I κ caps ω' st a := by
  have hh (h : st.stage < N) : ω ⟨st.stage,h⟩ = ω' ⟨st.stage,h⟩ := he _ rfl
  unfold step
  cases a <;> simp [State.atStage,hh]

theorem native_run_stage_mono (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (st : State I) (ω : Sample I) (k : ℕ) :
    st.stage ≤ (runFrom I κ caps π st ω k).stage := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (native_step_stage_mono I κ caps ω _ _)

theorem native_run_tape_suffix (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (st : State I) (ω ω' : Sample I) (k : ℕ)
    (he : ∀ i : Fin N, st.stage ≤ i.val → ω i = ω' i) :
    runFrom I κ caps π st ω k = runFrom I κ caps π st ω' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [runFrom, ← ih]
    apply native_step_tape_local
    intro i hi
    apply he i
    exact (native_run_stage_mono I κ caps π st ω k).trans_eq hi.symm

noncomputable def nativePenalty (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (st : State I) (lam : ℝ) (ω : Sample I) : ℝ≥0∞ :=
    obsBillFrom I κ caps π st ω + ENNReal.ofReal lam * (if SuccessFrom I κ caps π st ω then 0 else 1)

theorem native_penalty_suffix (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (st : State I) (lam : ℝ) (ω ω' : Sample I)
    (he : ∀ i : Fin N, st.stage ≤ i.val → ω i = ω' i) :
    nativePenalty I κ caps π st lam ω = nativePenalty I κ caps π st lam ω' := by
  have H (k) := native_run_tape_suffix I κ caps π st ω ω' k he
  have E : SuccessFrom I κ caps π st ω ↔ SuccessFrom I κ caps π st ω' := by
    simp only [SuccessFrom,H]
  by_cases hs : SuccessFrom I κ caps π st ω'
  · simp only [nativePenalty,if_pos hs,if_pos (E.mpr hs),obsBillFrom,H]
  · simp only [nativePenalty,if_neg hs,if_neg (fun h => hs (E.mp h)),obsBillFrom,H]

end InfiniteRankPK
end CausalFailureRank

end

section
open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false
namespace CausalFailureRank
namespace InfiniteRankPK
variable {N q : ℕ}

theorem event_obs_le_charge {I : Instance N q} (e : Event I) : e.obsCharge ≤ e.charge := by
  cases e <;> simp [Event.charge,Event.obsCharge,I.f_nonneg]

theorem step_history_append (I : Instance N q) (κ : Contract) (caps : Caps N) (ω : Sample I)
    (st : State I) (a : Action N q) : ∃ es, (step I κ caps ω st a).history = st.history ++ es := by
  unfold step
  split
  · exact ⟨[],by simp⟩
  · cases a <;> simp only [State.atStage] <;> repeat' first | split | aesop (add simp [State.halt,State.advance,List.append_assoc])

theorem run_history_append (I : Instance N q) (κ : Contract) (caps : Caps N) (ω : Sample I)
    (st : State I) (π : History I → Action N q) (n : ℕ) :
    ∃ es, (runFrom I κ caps π st ω n).history = st.history ++ es := by
  induction n with
  | zero => exact ⟨[],by simp [runFrom]⟩
  | succ n ih =>
    obtain ⟨es,he⟩ := ih
    obtain ⟨es',he'⟩ := step_history_append I κ caps ω (runFrom I κ caps π st ω n)
      (π (runFrom I κ caps π st ω n).history)
    refine ⟨es++es',?_⟩
    rw [runFrom,he',he,List.append_assoc]

theorem obsBillFrom_le_billFrom (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (st : State I) (ω : Sample I) :
    obsBillFrom I κ caps π st ω ≤ billFrom I κ caps π st ω := by
  unfold obsBillFrom billFrom
  apply iSup_mono
  intro n
  obtain ⟨es,he⟩ := run_history_append I κ caps ω st π n
  rw [he,List.map_append,List.map_append,List.sum_append,List.sum_append,add_sub_cancel_left,add_sub_cancel_left]
  apply ENNReal.ofReal_le_ofReal
  clear he
  induction es with
  | nil => simp
  | cons e es ih => exact add_le_add (event_obs_le_charge e) ih

end InfiniteRankPK
end CausalFailureRank
end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace InfiniteRankPK
variable {N q : ℕ}

theorem native_run_add (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (st : State I) (ω : Sample I) (k l : ℕ) :
    runFrom I κ caps π st ω (k+l) =
      runFrom I κ caps π (runFrom I κ caps π st ω k) ω l := by
  induction l with
  | zero => rfl
  | succ l ih => exact congrArg (fun t : State I => step I κ caps ω t (π t.history)) ih

theorem native_step_terminal (I : Instance N q) (κ : Contract) (caps : Caps N)
    (ω : Sample I) (st : State I) (a : Action N q) (hterm : st.stage = N)
    (hgood : st.wrong = ∅) :
    (step I κ caps ω st a).stage = N ∧ (step I κ caps ω st a).wrong = ∅ := by
  unfold step
  split
  · exact ⟨hterm,hgood⟩
  · cases a <;> simp [State.atStage,hterm,State.halt,hgood]
    split
    · split <;> simp [hterm,hgood,State.halt]
    · simp [hterm,hgood,State.halt]

theorem native_run_terminal (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (st : State I) (ω : Sample I) (l : ℕ)
    (hterm : st.stage = N) (hgood : st.wrong = ∅) :
    (runFrom I κ caps π st ω l).stage = N ∧ (runFrom I κ caps π st ω l).wrong = ∅ := by
  induction l with
  | zero => exact ⟨hterm,hgood⟩
  | succ l ih => exact native_step_terminal I κ caps ω _ _ ih.1 ih.2

theorem native_success_at_cut (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (st : State I) (ω : Sample I) (k : ℕ) :
    SuccessFrom I κ caps π st ω ↔
      SuccessFrom I κ caps π (runFrom I κ caps π st ω k) ω := by
  constructor
  · rintro ⟨n,hstage,hwrong⟩
    by_cases h : k ≤ n
    · refine ⟨n-k,?_⟩
      rw [← native_run_add, Nat.add_sub_of_le h]
      exact ⟨hstage,hwrong⟩
    · refine ⟨0,?_⟩
      simp only [runFrom]
      rw [show k = n + (k-n) by omega, native_run_add]
      exact native_run_terminal I κ caps π _ ω (k-n) hstage hwrong
  · rintro ⟨l,hstage,hwrong⟩
    refine ⟨k+l,?_⟩
    rw [native_run_add]
    exact ⟨hstage,hwrong⟩

noncomputable def pastObs {I : Instance N q} (st : State I) : ℝ :=
  (st.history.map Event.obsCharge).sum

theorem pastObs_le_run (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (st : State I) (ω : Sample I) (k : ℕ) :
    pastObs st ≤ pastObs (runFrom I κ caps π st ω k) := by
  obtain ⟨es,he⟩ := run_history_append I κ caps ω st π k
  unfold pastObs
  rw [he,List.map_append,List.sum_append]
  apply le_add_of_nonneg_right
  clear he
  induction es with
  | nil => simp
  | cons a es ih =>
    apply add_nonneg _ ih
    cases a <;> simp [Event.obsCharge,(I.c_pos _).le]

theorem native_penalty_at_cut (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (st : State I) (ω : Sample I) (k : ℕ) (lam : ℝ) :
    ENNReal.ofReal (pastObs (runFrom I κ caps π st ω k) - pastObs st) +
      nativePenalty I κ caps π (runFrom I κ caps π st ω k) lam ω ≤
      nativePenalty I κ caps π st lam ω := by
  let t := runFrom I κ caps π st ω k
  have H := native_success_at_cut I κ caps π st ω k
  have hs : ENNReal.ofReal (pastObs t - pastObs st) + obsBillFrom I κ caps π t ω ≤
      obsBillFrom I κ caps π st ω := by
    unfold obsBillFrom
    rw [ENNReal.add_iSup]
    apply iSup_le
    intro l
    change ENNReal.ofReal (pastObs t - pastObs st) +
      ENNReal.ofReal (pastObs (runFrom I κ caps π t ω l) - pastObs t) ≤ _
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (pastObs_le_run I κ caps π st ω k))
      (sub_nonneg.mpr (pastObs_le_run I κ caps π t ω l))]
    rw [show pastObs t - pastObs st +
      (pastObs (runFrom I κ caps π t ω l) - pastObs t) =
       pastObs (runFrom I κ caps π t ω l) - pastObs st by ring]
    rw [← native_run_add]
    exact le_iSup (fun n => ENNReal.ofReal (pastObs (runFrom I κ caps π st ω n) - pastObs st)) (k+l)
  unfold nativePenalty
  by_cases h : SuccessFrom I κ caps π st ω
  · simp only [if_pos h,if_pos (H.mp h),mul_zero,add_zero]
    exact hs
  · simp only [if_neg h,if_neg (fun e => h (H.mpr e)),mul_one,← add_assoc]
    exact add_le_add hs (le_refl _)

end InfiniteRankPK
end CausalFailureRank

end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace InfiniteRankPK
variable {N q : ℕ}

def readOne {I : Instance N q} (i : Fin N) (t : State I) (y : I.α i) : State I :=
  { t with
    reviews := t.reviews+1
    calls := t.calls+1
    history := t.history ++ [.obs i y] }

theorem atStage_same {I : Instance N q} (t : State I) (i : Fin N)
    (h : t.stage = i.val) (f : Fin N → State I) :
    t.atStage f = f i := by
  unfold State.atStage
  rw [dif_pos (h ▸ i.isLt)]
  congr 1
  exact Fin.ext h

theorem tapePrefix_succ {I : Instance N q} {i : Fin N} (t : ℕ → I.α i) (n : ℕ) :
    tapePrefix t (n+1) = tapePrefix t n ++ [t n] := by
  simp [tapePrefix,List.range_succ,List.map_append]

theorem native_step_halted_absorbs {I : Instance N q} (κ : Contract) (caps : Caps N)
    (ω : Sample I) (st : State I) (a : Action N q) (h : st.halted = true) :
    step I κ caps ω st a = st := by simp only [step,if_pos h]

theorem native_run_halted_absorbs {I : Instance N q} (κ : Contract) (caps : Caps N)
    (ω : Sample I) (π : History I → Action N q) (st : State I) (k : ℕ)
    (h : st.halted = true) :
    runFrom I κ caps π st ω k = st := by
  induction k with
  | zero => rfl
  | succ k ih => rw [runFrom,ih,native_step_halted_absorbs κ caps ω _ _ h]

end InfiniteRankPK
end CausalFailureRank
end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace InfiniteRankPK
variable {N q : ℕ}

def initMemory (i : ℕ) (R : Finset (Fin q)) (r : ℝ) : RefMemory q :=
  ⟨i,R,r,none,false⟩

structure RefGoodEntry {I : Instance N q} (st : State I)
    (base : RefMemory q) (i : ℕ) (R : Finset (Fin q)) (r : ℝ) : Prop where
  stage : st.stage = i
  phase : st.phase = .reviewing
  reviews : st.reviews = 0
  unused : st.unused = R
  openRun : st.halted = false
  pending : ∀ j, st.pending j = none
  wrong : st.wrong = ∅
  memory : st.history.foldl (refUpdate I) base = initMemory i R r
  past : ∀ j : Fin N, i ≤ j.val → obsAt I j st.history = []

theorem reference_entry_is_good (I : Instance N q) (i : ℕ) (R : Finset (Fin q)) (r : ℝ) :
    RefGoodEntry (entryState I i R) (initMemory i R r) i R r := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,fun _ => rfl,rfl,rfl,fun _ _ => rfl⟩

noncomputable def controllerTest (I : Instance N q) (i : Fin N) (R : Finset (Fin q))
    (r : ℝ) (ys : List (I.α i)) : Option Bool :=
  if rank I i.val R = ⊤ then some false else sprtRule I i (target I i R r) ys

def reviewedState {I : Instance N q} (st : State I) (i : Fin N) (ys : List (I.α i)) : State I :=
  { st with reviews := ys.length
            calls := st.calls + ys.length
            history := st.history ++ ys.map (Event.obs i) }

theorem reviewedState_empty {I : Instance N q} (st : State I) (i : Fin N) (h : st.reviews = 0) :
    reviewedState st i [] = st := by
  cases st
  simp_all [reviewedState]

theorem reviewedState_push {I : Instance N q} (st : State I) (i : Fin N)
    (ys : List (I.α i)) (y : I.α i) :
    reviewedState st i (ys ++ [y]) = readOne i (reviewedState st i ys) y := by
  simp [reviewedState,readOne,List.append_assoc,Nat.add_assoc]

theorem obsAt_self_map (I : Instance N q) (i : Fin N) (ys : List (I.α i)) :
    obsAt I i (ys.map (Event.obs i)) = ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simpa [obsAt,ih]

theorem obsAt_cross_map (I : Instance N q) (i j : Fin N) (h : i ≠ j) (ys : List (I.α i)) :
    obsAt I j (ys.map (Event.obs i)) = [] := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp [obsAt,h,ih]

theorem refMemory_on_obs (I : Instance N q) (i : Fin N) (mem : RefMemory q) (ys : List (I.α i)) :
    (ys.map (Event.obs i)).foldl (refUpdate I) mem = mem := by
  induction ys with
  | nil => rfl
  | cons y ys ih => exact ih

theorem reviewedState_mem {I : Instance N q} (st : State I) (base : RefMemory q) (i : Fin N)
    (ys : List (I.α i)) :
    (reviewedState st i ys).history.foldl (refUpdate I) base =
      st.history.foldl (refUpdate I) base := by
  simp [reviewedState,List.foldl_append,refMemory_on_obs]

theorem reviewedState_obs {I : Instance N q} (st : State I) (base : RefMemory q) (i : Fin N)
    (R : Finset (Fin q)) (r : ℝ) (h : RefGoodEntry st base i.val R r)
    (ys : List (I.α i)) : obsAt I i (reviewedState st i ys).history = ys := by
  rw [reviewedState,obsAt_append,h.past i le_rfl,obsAt_self_map,List.nil_append]

theorem reviewedState_no_future_obs {I : Instance N q} (st : State I) (base : RefMemory q) (i : Fin N)
    (R : Finset (Fin q)) (r : ℝ) (h : RefGoodEntry st base i.val R r) (ys : List (I.α i))
    (j : Fin N) (hj : i.val < j.val) :
    obsAt I j (reviewedState st i ys).history = [] := by
  rw [reviewedState,obsAt_append,h.past j hj.le,obsAt_cross_map I i j (fun e => hj.ne (congrArg Fin.val e)),
    List.nil_append]

theorem refAction_on_reviewedState (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q))
    (i₀ : ℕ) (R₀ : Finset (Fin q)) (r₀ : ℝ) (st : State I) (i : Fin N)
    (R : Finset (Fin q)) (r : ℝ) (h : RefGoodEntry st (initMemory i₀ R₀ r₀) i.val R r)
    (ys : List (I.α i)) :
    refAction I sel none i₀ R₀ r₀ (reviewedState st i ys).history =
      match controllerTest I i R r ys with
      | some b => .write b
      | none => .review := by
  change refActionCore I sel none
    ((reviewedState st i ys).history.foldl (refUpdate I) (initMemory i₀ R₀ r₀))
    (reviewedState st i ys).history = _
  rw [reviewedState_mem,h.memory]
  unfold refActionCore
  simp only [initMemory, Fin.isLt,dif_pos,Bool.false_eq_true,if_false]
  have H := reviewedState_obs st (initMemory i₀ R₀ r₀) i R r h ys
  simp only [H,controllerTest]
  split <;> rfl

end InfiniteRankPK
end CausalFailureRank

end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace InfiniteRankPK
variable {N q : ℕ}

theorem ref_review_run (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q))
    (i₀ : ℕ) (R₀ : Finset (Fin q)) (r₀ : ℝ) (st : State I) (i : Fin N)
    (R : Finset (Fin q)) (r : ℝ) (h : RefGoodEntry st (initMemory i₀ R₀ r₀) i.val R r)
    (ω : Sample I) (n : ℕ)
    (hn : ∀ k < n, controllerTest I i R r (tapePrefix (ω i).2 k) = none) :
    runFrom I .currentPay (noCaps N) (refAction I sel none i₀ R₀ r₀) st ω n =
       reviewedState st i (tapePrefix (ω i).2 n) := by
  induction n with
  | zero => exact (reviewedState_empty st i h.reviews).symm
  | succ n ih =>
    let ys := tapePrefix (ω i).2 n
    let u := reviewedState st i ys
    have H := ih fun k hk => hn k (Nat.lt_succ_of_lt hk)
    have H' := refAction_on_reviewedState I sel i₀ R₀ r₀ st i R r h ys
    rw [hn n (Nat.lt_succ_self n)] at H'
    change refAction I sel none i₀ R₀ r₀ u.history = .review at H'
    rw [runFrom,H]
    change step I .currentPay (noCaps N) ω u
      (refAction I sel none i₀ R₀ r₀ u.history) = _
    rw [H',step,if_neg (show ¬u.halted = true by simp [u,reviewedState,h.openRun])]
    rw [atStage_same u i h.stage]
    have hu : u.reviews = n := by simp [u,reviewedState,ys,tapePrefix]
    have he : u.phase = .reviewing ∧ (u.reviews : ℕ∞) < (noCaps N).Q i ∧
        ((u.calls+1 : ℕ) : ℕ∞) ≤ (noCaps N).H := by
      exact ⟨h.phase, by simp [noCaps], by simp [noCaps]⟩
    rw [if_pos he,tapePrefix_succ,reviewedState_push]
    change readOne i u ((ω i).2 u.reviews) = readOne i u ((ω i).2 n)
    rw [hu]

noncomputable def goodChildRisk (I : Instance N q) (i : Fin N) (R : Finset (Fin q)) (r : ℝ) :
    ℝ := if rank I i.val R = ⊤ then r else r/2

noncomputable def badChildRisk (I : Instance N q) (i : Fin N) (R : Finset (Fin q)) (r : ℝ) :
    ℝ := if rank I i.val R = ⊤ then r else min (1/4) (r/(2*target I i R r))

def writtenReport {I : Instance N q} (i : Fin N) (u : State I) (b x : Bool) : State I :=
  {u with calls := u.calls + I.normalCalls i
          history := u.history ++ [Event.wrote i b,Event.report i x] }

def wrongWritten {I : Instance N q} (i : Fin N) (u : State I) (b x : Bool) : State I :=
  {writtenReport i u b x with phase := .allocating, wrong := insert i u.wrong}

def commitPaid {I : Instance N q} (i : Fin N) (u : State I) (j : Fin q) : State I :=
  {u with
   unused := u.unused.erase j
   calls := u.calls+1
   wrong := u.wrong.erase i
   history := u.history ++ [Event.committed i j,Event.executed i j]}.advance

theorem reviewed_write_step (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q))
    (i₀ : ℕ) (R₀ : Finset (Fin q)) (r₀ : ℝ) (st : State I) (i : Fin N)
    (R : Finset (Fin q)) (r : ℝ) (h : RefGoodEntry st (initMemory i₀ R₀ r₀) i.val R r)
    (ys : List (I.α i)) (ω : Sample I) (b : Bool)
    (hb : controllerTest I i R r ys = some b) :
    let u := reviewedState st i ys
    step I .currentPay (noCaps N) ω u (refAction I sel none i₀ R₀ r₀ u.history) =
      if b = (ω i).1 then (writtenReport i u b (ω i).1).advance
      else wrongWritten i u b (ω i).1 := by
  let u := reviewedState st i ys
  have H := refAction_on_reviewedState I sel i₀ R₀ r₀ st i R r h ys
  rw [hb] at H
  dsimp only at H
  change step I .currentPay (noCaps N) ω u (refAction I sel none i₀ R₀ r₀ u.history) = _
  rw [H,step,if_neg (show ¬u.halted = true by simp [u,reviewedState,h.openRun])]
  dsimp only
  rw [atStage_same u i h.stage, if_pos (show u.phase = .reviewing ∧
    ((u.calls + I.normalCalls i : ℕ) : ℕ∞) ≤ (noCaps N).H from ⟨h.phase,by simp [noCaps]⟩)]
  rfl

theorem reviewed_correct_entry (I : Instance N q)
    (st : State I) (base : RefMemory q) (i : Fin N) (R : Finset (Fin q)) (r : ℝ)
    (h : RefGoodEntry st base i.val R r) (ys : List (I.α i)) (b : Bool) :
    RefGoodEntry (writtenReport i (reviewedState st i ys) b b).advance
        base (i.val+1) R (goodChildRisk I i R r) := by
  let u := reviewedState st i ys
  refine ⟨by simp [u,writtenReport,State.advance,reviewedState,h.stage],rfl,rfl,h.unused,
    h.openRun,h.pending,h.wrong,?_,?_⟩
  · change (u.history ++ [Event.wrote i b,Event.report i b]).foldl (refUpdate I) base = _
    rw [List.foldl_append,reviewedState_mem,h.memory]
    simp [refUpdate,initMemory,goodChildRisk]
  · intro j hj
    change obsAt I j (u.history ++ [Event.wrote i b,Event.report i b]) = []
    rw [obsAt_append,reviewedState_no_future_obs st base i R r h ys j (by omega)]
    rfl

theorem wrongWritten_memory (I : Instance N q)
    (st : State I) (base : RefMemory q) (i : Fin N) (R : Finset (Fin q)) (r : ℝ)
    (h : RefGoodEntry st base i.val R r) (ys : List (I.α i)) (b x : Bool) (hw : b ≠ x) :
    (wrongWritten i (reviewedState st i ys) b x).history.foldl (refUpdate I) base =
      ⟨i.val,R,r,some b,true⟩ := by
  change ((reviewedState st i ys).history ++ [Event.wrote i b,Event.report i x]).foldl (refUpdate I) base = _
  rw [List.foldl_append,reviewedState_mem,h.memory]
  simp [refUpdate,initMemory,hw]

theorem reviewed_commit_entry (I : Instance N q)
    (st : State I) (base : RefMemory q) (i : Fin N) (R : Finset (Fin q)) (r : ℝ)
    (h : RefGoodEntry st base i.val R r) (ys : List (I.α i)) (b x : Bool) (hw : b ≠ x)
    (j : Fin q) :
    RefGoodEntry (commitPaid i (wrongWritten i (reviewedState st i ys) b x) j)
        base (i.val+1) (R.erase j) (badChildRisk I i R r) := by
  let v := wrongWritten i (reviewedState st i ys) b x
  refine ⟨by simp [commitPaid,State.advance,v,wrongWritten,writtenReport,reviewedState,h.stage],
    rfl,rfl,by change st.unused.erase j = R.erase j; rw [h.unused],h.openRun,h.pending,?_,?_,?_⟩
  · simp [commitPaid,State.advance,v,wrongWritten,writtenReport,reviewedState,h.wrong]
  · change (v.history ++ [Event.committed i j,Event.executed i j]).foldl (refUpdate I) base = _
    rw [List.foldl_append,wrongWritten_memory I st base i R r h ys b x hw]
    simp [refUpdate,initMemory,badChildRisk]
  · intro l hl
    change obsAt I l (((reviewedState st i ys).history ++ [Event.wrote i b,Event.report i x]) ++
      [Event.committed i j,Event.executed i j]) = []
    have E := reviewedState_no_future_obs st base i R r h ys l (by omega)
    simp [obsAt_append,obsAt,E]

end InfiniteRankPK
end CausalFailureRank

end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace InfiniteRankPK
variable {N q : ℕ}

theorem db_nonzero_has_tool (I : Instance N q) (i : Fin N) (R : Finset (Fin q))
    (h : db I i R ≠ 0) : (I.S i ∩ R).Nonempty := by
  by_contra hn
  have E := Finset.not_nonempty_iff_eq_empty.mp hn
  apply h
  simp [db,gameBadRank,E]

theorem refAction_on_wrongWritten (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q))
    (i₀ : ℕ) (R₀ : Finset (Fin q)) (r₀ : ℝ) (st : State I) (i : Fin N)
    (R : Finset (Fin q)) (r : ℝ) (h : RefGoodEntry st (initMemory i₀ R₀ r₀) i.val R r)
    (ys : List (I.α i)) (b x : Bool) (hw : b ≠ x) :
    refAction I sel none i₀ R₀ r₀ (wrongWritten i (reviewedState st i ys) b x).history =
    if db I i R = 0 then .stop else
      match sel i R with
      | some j => .commit j
      | none => .stop := by
  change refActionCore I sel none
    ((wrongWritten i (reviewedState st i ys) b x).history.foldl (refUpdate I) (initMemory i₀ R₀ r₀)) _ = _
  rw [wrongWritten_memory I st _ i R r h ys b x hw]
  unfold refActionCore
  simp only [Fin.isLt,dif_pos,if_true] <;> rfl

theorem ref_wrong_commit_step (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q))
    (i₀ : ℕ) (R₀ : Finset (Fin q)) (r₀ : ℝ) (st : State I) (i : Fin N)
    (R : Finset (Fin q)) (r : ℝ) (h : RefGoodEntry st (initMemory i₀ R₀ r₀) i.val R r)
    (ys : List (I.α i)) (ω : Sample I) (b x : Bool) (hw : b ≠ x)
    (j : Fin q) (hd : db I i R ≠ 0) (hj : sel i R = some j) (hcompat : j ∈ I.S i ∩ R) :
    let v := wrongWritten i (reviewedState st i ys) b x
    step I .currentPay (noCaps N) ω v (refAction I sel none i₀ R₀ r₀ v.history) = commitPaid i v j := by
  let v := wrongWritten i (reviewedState st i ys) b x
  have HA := refAction_on_wrongWritten I sel i₀ R₀ r₀ st i R r h ys b x hw
  rw [if_neg hd,hj] at HA
  change step I .currentPay (noCaps N) ω v (refAction I sel none i₀ R₀ r₀ v.history) = _
  rw [show refAction I sel none i₀ R₀ r₀ v.history = .commit j from HA]
  unfold step
  rw [if_neg (show ¬ v.halted = true by simp [v,wrongWritten,writtenReport,reviewedState,h.openRun])]
  dsimp only
  rw [atStage_same v i h.stage]
  obtain ⟨hit,hR⟩ := Finset.mem_inter.mp hcompat
  have HE : v.phase = .allocating ∧ j ∈ I.S i ∧ j ∈ v.unused :=
    ⟨rfl,hit,by change j ∈ st.unused; rwa [h.unused]⟩
  rw [if_pos HE]
  have HT : ((v.calls+1 : ℕ) : ℕ∞) ≤ (noCaps N).H := by simp [noCaps]
  rw [if_pos HT]
  simp [commitPaid,List.append_assoc]
  rfl

theorem ref_wrong_abort_fails (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q))
    (i₀ : ℕ) (R₀ : Finset (Fin q)) (r₀ : ℝ) (st : State I) (i : Fin N)
    (R : Finset (Fin q)) (r : ℝ) (h : RefGoodEntry st (initMemory i₀ R₀ r₀) i.val R r)
    (ys : List (I.α i)) (ω : Sample I) (b x : Bool) (hw : b ≠ x)
    (hd : db I i R = 0) :
    ¬ SuccessFrom I .currentPay (noCaps N) (refAction I sel none i₀ R₀ r₀)
      (wrongWritten i (reviewedState st i ys) b x) ω := by
  let v := wrongWritten i (reviewedState st i ys) b x
  have HA := refAction_on_wrongWritten I sel i₀ R₀ r₀ st i R r h ys b x hw
  rw [if_pos hd] at HA
  have H (a) : runFrom I .currentPay (noCaps N) (refAction I sel none i₀ R₀ r₀) v ω a =
      if a = 0 then v else v.halt := by
    cases a with
    | zero => rfl
    | succ k =>
      have H₁ : runFrom I .currentPay (noCaps N) (refAction I sel none i₀ R₀ r₀) v ω 1 = v.halt := by
        simp only [runFrom,show refAction I sel none i₀ R₀ r₀ v.history = .stop from HA,
          step,if_neg (show ¬ v.halted = true by simp [v,wrongWritten,writtenReport,reviewedState,h.openRun])]
      rw [show k+1 = 1+k by omega,native_run_add,H₁,native_run_halted_absorbs _ _ _ _ _ _ rfl]
      simp
  rintro ⟨k,hk,_⟩
  change _ = N at hk
  rw [H k] at hk
  have E : v.stage = i.val := h.stage
  split at hk <;> exact (Nat.ne_of_lt i.isLt) (E.symm.trans hk)

end InfiniteRankPK
end CausalFailureRank

end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace InfiniteRankPK
variable {N q : ℕ}

def futureNormalCalls (I : Instance N q) (i : ℕ) : ℕ :=
  ∑ j : Fin N, if i ≤ j.val then I.normalCalls j else 0

def remainingWithCorrections (I : Instance N q) (i : ℕ) (R : Finset (Fin q)) : ℕ :=
  futureNormalCalls I i + min (N-i) R.card

theorem futureNormalCalls_step (I : Instance N q) (i : Fin N) :
    futureNormalCalls I i.val = I.normalCalls i + futureNormalCalls I (i.val+1) := by
  unfold futureNormalCalls
  have E (j : Fin N) :
      (if i.val ≤ j.val then I.normalCalls j else 0) =
        (if j = i then I.normalCalls i else 0) +
        (if i.val+1 ≤ j.val then I.normalCalls j else 0) := by
    by_cases h : j = i
    · subst j
      simp
    · have hne : j.val ≠ i.val := fun e => h (Fin.ext e)
      by_cases hl : i.val ≤ j.val
      · simp [h,hl,show i.val+1 ≤ j.val by omega]
      · simp [h,hl,show ¬ i.val+1 ≤ j.val by omega]
  simp_rw [E,Finset.sum_add_distrib]
  simp

theorem blind_normal_fits (I : Instance N q) (i : Fin N) (R : Finset (Fin q))
    (caps : Caps N) (calls : ℕ)
    (h : ((calls + remainingWithCorrections I i.val R : ℕ) : ℕ∞) ≤ caps.H) :
    ((calls + I.normalCalls i : ℕ) : ℕ∞) ≤ caps.H := by
  apply le_trans _ h
  norm_cast
  unfold remainingWithCorrections
  rw [futureNormalCalls_step]
  omega

theorem blind_correction_fits (I : Instance N q) (i : Fin N) (R : Finset (Fin q))
    (j : Fin q) (hj : j ∈ R) (caps : Caps N) (calls : ℕ)
    (h : ((calls + remainingWithCorrections I i.val R : ℕ) : ℕ∞) ≤ caps.H) :
    ((calls + I.normalCalls i + 1 : ℕ) : ℕ∞) ≤ caps.H := by
  apply le_trans _ h
  norm_cast
  unfold remainingWithCorrections
  rw [futureNormalCalls_step]
  have hR : 0 < R.card := Finset.card_pos.mpr ⟨j,hj⟩
  have hn := i.isLt
  omega

theorem blind_good_budget (I : Instance N q) (i : Fin N) (R : Finset (Fin q))
    (caps : Caps N) (calls : ℕ)
    (h : ((calls + remainingWithCorrections I i.val R : ℕ) : ℕ∞) ≤ caps.H) :
    ((calls + I.normalCalls i + remainingWithCorrections I (i.val+1) R : ℕ) : ℕ∞) ≤ caps.H := by
  apply le_trans _ h
  norm_cast
  unfold remainingWithCorrections
  rw [futureNormalCalls_step]
  omega

theorem blind_bad_budget (I : Instance N q) (i : Fin N) (R : Finset (Fin q))
    (j : Fin q) (hj : j ∈ R) (caps : Caps N) (calls : ℕ)
    (h : ((calls + remainingWithCorrections I i.val R : ℕ) : ℕ∞) ≤ caps.H) :
    ((calls + I.normalCalls i + 1 + remainingWithCorrections I (i.val+1) (R.erase j) : ℕ) : ℕ∞)
      ≤ caps.H := by
  apply le_trans _ h
  norm_cast
  unfold remainingWithCorrections
  rw [futureNormalCalls_step]
  have hR := Finset.card_erase_add_one hj
  have hn := i.isLt
  omega

end InfiniteRankPK
end CausalFailureRank

end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace InfiniteRankPK
variable {N q : ℕ}

theorem reviewed_write_step_capped (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q))
    (i₀ : ℕ) (R₀ : Finset (Fin q)) (r₀ : ℝ) (st : State I) (i : Fin N)
    (R : Finset (Fin q)) (r : ℝ) (h : RefGoodEntry st (initMemory i₀ R₀ r₀) i.val R r)
    (ys : List (I.α i)) (ω : Sample I) (b : Bool) (caps : Caps N)
    (hcap : ((st.calls+ys.length+I.normalCalls i : ℕ) : ℕ∞) ≤ caps.H)
    (hb : controllerTest I i R r ys = some b) :
    let u := reviewedState st i ys
    step I .currentPay caps ω u (refAction I sel none i₀ R₀ r₀ u.history) =
      if b = (ω i).1 then (writtenReport i u b (ω i).1).advance
      else wrongWritten i u b (ω i).1 := by
  let u := reviewedState st i ys
  have H := refAction_on_reviewedState I sel i₀ R₀ r₀ st i R r h ys
  rw [hb] at H
  dsimp only at H
  change step I .currentPay caps ω u (refAction I sel none i₀ R₀ r₀ u.history) = _
  rw [H,step,if_neg (show ¬u.halted = true by simp [u,reviewedState,h.openRun])]
  dsimp only
  rw [atStage_same u i h.stage, if_pos (show u.phase = .reviewing ∧
    ((u.calls + I.normalCalls i : ℕ) : ℕ∞) ≤ caps.H from ⟨h.phase,hcap⟩)]
  rfl

theorem ref_wrong_commit_step_capped (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q))
    (i₀ : ℕ) (R₀ : Finset (Fin q)) (r₀ : ℝ) (st : State I) (i : Fin N)
    (R : Finset (Fin q)) (r : ℝ) (h : RefGoodEntry st (initMemory i₀ R₀ r₀) i.val R r)
    (ys : List (I.α i)) (ω : Sample I) (b x : Bool) (hw : b ≠ x) (caps : Caps N)
    (hcap : ((st.calls+ys.length+I.normalCalls i+1 : ℕ) : ℕ∞) ≤ caps.H)
    (j : Fin q) (hd : db I i R ≠ 0) (hj : sel i R = some j) (hcompat : j ∈ I.S i ∩ R) :
    let v := wrongWritten i (reviewedState st i ys) b x
    step I .currentPay caps ω v (refAction I sel none i₀ R₀ r₀ v.history) = commitPaid i v j := by
  let v := wrongWritten i (reviewedState st i ys) b x
  have HA := refAction_on_wrongWritten I sel i₀ R₀ r₀ st i R r h ys b x hw
  rw [if_neg hd,hj] at HA
  change step I .currentPay caps ω v (refAction I sel none i₀ R₀ r₀ v.history) = _
  rw [show refAction I sel none i₀ R₀ r₀ v.history = .commit j from HA]
  unfold step
  rw [if_neg (show ¬ v.halted = true by simp [v,wrongWritten,writtenReport,reviewedState,h.openRun])]
  dsimp only
  rw [atStage_same v i h.stage]
  obtain ⟨hit,hR⟩ := Finset.mem_inter.mp hcompat
  have HE : v.phase = .allocating ∧ j ∈ I.S i ∧ j ∈ v.unused :=
    ⟨rfl,hit,by change j ∈ st.unused; rwa [h.unused]⟩
  rw [if_pos HE]
  have HT : ((v.calls+1 : ℕ) : ℕ∞) ≤ caps.H := hcap
  rw [if_pos HT]
  simp [commitPaid,List.append_assoc]
  rfl

end InfiniteRankPK
end CausalFailureRank

end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace InfiniteRankPK
variable {N q : ℕ}

noncomputable def localChoice {α : Type} (rule : List α → Option Bool) (tape : ℕ → α) :
    Option (ℕ × Bool) :=
  if h : ∃ n, (rule (tapePrefix tape n)).isSome then
    (rule (tapePrefix tape (Nat.find h))).map (fun b => (Nat.find h,b)) else none

theorem localChoice_none {α : Type} (rule : List α → Option Bool) (tape : ℕ → α)
    (h : localChoice rule tape = none) (k : ℕ) : rule (tapePrefix tape k) = none := by
  by_contra hn
  have E : ∃ n, (rule (tapePrefix tape n)).isSome := ⟨k,Option.isSome_iff_ne_none.mpr hn⟩
  have H := Nat.find_spec E
  unfold localChoice at h
  rw [dif_pos E] at h
  cases ha : rule (tapePrefix tape (Nat.find E)) <;> simp [ha] at h H

theorem localChoice_some {α : Type} (rule : List α → Option Bool) (tape : ℕ → α)
    (n : ℕ) (b : Bool) (h : localChoice rule tape = some (n,b)) :
    rule (tapePrefix tape n) = some b ∧ ∀ k < n, rule (tapePrefix tape k) = none := by
  unfold localChoice at h
  split at h
  next E =>
    cases ha : rule (tapePrefix tape (Nat.find E)) with
    | none => simp [ha] at h
    | some b' =>
      have he : (Nat.find E,b') = (n,b) := Option.some.inj (by simpa only [ha,Option.map_some] using h)
      have h₁ := congrArg Prod.fst he
      have h₂ := congrArg Prod.snd he
      change Nat.find E = n at h₁
      change b' = b at h₂
      refine ⟨by rw [← h₁,ha,h₂],?_⟩
      intro k hk
      have hn := Nat.find_min E (show k < Nat.find E from h₁ ▸ hk)
      cases h' : rule (tapePrefix tape k)
      · rfl
      · exact (hn (by simp [h'])).elim
  next E => simp at h

theorem localChoice_snd {α : Type} (rule : List α → Option Bool) (tape : ℕ → α) :
    (localChoice rule tape).map Prod.snd = decisionOf rule tape := by
  unfold localChoice decisionOf
  split
  next E =>
    cases rule (tapePrefix tape (Nat.find E)) <;> rfl
  next E => rfl

theorem localChoice_some_always_false {α : Type} (tape : ℕ → α) :
    localChoice (fun _ => some false) tape = some (0,false) := by
  have E : ∃ n, ((fun _ : List α => some false) (tapePrefix tape n)).isSome := ⟨0,rfl⟩
  unfold localChoice
  rw [dif_pos E]
  have H : Nat.find E = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' E (by rfl))
  rw [H]
  rfl

inductive RefCut (I : Instance N q)
  | stuck
  | abort
  | good (state : State I)
  | bad (tool : Fin q) (state : State I)

noncomputable def referenceCut (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q))
    (i : Fin N) (R : Finset (Fin q)) (r : ℝ) (st : State I)
    (a : Bool × (ℕ → I.α i)) : RefCut I :=
  match localChoice (controllerTest I i R r) a.2 with
  | none => .stuck
  | some (n,b) =>
    let u := reviewedState st i (tapePrefix a.2 n)
    if b = a.1 then .good (writtenReport i u b a.1).advance
    else if db I i R = 0 then .abort
    else
      match sel i R with
      | none => .abort
      | some j => .bad j (commitPaid i (wrongWritten i u b a.1) j)

-- The selected post-stage state is an actual point of the native run.
theorem referenceCut_sound (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q)) (hsel : IsBadChildSelection I sel)
    (i₀ : ℕ) (R₀ : Finset (Fin q)) (r₀ : ℝ) (st : State I) (i : Fin N)
    (R : Finset (Fin q)) (r : ℝ) (h : RefGoodEntry st (initMemory i₀ R₀ r₀) i.val R r)
    (ω : Sample I) :
    let π := refAction I sel none i₀ R₀ r₀
    match referenceCut I sel i R r st (ω i) with
    | .stuck | .abort => ¬ SuccessFrom I .currentPay (noCaps N) π st ω
    | .good t => RefGoodEntry t (initMemory i₀ R₀ r₀) (i.val+1) R (goodChildRisk I i R r) ∧
        ∃ n, runFrom I .currentPay (noCaps N) π st ω n = t
    | .bad j t => j ∈ I.S i ∩ R ∧ rank I (i.val+1) (R.erase j) = db I i R ∧
        RefGoodEntry t (initMemory i₀ R₀ r₀) (i.val+1) (R.erase j) (badChildRisk I i R r) ∧
        ∃ n, runFrom I .currentPay (noCaps N) π st ω n = t := by
  let π := refAction I sel none i₀ R₀ r₀
  let rule := controllerTest I i R r
  unfold referenceCut
  cases H : localChoice rule (ω i).2 with
  | none =>
    dsimp only
    rintro ⟨n,hs,_⟩
    have Hrun := ref_review_run I sel i₀ R₀ r₀ st i R r h ω n
      (fun k _ => localChoice_none rule (ω i).2 H k)
    rw [Hrun] at hs
    exact (Nat.ne_of_lt i.isLt) (h.stage.symm.trans hs)
  | some nb =>
    obtain ⟨n,b⟩ := nb
    dsimp only
    let ys := tapePrefix (ω i).2 n
    let u := reviewedState st i ys
    let v := wrongWritten i u b (ω i).1
    obtain ⟨hb,hprefix⟩ := localChoice_some rule (ω i).2 n b H
    have Hrun := ref_review_run I sel i₀ R₀ r₀ st i R r h ω n hprefix
    have Hstep := reviewed_write_step I sel i₀ R₀ r₀ st i R r h ys ω b hb
    by_cases hw : b = (ω i).1
    · rw [if_pos hw]
      have hcut : runFrom I .currentPay (noCaps N) π st ω (n+1) =
          (writtenReport i u b (ω i).1).advance := by
        rw [runFrom,Hrun]
        exact Hstep.trans (if_pos hw)
      exact ⟨hw ▸ reviewed_correct_entry I st _ i R r h ys b,⟨n+1,hcut⟩⟩
    · rw [if_neg hw]
      have hcut : runFrom I .currentPay (noCaps N) π st ω (n+1) = v := by
        rw [runFrom,Hrun]
        exact Hstep.trans (if_neg hw)
      by_cases hd : db I i R = 0
      · rw [if_pos hd]
        have fail := ref_wrong_abort_fails I sel i₀ R₀ r₀ st i R r h ys ω b (ω i).1 hw hd
        have E := native_success_at_cut I .currentPay (noCaps N) π st ω (n+1)
        rw [hcut] at E
        exact fun e => fail (E.mp e)
      · rw [if_neg hd]
        obtain ⟨j,hj,hcompat,hRank⟩ := hsel i R (db_nonzero_has_tool I i R hd)
        rw [hj]
        have Hc := ref_wrong_commit_step I sel i₀ R₀ r₀ st i R r h ys ω b (ω i).1 hw j hd hj hcompat
        refine ⟨hcompat,hRank,reviewed_commit_entry I st _ i R r h ys b (ω i).1 hw j,⟨n+1+1,?_⟩⟩
        rw [runFrom,hcut]
        exact Hc

end InfiniteRankPK
end CausalFailureRank

end

section

section
open Set
open scoped ENNReal Classical
set_option autoImplicit false
namespace CausalFailureRank
namespace InfiniteRankPK
variable {N q : ℕ}

def errSet (e : ℕ → Bool) (i : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun j : Fin N => i ≤ j.val ∧ e j.val = true

theorem errSet_mem (e : ℕ → Bool) (i : ℕ) (j : Fin N) :
    j ∈ errSet (N:=N) e i ↔ i ≤ j.val ∧ e j.val = true := by simp [errSet]

theorem errSet_step (e : ℕ → Bool) (i : Fin N) :
    errSet e i.val = if e i.val then insert i (errSet e (i.val+1)) else errSet e (i.val+1) := by
  ext j
  by_cases h : e i.val = true
  · rw [if_pos h,Finset.mem_insert,errSet_mem,errSet_mem]
    by_cases hj : j.val = i.val
    · have E : j = i := Fin.ext hj
      subst j
      simp [h]
    · have E : j ≠ i := fun E => hj (congrArg Fin.val E)
      have HH : i.val ≤ j.val ↔ i.val+1 ≤ j.val := by omega
      simp only [E,false_or,HH]
  · rw [if_neg h,errSet_mem,errSet_mem]
    by_cases hj : j.val = i.val
    · simp [hj,h]
    · have HH : i.val ≤ j.val ↔ i.val+1 ≤ j.val := by omega
      rw [HH]

theorem errSet_card_step (e : ℕ → Bool) (i : Fin N) :
    (errSet (N:=N) e i.val).card = (errSet (N:=N) e (i.val+1)).card + if e i.val then 1 else 0 := by
  rw [errSet_step]
  split <;> rename_i H
  · rw [Finset.card_insert_of_notMem]
    simp [errSet_mem]
  · simp

theorem declPrefix_here (e : ℕ → Bool) (i : ℕ) : declPrefix e i i = [e i] := by
  simp [declPrefix,List.range_succ_eq_map]

theorem declPrefix_step (e : ℕ → Bool) (i j : ℕ) (h : i+1 ≤ j) :
    declPrefix e i j = e i :: declPrefix e (i+1) j := by
  have E : j-i+1 = (j-(i+1)+1)+1 := by omega
  rw [declPrefix,E,List.range_succ_eq_map,List.map_cons,List.map_map]
  unfold declPrefix
  simp only [Nat.add_zero]
  congr 1
  apply List.map_inj_left.mpr
  intro t _
  apply congrArg e
  omega

theorem change_bit_after {e : ℕ → Bool} (i : ℕ) (b : Bool) (j : ℕ) (h : i+1 ≤ j) :
    Function.update e i b j = e j := Function.update_of_ne (by omega) _ _

theorem current_bit (e : ℕ → Bool) (i : ℕ) (b : Bool) :
    Function.update e i b i = b := Function.update_self i b e

theorem updated_suffix_err (e : ℕ → Bool) (i : ℕ) (b : Bool) :
    errSet (N:=N) (Function.update e i b) (i+1) = errSet e (i+1) := by
  ext j
  simp only [errSet_mem]
  constructor <;> rintro ⟨H,E⟩ <;> exact ⟨H,by simpa only [change_bit_after i b _ H] using E⟩

theorem updated_suffix_prefix (e : ℕ → Bool) (i j : ℕ) (b : Bool) :
    declPrefix (Function.update e i b) (i+1) j = declPrefix e (i+1) j := by
  unfold declPrefix
  apply List.map_inj_left.mpr
  intro t _
  exact change_bit_after i b _ (by omega)

theorem handles_rec_mono (S : Fin N → Finset (Fin q)) (i : ℕ) {R R' : Finset (Fin q)}
    (hr : R ⊆ R') {k k' : ℕ} (hk : k' ≤ k) :
    Handles S i R k → Handles S i R' k' := by
  rintro ⟨σ,H⟩
  refine ⟨σ,fun e he j hj hj' => ?_⟩
  obtain ⟨r,h1,h2,h3,h4⟩ := H e (he.trans hk) j hj hj'
  exact ⟨r,h1,h2,hr h3,h4⟩

theorem handles_zero (S : Fin N → Finset (Fin q)) (i : ℕ) (R : Finset (Fin q)) :
    Handles S i R 0 := by
  refine ⟨fun _ => none,fun e he j hj hj' => ?_⟩
  have h0 : (errSet (N:=N) e i).card = 0 := Nat.eq_zero_of_le_zero he
  have H := (Finset.card_eq_zero.mp h0)
  have ht := (errSet_mem e i j).mpr ⟨hj,hj'⟩
  rw [H] at ht
  simpa using ht

theorem handles_past (S : Fin N → Finset (Fin q)) (i : ℕ) (R : Finset (Fin q)) (k : ℕ)
    (hi : N ≤ i) : Handles S i R k := by
  refine ⟨fun _ => none,fun e he j hj hj' => ?_⟩
  omega

end InfiniteRankPK
end CausalFailureRank
end

section
open scoped ENNReal Classical
set_option autoImplicit false
namespace CausalFailureRank
namespace InfiniteRankPK
variable {N q : ℕ}

theorem changed_prefix_prepends (e : ℕ → Bool) (i j : ℕ) (b : Bool) (h : i+1 ≤ j) :
    declPrefix (Function.update e i b) i j = b :: declPrefix e (i+1) j := by
  rw [declPrefix_step _ _ _ h,updated_suffix_prefix,current_bit]

theorem one_error_now (i : Fin N) :
    (errSet (N:=N) (fun j => decide (j = i.val)) i.val).card = 1 := by
  have E : errSet (N:=N) (fun j => decide (j = i.val)) i.val = {i} := by
    ext j
    simp only [errSet_mem,decide_eq_true_eq,Finset.mem_singleton]
    constructor
    · exact fun h => Fin.ext h.2
    · rintro rfl
      simp
  rw [E,Finset.card_singleton]

theorem handles_step_skip (S : Fin N → Finset (Fin q)) (i : Fin N) (R : Finset (Fin q)) (k : ℕ) :
    Handles S i.val R k → Handles S (i.val+1) R k := by
  rintro ⟨σ,H⟩
  refine ⟨fun ys => σ (false::ys),fun e he j hj hj' => ?_⟩
  change (errSet (N:=N) e (i.val+1)).card ≤ k at he
  let f := Function.update e i.val false
  have Hf : (errSet (N:=N) f i.val).card ≤ k := by
    dsimp only [f]
    rw [errSet_card_step _ i,updated_suffix_err,current_bit]
    simpa using he
  have F : f j.val = true := (change_bit_after i.val false j.val hj).trans hj'
  obtain ⟨r,h1,h2,h3,h4⟩ := H f Hf j (by omega) F
  refine ⟨r,?_,h2,h3,fun j' hj1 hj2 hj3 => ?_⟩
  · change σ (false :: declPrefix e (i.val+1) j.val) = some r
    rw [← changed_prefix_prepends e i.val j.val false hj]
    exact h1
  · change σ (false :: declPrefix e (i.val+1) j'.val) ≠ some r
    rw [← changed_prefix_prepends e i.val j'.val false hj1]
    exact h4 j' (by omega) hj2 ((change_bit_after i.val false j'.val hj1).trans hj3)

theorem handles_step_use (S : Fin N → Finset (Fin q)) (i : Fin N) (R : Finset (Fin q)) (k : ℕ) :
    Handles S i.val R (k+1) →
      ∃ r ∈ S i ∩ R, Handles S (i.val+1) (R.erase r) k := by
  rintro ⟨σ,H⟩
  let now (j : ℕ) := decide (j = i.val)
  have hc : (errSet (N:=N) now i.val).card ≤ k+1 := by rw [one_error_now i]; omega
  obtain ⟨r,hr,hSi,hRi,_⟩ := H now hc i le_rfl (by simp [now])
  have hr' : σ [true] = some r := by simpa [declPrefix_here,now] using hr
  refine ⟨r,Finset.mem_inter.mpr ⟨hSi,hRi⟩,fun ys => σ (true::ys),fun e he j hj hj' => ?_⟩
  change (errSet (N:=N) e (i.val+1)).card ≤ k at he
  let f := Function.update e i.val true
  have Hf : (errSet (N:=N) f i.val).card ≤ k+1 := by
    dsimp only [f]
    rw [errSet_card_step _ i,updated_suffix_err,current_bit]
    simpa using Nat.add_le_add_right he 1
  have F : f j.val = true := (change_bit_after i.val true j.val hj).trans hj'
  obtain ⟨s,h1,h2,h3,h4⟩ := H f Hf j (by omega) F
  have HC : σ (declPrefix f i.val i.val) = some r := by
    simpa only [f,declPrefix_here,current_bit] using hr'
  have hb : s ≠ r := by
    intro ht
    exact h4 i le_rfl (by omega) (current_bit _ _ _) (HC.trans (congrArg some ht).symm)
  refine ⟨s,?_,h2,Finset.mem_erase.mpr ⟨hb,h3⟩,fun j' hj1 hj2 hj3 => ?_⟩
  · change σ (true :: declPrefix e (i.val+1) j.val) = some s
    rw [← changed_prefix_prepends e i.val j.val true hj]
    exact h1
  · change σ (true :: declPrefix e (i.val+1) j'.val) ≠ some s
    rw [← changed_prefix_prepends e i.val j'.val true hj1]
    exact h4 j' (by omega) hj2 ((change_bit_after i.val true j'.val hj1).trans hj3)

end InfiniteRankPK
end CausalFailureRank
end

section
open scoped ENNReal Classical
set_option autoImplicit false
namespace CausalFailureRank
namespace InfiniteRankPK
variable {N q : ℕ}

theorem declPrefix_ne_nil (e : ℕ → Bool) (i j : ℕ) : declPrefix e i j ≠ [] := by
  intro h
  have H := congrArg List.length h
  simpa [declPrefix] using H

def combineAllocator {q : ℕ} (a b : List Bool → Option (Fin q)) (r : Fin q) : List Bool → Option (Fin q)
  | [] => none
  | false::ys => a ys
  | true::ys => if ys = [] then some r else b ys

theorem handles_step_join (S : Fin N → Finset (Fin q)) (i : Fin N) (R : Finset (Fin q)) (k : ℕ)
    (h0 : Handles S (i.val+1) R (k+1)) (h1 : ∃ r ∈ S i ∩ R, Handles S (i.val+1) (R.erase r) k) :
    Handles S i.val R (k+1) := by
  obtain ⟨σ0,H0⟩ := h0
  obtain ⟨r,hr,σ1,H1⟩ := h1
  obtain ⟨hrS,hrR⟩ := Finset.mem_inter.mp hr
  let σ := combineAllocator σ0 σ1 r
  refine ⟨σ,fun e he j hj hj' => ?_⟩
  have hec := errSet_card_step e i
  have HE : (errSet (N:=N) e i.val).card ≤ k+1 := he
  rw [hec] at HE
  cases h : e i.val
  · have hb : (errSet (N:=N) e (i.val+1)).card ≤ k+1 := by simpa [h] using HE
    have HJ : i.val+1 ≤ j.val := by
      by_contra hb
      have hh : j.val = i.val := by omega
      rw [hh,h] at hj'
      contradiction
    obtain ⟨s,a,b,c,d⟩ := H0 e hb j HJ hj'
    refine ⟨s,?_,b,c,fun j' hk1 hk2 hk3 => ?_⟩
    · rw [declPrefix_step _ _ _ HJ,h]
      exact a
    · have hJ' : i.val+1 ≤ j'.val := by
        by_contra hb
        have hh : j'.val = i.val := by omega
        rw [hh,h] at hk3
        contradiction
      rw [declPrefix_step _ _ _ hJ',h]
      exact d j' hJ' hk2 hk3
  · by_cases s : j.val = i.val
    · have sa : j = i := Fin.ext s
      subst j
      refine ⟨r,?_,hrS,hrR,fun j' hk1 hk2 _ => ?_⟩
      · rw [declPrefix_here,h]
        rfl
      · omega
    · have HJ : i.val+1 ≤ j.val := by omega
      have hb : (errSet (N:=N) e (i.val+1)).card ≤ k := by
        simp only [h,if_true] at HE
        omega
      obtain ⟨s,a,b,c,d⟩ := H1 e hb j HJ hj'
      obtain ⟨hNe,hMem⟩ := Finset.mem_erase.mp c
      refine ⟨s,?_,b,hMem,fun j' hk1 hk2 hk3 => ?_⟩
      · rw [declPrefix_step _ _ _ HJ,h]
        simpa [σ,combineAllocator,declPrefix_ne_nil] using a
      · by_cases t : j'.val = i.val
        · rw [t,declPrefix_here,h]
          simp [σ,combineAllocator,hNe.symm]
        · have HJ' : i.val+1 ≤ j'.val := by omega
          rw [declPrefix_step _ _ _ HJ',h]
          simpa [σ,combineAllocator,declPrefix_ne_nil] using d j' HJ' hk2 hk3

theorem handles_step_iff (S : Fin N → Finset (Fin q)) (i : Fin N) (R : Finset (Fin q)) (k : ℕ) :
    Handles S i.val R (k+1) ↔
      Handles S (i.val+1) R (k+1) ∧ ∃ r ∈ S i ∩ R, Handles S (i.val+1) (R.erase r) k :=
  ⟨fun h => ⟨handles_step_skip S i R (k+1) h,handles_step_use S i R k h⟩,
    fun ⟨ha,hb⟩ => handles_step_join S i R k ha hb⟩

end InfiniteRankPK
end CausalFailureRank
end

section
open scoped ENNReal Classical
set_option autoImplicit false
namespace CausalFailureRank
namespace InfiniteRankPK
variable {N q : ℕ}

theorem rank_above_iff (S : Fin N → Finset (Fin q)) (i : ℕ) (R : Finset (Fin q)) (k : ℕ) :
    (k : ℕ∞) < gameRank S i R ↔ Handles S i R k := by
  constructor
  · intro h
    by_contra hn
    have H : gameRank S i R ≤ (k:ℕ∞) :=
      (iInf_le _ k).trans (iInf_le _ hn)
    exact (not_le_of_gt h) H
  · intro H
    rw [← ENat.natCast_add_one_le_iff]
    apply le_iInf
    intro m
    apply le_iInf
    intro hn
    have lt : k < m := by
      by_contra hn'
      exact hn (handles_rec_mono S i (fun _ h => h) (le_of_not_gt hn') H)
    exact_mod_cast Nat.succ_le_iff.mpr lt

theorem gameRank_at_end (S : Fin N → Finset (Fin q)) (i : ℕ) (R : Finset (Fin q)) (h : N ≤ i) :
    gameRank S i R = ⊤ := by
  apply eq_top_iff.mpr
  rw [← ENat.iSup_natCast]
  exact iSup_le (fun k => ((rank_above_iff S i R k).mpr (handles_past S i R k h)).le)

theorem enat_le_by_threshold (a b : ℕ∞) (h : ∀ k : ℕ, (k : ℕ∞) < a → (k : ℕ∞) < b) : a ≤ b := by
  by_contra hn
  have H := lt_of_not_ge hn
  have hb : b ≠ ⊤ := ne_top_of_lt H
  have E := ENat.natCast_toNat hb
  have J := h b.toNat (by simpa only [E] using H)
  exact lt_irrefl b (by simpa only [E] using J)

theorem gameRank_mono_set (S : Fin N → Finset (Fin q)) (i : ℕ) {R R' : Finset (Fin q)} (h : R ⊆ R') :
    gameRank S i R ≤ gameRank S i R' := by
  apply enat_le_by_threshold
  intro k H
  exact (rank_above_iff S i R' k).mpr (handles_rec_mono S i h le_rfl ((rank_above_iff S i R k).mp H))

theorem gameBadRank_le (S : Fin N → Finset (Fin q)) (i : Fin N) (R : Finset (Fin q)) :
    gameBadRank S i R ≤ gameRank S (i.val+1) R := by
  exact Finset.sup_le (fun r _ => gameRank_mono_set S _ (Finset.erase_subset _ _))

theorem gameRank_rec (S : Fin N → Finset (Fin q)) (i : Fin N) (R : Finset (Fin q)) :
    gameRank S i.val R = min (gameRank S (i.val+1) R) (1+gameBadRank S i R) := by
  have H (k : ℕ) : (k : ℕ∞) < gameRank S i.val R ↔
      (k : ℕ∞) < min (gameRank S (i.val+1) R) (1+gameBadRank S i R) := by
    rw [rank_above_iff,lt_min_iff,rank_above_iff]
    cases k with
    | zero =>
      have A : Handles S i.val R 0 := handles_zero S i.val R
      have B : Handles S (i.val+1) R 0 := handles_zero S (i.val+1) R
      have C : ((0:ℕ) : ℕ∞) < 1+gameBadRank S i R := lt_of_lt_of_le (by norm_num) (le_add_of_nonneg_right bot_le)
      simp [A,B,C]
    | succ k =>
      rw [handles_step_iff]
      have E : (↑(k+1) : ℕ∞) < 1+gameBadRank S i R ↔ (k : ℕ∞) < gameBadRank S i R := by
        rw [ENat.natCast_add]
        change (k:ℕ∞)+1 < 1+gameBadRank S i R ↔ _
        rw [add_comm (k:ℕ∞) 1]
        exact ENat.add_lt_add_iff_left (by simp)
      rw [E,gameBadRank,Finset.lt_sup_iff]
      simp_rw [rank_above_iff]
  exact le_antisymm (enat_le_by_threshold _ _ (fun k => (H k).mp))
    (enat_le_by_threshold _ _ (fun k => (H k).mpr))

end InfiniteRankPK
end CausalFailureRank
end

section
open CausalFailureRank
open scoped ENNReal
set_option autoImplicit false
variable {N q : ℕ}
theorem reference_rank_verified (I : Instance N q) :
    (∀ (i : ℕ) (R : Finset (Fin q)) (k : ℕ), (k : ℕ∞) < rank I i R ↔ Handles I.S i R k) ∧
    (∀ (i : ℕ) (R : Finset (Fin q)), N ≤ i → rank I i R = ⊤) ∧
    ∀ (i : Fin N) (R : Finset (Fin q)),
      rank I i.val R = min (rank I (i.val + 1) R) (1 + db I i R) ∧
      db I i R ≤ rank I (i.val + 1) R := by
  exact ⟨rank_above_iff I.S,gameRank_at_end I.S,fun i R =>
    ⟨gameRank_rec I.S i R,gameBadRank_le I.S i R⟩⟩
end

end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace InfiniteRankPK
variable {N q : ℕ}

theorem infinite_children (I : Instance N q) (i : Fin N) (R : Finset (Fin q))
    (h : rank I i.val R = ⊤) : rank I (i.val+1) R = ⊤ ∧ db I i R = ⊤ := by
  have E := ((reference_rank_verified I).2.2 i R).1
  rw [h] at E
  have hg : rank I (i.val+1) R = ⊤ :=
    top_unique (E.symm ▸ min_le_left (rank I (i.val+1) R) (1+db I i R))
  have hb : (1 : ℕ∞)+db I i R = ⊤ :=
    top_unique (E.symm ▸ min_le_right (rank I (i.val+1) R) (1+db I i R))
  exact ⟨hg,(ENat.add_eq_top.mp hb).resolve_left (by simp)⟩

theorem reference_infinite_success (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q)) (hsel : IsBadChildSelection I sel)
    (i₀ : ℕ) (R₀ : Finset (Fin q)) (r₀ : ℝ)
    (i : ℕ) (hi : i ≤ N) (st : State I) (R : Finset (Fin q)) (r : ℝ)
    (hs : RefGoodEntry st (initMemory i₀ R₀ r₀) i R r) (hrank : rank I i R = ⊤)
    (ω : Sample I) :
    SuccessFrom I .currentPay (noCaps N) (refAction I sel none i₀ R₀ r₀) st ω := by
  let π := refAction I sel none i₀ R₀ r₀
  by_cases hn : i < N
  · let j : Fin N := ⟨i,hn⟩
    obtain ⟨hgood,hbad⟩ := infinite_children I j R hrank
    have H := referenceCut_sound I sel hsel i₀ R₀ r₀ st j R r hs ω
    have hchoice : localChoice (controllerTest I j R r) (ω j).2 = some (0,false) := by
      have E : controllerTest I j R r = fun _ => some false := by
        funext ys
        exact if_pos (show rank I j.val R = ⊤ from hrank)
      rw [E]
      exact localChoice_some_always_false _
    unfold referenceCut at H
    rw [hchoice] at H
    dsimp only at H
    by_cases hbit : false = (ω j).1
    · simp only [if_pos hbit] at H
      obtain ⟨hE,k,hk⟩ := H
      have ih := reference_infinite_success I sel hsel i₀ R₀ r₀ (i+1) (by omega)
        _ R (goodChildRisk I j R r) hE hgood ω
      have Hs := native_success_at_cut I .currentPay (noCaps N) π st ω k
      rw [hk] at Hs
      exact Hs.mpr ih
    · have hbn : db I j R ≠ 0 := by rw [hbad]; simp
      obtain ⟨t,ht,_,_⟩ := hsel j R (db_nonzero_has_tool I j R hbn)
      simp only [if_neg hbit,if_neg hbn,ht] at H
      obtain ⟨_,hR,hE,k,hk⟩ := H
      have ih := reference_infinite_success I sel hsel i₀ R₀ r₀ (i+1) (by omega)
        _ (R.erase t) (badChildRisk I j R r) hE (hR.trans hbad) ω
      have Hs := native_success_at_cut I .currentPay (noCaps N) π st ω k
      rw [hk] at Hs
      exact Hs.mpr ih
  · exact ⟨0,hs.stage.trans (le_antisymm hi (le_of_not_gt hn)),hs.wrong⟩
termination_by N-i
decreasing_by all_goals omega

end InfiniteRankPK
end CausalFailureRank

end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace InfiniteRankPK
variable {N q : ℕ}

noncomputable def maximizingTool (I : Instance N q) (i : Fin N) (R : Finset (Fin q)) :
    Option (Fin q) :=
  if h : ∃ j ∈ I.S i ∩ R, rank I (i.val+1) (R.erase j) = db I i R
  then some h.choose else none

theorem maximizingTool_spec (I : Instance N q) : IsBadChildSelection I (maximizingTool I) := by
  intro i R h
  obtain ⟨j,hj,hE⟩ := Finset.exists_mem_eq_sup (I.S i ∩ R) h
    (fun t => rank I (i.val+1) (R.erase t))
  have E : ∃ j ∈ I.S i ∩ R, rank I (i.val+1) (R.erase j) = db I i R := ⟨j,hj,hE.symm⟩
  refine ⟨E.choose,?_,E.choose_spec⟩
  unfold maximizingTool
  rw [dif_pos E]

def nativeObsCount {I : Instance N q} (st : State I) : ℕ := st.history.countP Event.isObs

theorem blind_reaches_without_observing (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q)) (hsel : IsBadChildSelection I sel)
    (caps : Caps N) (i₀ : ℕ) (R₀ : Finset (Fin q)) (r₀ : ℝ)
    (i : ℕ) (hi : i ≤ N) (st : State I) (R : Finset (Fin q)) (r : ℝ)
    (h : RefGoodEntry st (initMemory i₀ R₀ r₀) i R r) (hrank : rank I i R = ⊤)
    (hH : ((st.calls + remainingWithCorrections I i R : ℕ) : ℕ∞) ≤ caps.H)
    (ω : Sample I) :
    let π := refAction I sel none i₀ R₀ r₀
    ∃ k, (runFrom I .currentPay caps π st ω k).stage = N ∧
      (runFrom I .currentPay caps π st ω k).wrong = ∅ ∧
      nativeObsCount (runFrom I .currentPay caps π st ω k) = nativeObsCount st := by
  let π := refAction I sel none i₀ R₀ r₀
  dsimp only
  by_cases hn : i < N
  · let j : Fin N := ⟨i,hn⟩
    obtain ⟨hg,hb⟩ := infinite_children I j R hrank
    let x := (ω j).1
    let u := reviewedState st j []
    have Etest : controllerTest I j R r [] = some false :=
      if_pos (show rank I j.val R = ⊤ from hrank)
    have H₀ : ((st.calls + ([] : List (I.α j)).length + I.normalCalls j : ℕ) : ℕ∞) ≤ caps.H :=
      blind_normal_fits I j R caps st.calls hH
    have Hstep := reviewed_write_step_capped I sel i₀ R₀ r₀ st j R r h [] ω false caps H₀ Etest
    have hu : u = st := reviewedState_empty st j h.reviews
    change step I .currentPay caps ω u (π u.history) =
      (if false = x then (writtenReport j u false x).advance else wrongWritten j u false x) at Hstep
    by_cases hbit : false = x
    · let t := (writtenReport j u false x).advance
      have ht : runFrom I .currentPay caps π st ω 1 = t := by
        rw [← hu] at ⊢
        exact Hstep.trans (if_pos hbit)
      have hentry : RefGoodEntry t (initMemory i₀ R₀ r₀) (i+1) R (goodChildRisk I j R r) := by
        change RefGoodEntry (writtenReport j u false x).advance _ _ _ _
        rw [← hbit]
        exact reviewed_correct_entry I st _ j R r h [] false
      have hc : ((t.calls + remainingWithCorrections I (i+1) R : ℕ) : ℕ∞) ≤ caps.H :=
        blind_good_budget I j R caps st.calls hH
      have hObs : nativeObsCount t = nativeObsCount st := by
        simp [nativeObsCount,t,writtenReport,State.advance,u,reviewedState,List.countP_append,Event.isObs]
      obtain ⟨k,hstage,hwrong,hcnt⟩ := blind_reaches_without_observing I sel hsel caps
        i₀ R₀ r₀ (i+1) (by omega) t R (goodChildRisk I j R r) hentry hg hc ω
      refine ⟨1+k,?_⟩
      rw [native_run_add,ht]
      exact ⟨hstage,hwrong,hcnt.trans hObs⟩
    · have hbn : db I j R ≠ 0 := by rw [hb]; simp
      obtain ⟨z,hz,hcompat,hzrank⟩ := hsel j R (db_nonzero_has_tool I j R hbn)
      have hzR := (Finset.mem_inter.mp hcompat).2
      let v := wrongWritten j u false x
      let t := commitPaid j v z
      have hv : runFrom I .currentPay caps π st ω 1 = v := by
        rw [← hu] at ⊢
        exact Hstep.trans (if_neg hbit)
      have HC : ((st.calls + ([] : List (I.α j)).length + I.normalCalls j + 1 : ℕ) : ℕ∞) ≤ caps.H :=
        blind_correction_fits I j R z hzR caps st.calls hH
      have hstep := ref_wrong_commit_step_capped I sel i₀ R₀ r₀ st j R r h [] ω false x hbit caps HC z hbn hz hcompat
      have ht : runFrom I .currentPay caps π st ω 2 = t := by
        rw [runFrom,hv]
        exact hstep
      have hentry : RefGoodEntry t (initMemory i₀ R₀ r₀) (i+1) (R.erase z) (badChildRisk I j R r) :=
        reviewed_commit_entry I st _ j R r h [] false x hbit z
      have hc : ((t.calls+remainingWithCorrections I (i+1) (R.erase z) : ℕ) : ℕ∞) ≤ caps.H :=
        blind_bad_budget I j R z hzR caps st.calls hH
      have hObs : nativeObsCount t = nativeObsCount st := by
        simp [nativeObsCount,t,v,commitPaid,wrongWritten,writtenReport,State.advance,u,reviewedState,
          List.countP_append,Event.isObs]
      obtain ⟨k,hstage,hwrong,hcnt⟩ := blind_reaches_without_observing I sel hsel caps
        i₀ R₀ r₀ (i+1) (by omega) t (R.erase z) (badChildRisk I j R r) hentry (hzrank.trans hb) hc ω
      refine ⟨2+k,?_⟩
      rw [native_run_add,ht]
      exact ⟨hstage,hwrong,hcnt.trans hObs⟩
  · exact ⟨0,h.stage.trans (le_antisymm hi (le_of_not_gt hn)),h.wrong,rfl⟩
termination_by N-i
decreasing_by all_goals omega

end InfiniteRankPK
end CausalFailureRank

end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace InfiniteRankPK
variable {N q : ℕ}

noncomputable def feeCharge {I : Instance N q} : Event I → ℝ
  | .executed i j => I.f i j
  | _ => 0

def paidTag {I : Instance N q} : Event I → ℕ
  | .executed _ _ => 1
  | _ => 0

noncomputable def feeSum {I : Instance N q} (st : State I) : ℝ :=
  (st.history.map feeCharge).sum

def paidCount {I : Instance N q} (st : State I) : ℕ :=
  (st.history.map paidTag).sum

theorem fee_le_fmax (I : Instance N q) (i : Fin N) (j : Fin q) (h : j ∈ I.S i) :
    I.f i j ≤ fmax I := by
  let fees := Finset.univ.biUnion fun i => (I.S i).image (I.f i)
  have H : I.f i j ∈ fees := Finset.mem_biUnion.mpr
    ⟨i,Finset.mem_univ _,Finset.mem_image_of_mem _ h⟩
  unfold fmax
  rw [dif_pos (show fees.Nonempty from ⟨_,H⟩)]
  exact Finset.le_max' _ _ H

theorem fmax_nonneg (I : Instance N q) : 0 ≤ fmax I := by
  by_cases h : ∃ i j, j ∈ I.S i
  · obtain ⟨i,j,hj⟩ := h
    exact (I.f_nonneg i j).trans (fee_le_fmax I i j hj)
  · unfold fmax
    dsimp only
    split
    next H =>
      obtain ⟨x,hx⟩ := H
      obtain ⟨i,_,hx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨j,hj,_⟩ := Finset.mem_image.mp hx
      exact (h ⟨i,j,hj⟩).elim
    next H => exact le_rfl

theorem refAction_ne_execute (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q)) (cap : Option (Fin N → ℕ))
    (i : ℕ) (R : Finset (Fin q)) (r : ℝ) (h : History I) (j : Fin N) :
    refAction I sel cap i R r h ≠ .execute j := by
  unfold refAction
  dsimp only
  repeat' first | split | solve | (intro h; contradiction)

theorem native_step_progress_stage_le_N (I : Instance N q) (κ : Contract) (caps : Caps N)
    (ω : Sample I) (st : State I) (a : Action N q) (h : st.stage ≤ N) :
    (step I κ caps ω st a).stage ≤ N := by
  unfold step
  split
  · exact h
  · cases a <;> dsimp only <;> (try simp only [State.atStage]) <;> (repeat' first | split | solve
      | exact h
      | (simp only [State.advance,State.halt] <;> omega))

theorem fee_step_change (I : Instance N q) (caps : Caps N)
    (ω : Sample I) (st : State I) (a : Action N q) (ha : ∀ j, a ≠ .execute j) :
    let t := step I .currentPay caps ω st a
    (paidCount t = paidCount st ∧ feeSum t = feeSum st ∧ t.unused = st.unused) ∨
    (paidCount t = paidCount st+1 ∧ feeSum t ≤ feeSum st+fmax I ∧
      t.stage = st.stage+1 ∧ t.unused.card+1 = st.unused.card) := by
  dsimp only
  unfold step
  split
  · left; simp
  · cases a <;> dsimp only
    case review =>
      unfold State.atStage
      split <;> (try dsimp only) <;> (repeat' first | split | solve
        | left; simp [State.halt,paidCount,feeSum,paidTag,feeCharge,List.map_append,List.sum_append])
    case write b =>
      unfold State.atStage
      split <;> (try dsimp only) <;> (repeat' first | split | solve
        | left; simp [State.advance,State.halt,paidCount,feeSum,paidTag,feeCharge,List.map_append,List.sum_append])
    case decline =>
      unfold State.atStage
      split <;> (try dsimp only) <;> (repeat' first | split | solve
        | left; simp [State.advance,State.halt,paidCount,feeSum,paidTag,feeCharge,List.map_append,List.sum_append])
    case execute j => exact (ha j rfl).elim
    case stop =>
      left
      exact ⟨rfl,rfl,rfl⟩
    case commit j =>
      unfold State.atStage
      split
      next hs =>
        split
        next hc =>
          dsimp only
          split
          next hcap =>
            right
            refine ⟨?_,?_,rfl,?_⟩
            · simp [State.advance,paidCount,paidTag,List.map_append,List.sum_append,Nat.add_assoc]
            · simp only [State.advance,feeSum,List.map_append,List.sum_append,List.map_cons,List.map_nil,
                List.sum_cons,List.sum_nil,feeCharge,add_zero,zero_add]
              exact add_le_add (le_refl _) (fee_le_fmax I ⟨st.stage,hs⟩ j hcap.2.1)
            · have hn := Finset.card_erase_add_one hcap.2.2
              exact hn
          next _ => exact Or.inl ⟨rfl,rfl,rfl⟩
        next _ => simp only [ite_self]; exact Or.inl ⟨rfl,rfl,rfl⟩
      next _ => exact Or.inl ⟨rfl,rfl,rfl⟩

structure FeeAccounting {I : Instance N q} (st : State I) : Prop where
  stage : st.stage ≤ N
  countStage : paidCount st ≤ st.stage
  countStock : paidCount st + st.unused.card ≤ q
  budget : feeSum st ≤ (paidCount st : ℝ) * fmax I

theorem feeAccounting_step (I : Instance N q) (caps : Caps N)
    (ω : Sample I) (st : State I) (a : Action N q) (ha : ∀ j, a ≠ .execute j)
    (hs : FeeAccounting st) : FeeAccounting (step I .currentPay caps ω st a) := by
  let t := step I .currentPay caps ω st a
  change FeeAccounting t
  have H := fee_step_change I caps ω st a ha
  have hm := native_step_stage_mono I .currentPay caps ω st a
  have htN : t.stage ≤ N := native_step_progress_stage_le_N I .currentPay caps ω st a hs.stage
  rcases H with ⟨hc,hf,hu⟩ | ⟨hc,hf,ht,hu⟩
  · have hc : paidCount t = paidCount st := hc
    have hu : t.unused = st.unused := hu
    have hf : feeSum t = feeSum st := hf
    exact ⟨htN,by rw [hc]; exact hs.countStage.trans hm,
      by rw [hc,hu]; exact hs.countStock,by rw [hc,hf]; exact hs.budget⟩
  · have hc : paidCount t = paidCount st+1 := hc
    have ht : t.stage = st.stage+1 := ht
    have hu : t.unused.card+1 = st.unused.card := hu
    have hf : feeSum t ≤ feeSum st+fmax I := hf
    refine ⟨htN,by rw [hc,ht]; exact Nat.succ_le_succ hs.countStage,?_,?_⟩
    · have H := hs.countStock
      rw [hc]
      omega
    · rw [hc,Nat.cast_succ,add_mul,one_mul]
      exact hf.trans (add_le_add hs.budget (le_refl _))

theorem feeAccounting_run (I : Instance N q) (caps : Caps N)
    (π : History I → Action N q) (hπ : ∀ h j, π h ≠ .execute j) (st : State I)
    (ω : Sample I) (hs : FeeAccounting st) (n : ℕ) :
    FeeAccounting (runFrom I .currentPay caps π st ω n) := by
  induction n with
  | zero => exact hs
  | succ n ih => exact feeAccounting_step I caps ω _ _ (hπ _) ih

theorem feeAccounting_entry (I : Instance N q) (i : ℕ) (R : Finset (Fin q)) (hi : i ≤ N) :
    FeeAccounting (entryState I i R) := by
  refine ⟨hi,by simp [paidCount,entryState],?_,by simp [feeSum,paidCount,entryState]⟩
  simpa [paidCount,entryState] using Finset.card_le_univ R

theorem sum_charge_split {I : Instance N q} (h : History I) :
    (h.map Event.charge).sum = (h.map Event.obsCharge).sum + (h.map feeCharge).sum := by
  induction h with
  | nil => simp
  | cons e h ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    cases e <;> simp [Event.charge,Event.obsCharge,feeCharge] <;> ring

theorem ref_fee_bound_pathwise (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q))
    (i : ℕ) (R : Finset (Fin q)) (hi : i ≤ N) (r : ℝ) (ω : Sample I) (caps : Caps N) :
    billFrom I .currentPay caps (refAction I sel none i R r) (entryState I i R) ω ≤
      obsBillFrom I .currentPay caps (refAction I sel none i R r) (entryState I i R) ω +
        ENNReal.ofReal ((min N q : ℕ) * fmax I) := by
  let π := refAction I sel none i R r
  let st := entryState I i R
  let X (n : ℕ) := runFrom I .currentPay caps π st ω n
  let B : ℝ := ((min N q : ℕ) : ℝ) * fmax I
  change billFrom I .currentPay caps π st ω ≤ obsBillFrom I .currentPay caps π st ω + _
  unfold billFrom
  apply iSup_le
  intro n
  have H := feeAccounting_run I caps π (refAction_ne_execute I sel none i R r) st ω
    (feeAccounting_entry I i R hi) n
  have hc : paidCount (X n) ≤ min N q :=
    le_min (H.countStage.trans H.stage) (by
      have Hs : paidCount (X n) + (X n).unused.card ≤ q := H.countStock
      omega)
  have hc' : (paidCount (X n) : ℝ) ≤ ((min N q : ℕ) : ℝ) := by exact_mod_cast hc
  have hf : feeSum (X n) ≤ B :=
    H.budget.trans (mul_le_mul_of_nonneg_right hc' (fmax_nonneg I))
  have ho : 0 ≤ pastObs (X n) := by
    have H := pastObs_le_run I .currentPay caps π st ω n
    exact H
  have hb : 0 ≤ B := mul_nonneg (by positivity) (fmax_nonneg I)
  have hobs : ENNReal.ofReal (pastObs (X n)) ≤ obsBillFrom I .currentPay caps π st ω := by
    have H := le_iSup (fun k => ENNReal.ofReal (pastObs (X k) - pastObs st)) n
    change ENNReal.ofReal (pastObs (X n) - 0) ≤ _ at H
    simpa [obsBillFrom,pastObs,st,entryState,X] using H
  change ENNReal.ofReal (((X n).history.map Event.charge).sum - 0) ≤ _
  rw [sub_zero,sum_charge_split]
  change ENNReal.ofReal (pastObs (X n) + feeSum (X n)) ≤ _
  calc
    _ ≤ ENNReal.ofReal (pastObs (X n) + B) := ENNReal.ofReal_le_ofReal (add_le_add (le_refl _) hf)
    _ = ENNReal.ofReal (pastObs (X n)) + ENNReal.ofReal B := ENNReal.ofReal_add ho hb
    _ ≤ _ := add_le_add hobs (le_refl _)

end InfiniteRankPK
end CausalFailureRank

end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace InfiniteRankPK
variable {N q : ℕ}

theorem native_obsCount_mono (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (st : State I) (ω : Sample I) (k : ℕ) :
    nativeObsCount st ≤ nativeObsCount (runFrom I κ caps π st ω k) := by
  obtain ⟨es,he⟩ := run_history_append I κ caps ω st π k
  rw [nativeObsCount,nativeObsCount,he,List.countP_append]
  omega

theorem terminal_step_obsCount (I : Instance N q) (κ : Contract) (caps : Caps N)
    (ω : Sample I) (st : State I) (a : Action N q) (hstage : st.stage = N) :
    nativeObsCount (step I κ caps ω st a) = nativeObsCount st := by
  have E (f : Fin N → State I) : st.atStage f = st.halt :=
    dif_neg (by simp [hstage])
  unfold step
  split
  · rfl
  · cases a <;> dsimp only <;> (try rw [E]) <;> try rfl
    split
    · split <;> simp [nativeObsCount,List.countP_append,Event.isObs,State.halt]
    · rfl

theorem terminal_run_obsCount (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (st : State I) (ω : Sample I) (k : ℕ)
    (hstage : st.stage = N) (hgood : st.wrong = ∅) :
    nativeObsCount (runFrom I κ caps π st ω k) = nativeObsCount st := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have H := (native_run_terminal I κ caps π st ω k hstage hgood).1
    rw [runFrom,terminal_step_obsCount I κ caps ω _ _ H,ih]

theorem blind_all_prefix_counts (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (st : State I) (ω : Sample I) (k : ℕ)
    (hstage : (runFrom I κ caps π st ω k).stage = N)
    (hgood : (runFrom I κ caps π st ω k).wrong = ∅)
    (hcount : nativeObsCount (runFrom I κ caps π st ω k) = nativeObsCount st)
    (n : ℕ) :
    nativeObsCount (runFrom I κ caps π st ω n) = nativeObsCount st := by
  by_cases hn : n ≤ k
  · have H := native_obsCount_mono I κ caps π (runFrom I κ caps π st ω n) ω (k-n)
    rw [← native_run_add,Nat.add_sub_of_le hn,hcount] at H
    exact H.antisymm (native_obsCount_mono I κ caps π st ω n)
  · have E : n = k + (n-k) := by omega
    rw [E,native_run_add,terminal_run_obsCount I κ caps π _ ω _ hstage hgood,hcount]

theorem pastObs_zero_of_no_obs {I : Instance N q} (st : State I) (h : nativeObsCount st = 0) :
    pastObs st = 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,hist⟩ := st
  simp only [nativeObsCount,pastObs] at h ⊢
  induction hist with
  | nil => simp
  | cons e hist ih =>
    cases e <;> simp only [List.countP_cons,Event.isObs,Event.obsCharge, Bool.false_eq_true,
      if_true,if_false,List.map_cons,List.sum_cons,zero_add] at h ⊢ <;> first | exact ih h | omega

theorem exact_infinite_rank (I : Instance N q) (hrank : rank I 0 Finset.univ = ⊤) (caps : Caps N)
    (hH : ((∑ i, I.normalCalls i + min N q : ℕ) : ℕ∞) ≤ caps.H) :
    ∃ π : History I → Action N q, ∀ ω,
      (∀ n, (runFrom I .currentPay caps π (initState I) ω n).history.countP Event.isObs = 0) ∧
      SuccessFrom I .currentPay caps π (initState I) ω ∧
      billFrom I .currentPay caps π (initState I) ω ≤ ENNReal.ofReal ((min N q : ℕ) * fmax I) := by
  let sel := maximizingTool I
  let π := refAction I sel none 0 Finset.univ (1/4)
  let st := initState I
  refine ⟨π,fun ω => ?_⟩
  have Hcap : ((st.calls + remainingWithCorrections I 0 Finset.univ : ℕ) : ℕ∞) ≤ caps.H := by
    simpa [st,initState,remainingWithCorrections,futureNormalCalls] using hH
  obtain ⟨k,hs,hw,hc⟩ := blind_reaches_without_observing I sel (maximizingTool_spec I) caps
    0 Finset.univ (1/4) 0 (Nat.zero_le _) st Finset.univ (1/4)
    (reference_entry_is_good I 0 Finset.univ (1/4)) hrank Hcap ω
  have hcounts (n : ℕ) : nativeObsCount (runFrom I .currentPay caps π st ω n) = 0 :=
    (blind_all_prefix_counts I .currentPay caps π st ω k hs hw hc n).trans rfl
  refine ⟨hcounts,⟨k,hs,hw⟩,?_⟩
  have B := ref_fee_bound_pathwise I sel 0 Finset.univ (Nat.zero_le _) (1/4) ω caps
  have obs0 : obsBillFrom I .currentPay caps π st ω = 0 := by
    unfold obsBillFrom
    have H (n : ℕ) := pastObs_zero_of_no_obs _ (hcounts n)
    change (⨆ n, ENNReal.ofReal (pastObs (runFrom I .currentPay caps π st ω n) - pastObs st)) = 0
    rw [show pastObs st = 0 from rfl]
    simp only [H,sub_zero,ENNReal.ofReal_zero,iSup_const]
  change billFrom I .currentPay caps π st ω ≤ obsBillFrom I .currentPay caps π st ω + _ at B
  rwa [obs0,zero_add] at B

end InfiniteRankPK
end CausalFailureRank

end

section
open MeasureTheory CausalFailureRank CausalFailureRank.InfiniteRankPK
open scoped ENNReal Classical
set_option autoImplicit false
variable {N q : ℕ}
theorem solution (I : Instance N q) (hrank : rank I 0 Finset.univ = ⊤) (caps : Caps N)
    (hH : ((∑ i, I.normalCalls i + min N q : ℕ) : ℕ∞) ≤ caps.H) :
    ∃ π : History I → Action N q, ∀ ω,
      (∀ n, (runFrom I .currentPay caps π (initState I) ω n).history.countP Event.isObs = 0) ∧
      SuccessFrom I .currentPay caps π (initState I) ω ∧
      billFrom I .currentPay caps π (initState I) ω ≤ ENNReal.ofReal ((min N q : ℕ) * fmax I) := by
  exact CausalFailureRank.InfiniteRankPK.exact_infinite_rank I hrank caps hH

end
