-- Prove2me | solution 1 for CausalFailureRank.truncated_controller
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-08T16:30:22.35679+00:00
-- url     : https://prove2.me/submissions/48676640-c77e-4765-9074-544f14d38b9e

import Definitions.hex_df.hex_bf.Def_CausalFailureRank_V
import Definitions.hex_1f.hex_96.Def_CausalFailureRank_Qualifies
import Definitions.hex_3b.hex_53.Def_CausalFailureRank_refController
import Definitions.hex_4e.hex_13.Def_CausalFailureRank_J
import Definitions.hex_80.hex_2c.Def_CausalFailureRank_coefficient
import Mathlib.Data.Finset.Card
import Definitions.hex_35.hex_10.Def_CausalFailureRank_Qanalytic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Definitions.hex_64.hex_27.Def_CausalFailureRank_tapeLaw
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

section

open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace TruncatedControllerPK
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

end TruncatedControllerPK
end CausalFailureRank

end
open CausalFailureRank.TruncatedControllerPK

section

open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace TruncatedControllerPK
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

end TruncatedControllerPK
end CausalFailureRank

end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace TruncatedControllerPK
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

end TruncatedControllerPK
end CausalFailureRank

end

section
open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false
namespace CausalFailureRank
namespace TruncatedControllerPK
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

end TruncatedControllerPK
end CausalFailureRank
end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace TruncatedControllerPK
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

end TruncatedControllerPK
end CausalFailureRank

end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace TruncatedControllerPK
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

end TruncatedControllerPK
end CausalFailureRank
end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace TruncatedControllerPK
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

end TruncatedControllerPK
end CausalFailureRank

end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace TruncatedControllerPK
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

end TruncatedControllerPK
end CausalFailureRank

end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace TruncatedControllerPK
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

end TruncatedControllerPK
end CausalFailureRank

end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace TruncatedControllerPK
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

end TruncatedControllerPK
end CausalFailureRank

end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace TruncatedControllerPK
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

end TruncatedControllerPK
end CausalFailureRank

end

section

open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace TruncatedControllerPK
variable {N q : ℕ}

theorem trunc_log_two_ge_half : (1/2 : ℝ) ≤ Real.log 2 := by
  have H := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at H
  linarith

theorem trunc_nat_add_le_pow (k : ℕ) (hk : 2 ≤ k) : k+2 ≤ 2^k := by
  obtain ⟨j,rfl⟩ : ∃ j, k=j+2 := ⟨k-2,by omega⟩
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show j.succ+2 = (j+2)+1 by omega,pow_succ]
    omega

theorem trunc_B_le_base (r : ℝ) (hr : 0 < r) (hq : r ≤ 1/4)
    (j : ℕ) (hj : 1 ≤ j) :
    B j r ≤ B 1 r := by
  have hX : (4:ℝ) ≤ 1/r := (le_div_iff₀ hr).mpr (by linarith)
  have hc : (2:ℕ) ≤ B 1 r := by
    have H := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num : (0:ℝ) < 4) hX
    have E : Real.logb 2 4 = 2 := by
      rw [show (4:ℝ) = 2^(2:ℕ) by norm_num,Real.logb_pow]; norm_num
    rw [E] at H
    exact_mod_cast H.trans (Nat.le_ceil _)
  obtain ⟨k,rfl⟩ : ∃ k, j=k+1 := ⟨j-1,by omega⟩
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [show k.succ+1=k+2 by omega,B]
    apply Nat.ceil_le.mpr
    apply (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mpr
    rw [Real.rpow_natCast]
    have H := (Nat.add_le_add_right (ih (by omega)) 2).trans (trunc_nat_add_le_pow (B 1 r) hc)
    change (2:ℝ)+(B (k+1) r:ℝ) ≤ (2:ℝ)^B 1 r
    rw [add_comm]
    exact_mod_cast H

theorem trunc_pj_ge (r : ℝ) (hr : 0 < r) (hq : r ≤ 1/4)
    (j : ℕ) (hj : 1 ≤ j) : r/12 ≤ pj j r := by
  have hX : (4:ℝ) ≤ 1/r := (le_div_iff₀ hr).mpr (by linarith)
  have hLog : Real.logb 2 (1/r) ≤ 2*(1/r-1) := by
    unfold Real.logb
    apply (div_le_iff₀ (Real.log_pos (by norm_num))).mpr
    have H := Real.log_le_sub_one_of_pos (one_div_pos.mpr hr)
    have E := mul_le_mul_of_nonneg_left trunc_log_two_ge_half (show 0 ≤ 2*(1/r-1) by linarith)
    linarith
  have hC : (B 1 r : ℝ) ≤ 2*(1/r)-1 := by
    have H : (B 1 r : ℝ) ≤ Real.logb 2 (1/r)+1 := by
      unfold B
      exact (Nat.ceil_lt_add_one ((Real.logb_nonneg (by norm_num) (by linarith)))).le
    linarith
  have hD : (B j r : ℝ) ≤ (B 1 r : ℝ) := by exact_mod_cast trunc_B_le_base r hr hq j hj
  unfold pj
  apply (le_div_iff₀ (by positivity)).mpr
  have E := mul_le_mul_of_nonneg_left (show 4*(1+(B j r:ℝ)) ≤ 8*(1/r) by linarith) (show 0 ≤ r/12 by positivity)
  have K : r/12 * (8*(1/r)) = 2/3 := by field_simp <;> norm_num
  rw [K] at E
  linarith

theorem trunc_target_ge (I : Instance N q) (i : Fin N) (R : Finset (Fin q))
    (r : ℝ) (hr : 0 < r) (hq : r ≤ 1/4) (hd : db I i R ≠ ⊤) :
    r/12 ≤ target I i R r := by
  unfold target
  split
  · linarith
  · rename_i h
    apply trunc_pj_ge r hr hq
    have H := ENat.natCast_toNat hd
    by_contra hn
    have E : (db I i R).toNat = 0 := by omega
    exact h (by simpa [E] using H.symm)

end TruncatedControllerPK
end CausalFailureRank
end

section

section
open Set
open scoped ENNReal Classical
set_option autoImplicit false
namespace CausalFailureRank
namespace TruncatedControllerPK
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

end TruncatedControllerPK
end CausalFailureRank
end

section
open scoped ENNReal Classical
set_option autoImplicit false
namespace CausalFailureRank
namespace TruncatedControllerPK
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

end TruncatedControllerPK
end CausalFailureRank
end

section
open scoped ENNReal Classical
set_option autoImplicit false
namespace CausalFailureRank
namespace TruncatedControllerPK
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

end TruncatedControllerPK
end CausalFailureRank
end

section
open scoped ENNReal Classical
set_option autoImplicit false
namespace CausalFailureRank
namespace TruncatedControllerPK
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

end TruncatedControllerPK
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

open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace TruncatedControllerPK
variable {N q : ℕ}

theorem trunc_child_risk_lower (I : Instance N q) (i : Fin N) (R : Finset (Fin q))
    (r : ℝ) (hr : 0 < r) (hq : r ≤ 1/4) :
    r/2 ≤ goodChildRisk I i R r ∧ r/2 ≤ badChildRisk I i R r := by
  by_cases hI : rank I i.val R = ⊤
  · rw [goodChildRisk, badChildRisk, if_pos hI,if_pos hI]
    constructor <;> linarith
  · rw [goodChildRisk,badChildRisk,if_neg hI,if_neg hI]
    refine ⟨le_rfl, le_min (by linarith) ?_⟩
    obtain ⟨hp,hp'⟩ := target_pos_le_quarter I i R r hr hq
    apply (le_div_iff₀ (by positivity)).mpr
    have H := mul_le_mul_of_nonneg_left (show 2*target I i R r ≤ 2 by linarith) (show 0≤ r/2 by positivity)
    linarith

theorem trunc_entry_target (I : Instance N q) (i : Fin N) (R : Finset (Fin q))
    (δ r : ℝ) (hδ : 0 < δ) (hq : r ≤ 1/4)
    (hmin : δ / 2^(i.val+1) ≤ r) (hrank : rank I i.val R ≠ ⊤) :
    δ / CN N ≤ target I i R r := by
  have hr : 0 < r := (div_pos hδ (by positivity)).trans_le hmin
  have hdb : db I i R ≠ ⊤ := by
    intro ht
    have hg : rank I (i.val+1) R = ⊤ := top_unique (ht ▸ gameBadRank_le I.S i R)
    apply hrank
    have H := gameRank_rec I.S i R
    change rank I i.val R = min (rank I (i.val+1) R) (1+db I i R) at H
    simpa [hg,ht] using H
  refine le_trans ?_ (trunc_target_ge I i R r hr hq hdb)
  have he : δ / (2:ℝ)^(i.val+1) / 12 = δ/(12*2^(i.val+1)) := by ring
  have H := div_le_div_of_nonneg_right hmin (by norm_num : (0:ℝ)≤ 12)
  rw [he] at H
  refine le_trans ?_ H
  unfold CN
  rw [pow_succ]
  apply div_le_div_of_nonneg_left hδ.le (by positivity)
  have E : (2:ℝ)^(i.val+1) ≤ 2^N := pow_le_pow_right₀ (by norm_num) (by omega)
  nlinarith

theorem trunc_sprt_stop_mono (I : Instance N q) (i : Fin N) (t : ℕ → I.α i)
    {p p' : ℝ} (h : p ≤ p') :
    stopTime (sprtRule I i p') t ≤ stopTime (sprtRule I i p) t := by
  classical
  have H (n : ℕ) : (sprtRule I i p (tapePrefix t n)).isSome →
      (sprtRule I i p' (tapePrefix t n)).isSome := by
    unfold sprtRule
    split
    · rename_i e
      simp only [if_pos (e.trans h),Option.isSome_some]; exact id
    · simp
  by_cases e : ∃ n, (sprtRule I i p (tapePrefix t n)).isSome
  · have e' : ∃ n, (sprtRule I i p' (tapePrefix t n)).isSome :=
      ⟨_,H _ (Nat.find_spec e)⟩
    rw [stopTime,stopTime,dif_pos e,dif_pos e']
    exact_mod_cast Nat.find_min' e' (H _ (Nat.find_spec e))
  · rw [show stopTime (sprtRule I i p) t = ⊤ by rw [stopTime,dif_neg e]]
    exact le_top

end TruncatedControllerPK
end CausalFailureRank


end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace TruncatedControllerPK
variable {N q : ℕ}

def futureQuota (Q : Fin N → ℕ) (i : ℕ) : ℕ :=
  ∑ j : Fin N, if i ≤ j.val then Q j else 0

def remainingWithReviews (I : Instance N q) (Q : Fin N → ℕ) (i : ℕ) (R : Finset (Fin q)) : ℕ :=
  futureQuota Q i + remainingWithCorrections I i R

theorem futureQuota_step (Q : Fin N → ℕ) (i : Fin N) :
    futureQuota Q i.val = Q i + futureQuota Q (i.val+1) := by
  unfold futureQuota
  have E (j : Fin N) :
      (if i.val ≤ j.val then Q j else 0) =
        (if j = i then Q j else 0) +
        (if i.val+1 ≤ j.val then Q j else 0) := by
    by_cases h : j = i
    · subst j
      simp
    · have hne : j.val ≠ i.val := fun e => h (Fin.ext e)
      by_cases hl : i.val ≤ j.val
      · simp [h,hl,show i.val+1 ≤ j.val by omega]
      · simp [h,hl,show ¬ i.val+1 ≤ j.val by omega]
  simp_rw [E,Finset.sum_add_distrib]
  simp

theorem trunc_budget_local (I : Instance N q) (Q : Fin N → ℕ) (i : Fin N) (R : Finset (Fin q))
    (caps : Caps N) (calls n : ℕ) (hn : n ≤ Q i)
    (h : ((calls + remainingWithReviews I Q i.val R : ℕ) : ℕ∞) ≤ caps.H) :
    ((calls + n + remainingWithCorrections I i.val R : ℕ) : ℕ∞) ≤ caps.H := by
  apply le_trans _ h
  norm_cast
  unfold remainingWithReviews
  rw [futureQuota_step]
  omega

theorem trunc_budget_next_good (I : Instance N q) (Q : Fin N → ℕ) (i : Fin N) (R : Finset (Fin q))
    (caps : Caps N) (calls n : ℕ) (hn : n ≤ Q i)
    (h : ((calls + remainingWithReviews I Q i.val R : ℕ) : ℕ∞) ≤ caps.H) :
    ((calls + n + I.normalCalls i + remainingWithReviews I Q (i.val+1) R : ℕ) : ℕ∞) ≤ caps.H := by
  apply le_trans _ h
  norm_cast
  unfold remainingWithReviews remainingWithCorrections
  rw [futureQuota_step,futureNormalCalls_step]
  omega

theorem trunc_budget_next_bad (I : Instance N q) (Q : Fin N → ℕ) (i : Fin N) (R : Finset (Fin q))
    (j : Fin q) (hj : j ∈ R) (caps : Caps N) (calls n : ℕ) (hn : n ≤ Q i)
    (h : ((calls + remainingWithReviews I Q i.val R : ℕ) : ℕ∞) ≤ caps.H) :
    ((calls + n + I.normalCalls i + 1 + remainingWithReviews I Q (i.val+1) (R.erase j) : ℕ) : ℕ∞)
      ≤ caps.H := by
  apply le_trans _ h
  norm_cast
  unfold remainingWithReviews remainingWithCorrections
  rw [futureQuota_step,futureNormalCalls_step]
  have hR := Finset.card_erase_add_one hj
  have hi := i.isLt
  omega

theorem trunc_budget_init (I : Instance N q) (Q : Fin N → ℕ) (caps : Caps N)
    (h : ((∑ i, I.normalCalls i + ∑ i, Q i + min N q : ℕ) : ℕ∞) ≤ caps.H) :
    (↑(remainingWithReviews I Q 0 Finset.univ) : ℕ∞) ≤ caps.H := by
  simpa [remainingWithReviews,remainingWithCorrections,futureNormalCalls,futureQuota,add_comm,
    add_left_comm,add_assoc] using h

theorem trunc_review_action (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q)) (Q : Fin N → ℕ)
    (i₀ : ℕ) (R₀ : Finset (Fin q)) (r₀ : ℝ) (st : State I) (i : Fin N)
    (R : Finset (Fin q)) (r : ℝ) (h : RefGoodEntry st (initMemory i₀ R₀ r₀) i.val R r)
    (ys : List (I.α i)) :
    refAction I sel (some Q) i₀ R₀ r₀ (reviewedState st i ys).history =
      match controllerTest I i R r ys with
      | some b => .write b
      | none => if ys.length < Q i then .review else .stop := by
  change refActionCore I sel (some Q)
    ((reviewedState st i ys).history.foldl (refUpdate I) (initMemory i₀ R₀ r₀))
    (reviewedState st i ys).history = _
  rw [reviewedState_mem,h.memory]
  unfold refActionCore
  simp only [initMemory, Fin.isLt,dif_pos,Bool.false_eq_true,if_false]
  have obs := reviewedState_obs st (initMemory i₀ R₀ r₀) i R r h ys
  simp only [obs,controllerTest]
  split <;> rfl

theorem trunc_wrong_action (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q)) (Q : Fin N → ℕ)
    (i₀ : ℕ) (R₀ : Finset (Fin q)) (r₀ : ℝ) (st : State I) (i : Fin N)
    (R : Finset (Fin q)) (r : ℝ) (h : RefGoodEntry st (initMemory i₀ R₀ r₀) i.val R r)
    (ys : List (I.α i)) (b x : Bool) (hw : b ≠ x) :
    refAction I sel (some Q) i₀ R₀ r₀ (wrongWritten i (reviewedState st i ys) b x).history =
      refAction I sel none i₀ R₀ r₀ (wrongWritten i (reviewedState st i ys) b x).history := by
  change refActionCore I sel (some Q)
    ((wrongWritten i (reviewedState st i ys) b x).history.foldl (refUpdate I) (initMemory i₀ R₀ r₀)) _ =
    refActionCore I sel none
    ((wrongWritten i (reviewedState st i ys) b x).history.foldl (refUpdate I) (initMemory i₀ R₀ r₀)) _
  rw [wrongWritten_memory I st _ i R r h ys b x hw]
  unfold refActionCore
  simp only [Fin.isLt,dif_pos,if_true] <;> rfl

theorem trunc_review_run (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q)) (Q : Fin N → ℕ) (caps : Caps N)
    (hq : ∀ i, (Q i : ℕ∞) ≤ caps.Q i)
    (i₀ : ℕ) (R₀ : Finset (Fin q)) (r₀ : ℝ) (st : State I) (i : Fin N)
    (R : Finset (Fin q)) (r : ℝ) (h : RefGoodEntry st (initMemory i₀ R₀ r₀) i.val R r)
    (hH : ((st.calls + remainingWithReviews I Q i.val R : ℕ) : ℕ∞) ≤ caps.H)
    (ω : Sample I) (n : ℕ) (hN : n ≤ Q i)
    (hn : ∀ k < n, controllerTest I i R r (tapePrefix (ω i).2 k) = none) :
    runFrom I .currentPay caps (refAction I sel (some Q) i₀ R₀ r₀) st ω n =
       reviewedState st i (tapePrefix (ω i).2 n) := by
  induction n with
  | zero => exact (reviewedState_empty st i h.reviews).symm
  | succ n ih =>
    let ys := tapePrefix (ω i).2 n
    let u := reviewedState st i ys
    have H := ih (by omega) fun k hk => hn k (Nat.lt_succ_of_lt hk)
    have H' := trunc_review_action I sel Q i₀ R₀ r₀ st i R r h ys
    rw [hn n (Nat.lt_succ_self n)] at H'
    have hlen : ys.length = n := by simp [ys,tapePrefix]
    have hnQ : n < Q i := by omega
    rw [hlen,if_pos hnQ] at H'
    rw [runFrom,H]
    change step I .currentPay caps ω u (refAction I sel (some Q) i₀ R₀ r₀ u.history) = _
    rw [H',step,if_neg (show ¬u.halted = true by simp [u,reviewedState,h.openRun])]
    rw [atStage_same u i h.stage]
    have hu : u.reviews = n := hlen
    have he : u.phase = .reviewing ∧ (u.reviews : ℕ∞) < caps.Q i ∧
        ((u.calls+1 : ℕ) : ℕ∞) ≤ caps.H := by
      refine ⟨h.phase, by rw [hu]; exact (ENat.natCast_lt_natCast.mpr hnQ).trans_le (hq i),?_⟩
      have HB := trunc_budget_local I Q i R caps st.calls (n+1) hN hH
      apply le_trans _ HB
      norm_cast
      change st.calls + ys.length + 1 ≤ _
      omega
    rw [if_pos he,tapePrefix_succ,reviewedState_push]
    change readOne i u ((ω i).2 u.reviews) = readOne i u ((ω i).2 n)
    rw [hu]

end TruncatedControllerPK
end CausalFailureRank
end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace TruncatedControllerPK
variable {N q : ℕ}

theorem sprt_unstopped_at_prefix (I : Instance N q) (i : Fin N) (p : ℝ)
    (t : ℕ → I.α i) (n : ℕ)
    (h : (n : ℕ∞) < stopTime (sprtRule I i p) t) :
    p < min (posterior I i (tapePrefix t n)) (1 - posterior I i (tapePrefix t n)) := by
  by_contra hn
  have E : (sprtRule I i p (tapePrefix t n)).isSome = true := by
    simp [sprtRule,le_of_not_gt hn]
  have e := (show ∃ k, (sprtRule I i p (tapePrefix t k)).isSome from ⟨n,E⟩)
  unfold stopTime at h
  rw [dif_pos e] at h
  have hN := Nat.find_min' e E
  exact (not_lt_of_ge (by exact_mod_cast hN)) h

noncomputable def signedReview (I : Instance N q) (i : Fin N) (x : Bool) (y : I.α i) : ℝ :=
  Real.log ((I.P i x y).toReal / (I.P i (!x) y).toReal)

noncomputable def signedTapeScore (I : Instance N q) (i : Fin N) (x : Bool)
    (t : ℕ → I.α i) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, signedReview I i x (t k)

noncomputable def bitPrior (I : Instance N q) (i : Fin N) (x : Bool) : ℝ :=
  if x then I.prior i else 1 - I.prior i

noncomputable def weightFor (I : Instance N q) (i : Fin N) (x : Bool) (ys : List (I.α i)) : ℝ :=
  bitPrior I i x * (ys.map fun y => (I.P i x y).toReal).prod

theorem bitPrior_pos (I : Instance N q) (i : Fin N) (x : Bool) : 0 < bitPrior I i x := by
  cases x <;> simp [bitPrior,I.prior_pos,I.prior_lt_one,sub_pos]

theorem weightFor_pos (I : Instance N q) (i : Fin N) (x : Bool) (ys : List (I.α i)) :
    0 < weightFor I i x ys := by
  unfold weightFor
  apply mul_pos (bitPrior_pos I i x)
  induction ys with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons,List.prod_cons]
    exact mul_pos (ENNReal.toReal_pos (I.P_support i x y) ((I.P i x).apply_ne_top y)) ih

theorem posterior_wrong_is_weight (I : Instance N q) (i : Fin N) (x : Bool) (ys : List (I.α i)) :
    (if x then 1 - posterior I i ys else posterior I i ys) =
      weightFor I i (!x) ys / (weightFor I i x ys + weightFor I i (!x) ys) := by
  have h₀ := weightFor_pos I i false ys
  have h₁ := weightFor_pos I i true ys
  cases x with
  | false =>
    simp only [Bool.false_eq_true, if_false, Bool.not_false]
    rw [add_comm]
    rfl
  | true =>
    simp only [if_true,Bool.not_true]
    change 1 - weightFor I i true ys / (weightFor I i true ys + weightFor I i false ys) = _
    field_simp [show weightFor I i true ys + weightFor I i false ys ≠ 0 from (add_pos h₁ h₀).ne']
    <;> ring

theorem log_weight_ratio (I : Instance N q) (i : Fin N) (x : Bool) (ys : List (I.α i)) :
    Real.log (weightFor I i x ys / weightFor I i (!x) ys) =
      Real.log (bitPrior I i x / bitPrior I i (!x)) +
      (ys.map (signedReview I i x)).sum := by
  induction ys with
  | nil => simp [weightFor]
  | cons y ys ih =>
    have H (b : Bool) : weightFor I i b (y::ys) =
        (I.P i b y).toReal * weightFor I i b ys := by
      simp only [weightFor,List.map_cons,List.prod_cons]
      ring
    have hh (b : Bool) : 0 < (I.P i b y).toReal :=
      ENNReal.toReal_pos (I.P_support i b y) ((I.P i b).apply_ne_top y)
    rw [H x,H (!x),mul_div_mul_comm,
      Real.log_mul (div_pos (hh x) (hh (!x))).ne'
        (div_pos (weightFor_pos I i x ys) (weightFor_pos I i (!x) ys)).ne',
      ih,List.map_cons,List.sum_cons]
    unfold signedReview
    ring

theorem signedTapeScore_prefix (I : Instance N q) (i : Fin N) (x : Bool)
    (t : ℕ → I.α i) (n : ℕ) :
    ((tapePrefix t n).map (signedReview I i x)).sum = signedTapeScore I i x t n := by
  induction n with
  | zero => simp [tapePrefix,signedTapeScore]
  | succ n ih =>
    have E : tapePrefix t (n+1) = tapePrefix t n ++ [t n] := by simp [tapePrefix,List.range_succ,List.map_append]
    rw [E,List.map_append,List.sum_append,ih,signedTapeScore,signedTapeScore,Finset.sum_range_succ]
    simp

theorem prior_log_ratio_lower (I : Instance N q) (i : Fin N) (x : Bool) :
    -(Lbound I i) ≤ Real.log (bitPrior I i x / bitPrior I i (!x)) := by
  cases x
  · have h₀ := (sub_pos.mpr (I.prior_lt_one i)).ne'
    have h₁ := (I.prior_pos i).ne'
    simp only [Lbound,bitPrior,Bool.not_false,Bool.false_eq_true,if_false,if_true]
    rw [Real.log_div h₀ h₁,Real.log_div h₁ h₀]
    linarith [le_abs_self (Real.log (I.prior i) - Real.log (1-I.prior i))]
  · have h := neg_abs_le (Real.log (I.prior i / (1-I.prior i)))
    simpa [Lbound,bitPrior] using h

theorem sprt_overflow_score_bound (I : Instance N q) (i : Fin N) (x : Bool)
    (δ : ℝ) (hδ : 0 < δ) (p : ℝ) (hp : δ / CN N ≤ p) (t : ℕ → I.α i) (n : ℕ)
    (h : (n : ℕ∞) < stopTime (sprtRule I i p) t) :
    signedTapeScore I i x t n < bmax N δ + Lbound I i := by
  let ys := tapePrefix t n
  let A := weightFor I i x ys
  let B := weightFor I i (!x) ys
  have ha : 0 < A := weightFor_pos I i x ys
  have hb : 0 < B := weightFor_pos I i (!x) ys
  have hc : 0 < CN N := by unfold CN; positivity
  have H := sprt_unstopped_at_prefix I i p t n h
  have H' : p < B/(A+B) := by
    change p < weightFor I i (!x) ys / (weightFor I i x ys + weightFor I i (!x) ys)
    rw [← posterior_wrong_is_weight]
    cases x
    · exact H.trans_le (min_le_left _ _)
    · exact H.trans_le (min_le_right _ _)
  by_contra hn
  have l := le_of_not_gt hn
  have E : Real.log (A/B) =
    Real.log (bitPrior I i x / bitPrior I i (!x)) + signedTapeScore I i x t n := by
    rw [← signedTapeScore_prefix]
    exact log_weight_ratio I i x ys
  have F : Real.log (CN N / δ) ≤ Real.log (A/B) := by
    rw [E]
    linarith [prior_log_ratio_lower I i x, show bmax N δ = Real.log (CN N / δ) from rfl]
  have hlarge := (Real.log_le_log_iff (div_pos hc hδ) (div_pos ha hb)).mp F
  have hcross := (div_le_div_iff₀ hδ hb).mp hlarge
  have hsmall : B/(A+B) ≤ δ / CN N := by
    apply (div_le_div_iff₀ (add_pos ha hb) hc).mpr
    nlinarith
  exact (not_lt_of_ge (hsmall.trans hp)) H'

end TruncatedControllerPK
end CausalFailureRank

end

section

open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace TruncatedControllerPK
variable {N q : ℕ}

theorem certificate_log_bounds (i : Fin N) {δ : ℝ} (hδ : 0 < δ) :
    bmax N δ ≤ (Edelta N δ : ℝ) ∧ Real.log (2 * N / δ) ≤ (Edelta N δ : ℝ) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt))
  have hc : (1 : ℝ) ≤ CN N := by
    unfold CN
    have H : (1 : ℝ) ≤ 2 ^ (N+1) := one_le_pow₀ (by norm_num)
    linarith
  have hcp : 0 < CN N := zero_lt_one.trans_le hc
  have hp : (0 : ℝ) < 2 * N * CN N / δ := by positivity
  have he : 2 * N * CN N / δ ≤ (2 : ℝ) ^ Edelta N δ :=
    (Nat.find_spec (exists_two_pow (2 * N * CN N / δ))).2
  have hlog2 : Real.log 2 ≤ 1 := by
    have H := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at H
    exact H
  have hb : Real.log (2 * N * CN N / δ) ≤ (Edelta N δ : ℝ) := by
    calc
      _ ≤ Real.log ((2 : ℝ)^Edelta N δ) := Real.log_le_log hp he
      _ = (Edelta N δ : ℝ) * Real.log 2 := Real.log_pow _ _
      _ ≤ (Edelta N δ : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2 (by positivity)
      _ = _ := mul_one _
  constructor
  · apply (Real.log_le_log (div_pos (lt_of_lt_of_le zero_lt_one hc) hδ) ?_).trans hb
    apply div_le_div_of_nonneg_right _ hδ.le
    nlinarith
  · apply (Real.log_le_log (by positivity) ?_).trans hb
    apply div_le_div_of_nonneg_right _ hδ.le
    nlinarith

theorem Mbound_nonneg (I : Instance N q) (i : Fin N) : 0 ≤ Mbound I i := by
  obtain ⟨y,hy⟩ := (I.P i false).support_nonempty
  let f (z : I.α i) := |Real.log ((I.P i true z).toReal / (I.P i false z).toReal)|
  change 0 ≤ iSup f
  exact (abs_nonneg _).trans (le_ciSup (Set.finite_range f).bddAbove y)

theorem certificate_quota_from_divergence (I : Instance N q) (δ : ℝ) (hδ : 0 < δ)
    (Mbar Lbar : Fin N → ℕ) (hM : ∀ i, Mbound I i ≤ Mbar i)
    (hL : ∀ i, Lbound I i ≤ Lbar i) (i : Fin N)
    (hlo : 0 < dLow I i) (hdiv : dLow I i ≤ dmin I i) :
    Qanalytic I δ i ≤ Qhat I δ Mbar Lbar i := by
  obtain ⟨ha,hb⟩ := certificate_log_bounds i hδ
  have hd : 0 < dmin I i := hlo.trans_le hdiv
  have hi : 0 ≤ Mbound I i := Mbound_nonneg I i
  have e : (0 : ℝ) ≤ Edelta N δ := by positivity
  unfold Qanalytic Qhat
  apply Nat.ceil_mono
  apply max_le_max
  · calc
      _ ≤ 2 * ((Edelta N δ : ℝ) + Lbar i) / dmin I i := by
        exact div_le_div_of_nonneg_right (by gcongr; exact hL i) hd.le
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hlo hdiv
  · calc
      _ ≤ (8 * Mbound I i ^ 2 / dmin I i ^ 2) * (Edelta N δ : ℝ) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (8 * Mbound I i ^ 2 * Edelta N δ) / dmin I i ^ 2 := by ring
      _ ≤ (8 * (Mbar i : ℝ) ^ 2 * Edelta N δ) / dmin I i ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        have H : Mbound I i ^ 2 ≤ (Mbar i : ℝ)^2 := pow_le_pow_left₀ hi (hM i) 2
        gcongr
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hlo)
        (pow_le_pow_left₀ hlo.le hdiv 2)

end TruncatedControllerPK
end CausalFailureRank

end

section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace TruncatedControllerPK
variable {N q : ℕ}

theorem signedReview_bound (I : Instance N q) (i : Fin N) (x : Bool) (y : I.α i) :
    |signedReview I i x y| ≤ Mbound I i := by
  let f (z : I.α i) := |Real.log ((I.P i true z).toReal / ((I.P i false z).toReal))|
  have H : f y ≤ Mbound I i := le_ciSup (Set.finite_range f).bddAbove y
  cases x
  · have h₀ := (ENNReal.toReal_pos (I.P_support i false y) ((I.P i false).apply_ne_top y)).ne'
    have h₁ := (ENNReal.toReal_pos (I.P_support i true y) ((I.P i true).apply_ne_top y)).ne'
    have E : |signedReview I i false y| = f y := by
      unfold signedReview f
      simp only [Bool.not_false]
      rw [Real.log_div h₀ h₁, Real.log_div h₁ h₀, abs_sub_comm]
    exact E.le.trans H
  · exact H

theorem D_le_reviewBound (I : Instance N q) (i : Fin N) (x : Bool) :
    D I i x ≤ Mbound I i := by
  unfold D
  calc
    _ ≤ ∑ y, ((I.P i x) y).toReal * Mbound I i := by
      apply Finset.sum_le_sum
      intro y hy
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (signedReview_bound I i x y))
        ENNReal.toReal_nonneg
    _ = _ := by
      rw [← Finset.sum_mul,← ENNReal.toReal_sum (fun y _ => (I.P i x).apply_ne_top y)]
      have E : (∑ y, I.P i x y) = 1 :=
        (tsum_fintype (f := fun y : I.α i => I.P i x y)).symm.trans (I.P i x).tsum_coe
      rw [E,ENNReal.toReal_one,one_mul]

theorem signedReview_negative_mean (I : Instance N q) (i : Fin N) (x : Bool) (k : ℕ) :
    (∫ t, -signedReview I i x (t k) ∂(iidLaw I i x)) = - D I i x := by
  let f := signedReview I i x
  have P := measurePreserving_eval_infinitePi (fun _ : ℕ => (I.P i x).toMeasure) k
  rw [integral_neg]
  congr 1
  unfold iidLaw
  change (∫ t : ℕ → I.α i, f (Function.eval k t) ∂_) = _
  rw [← integral_map P.measurable.aemeasurable (measurable_of_countable f).aestronglyMeasurable,
    P.map_eq,PMF.integral_eq_sum]
  rfl

theorem iid_score_lower_tail (I : Instance N q) (i : Fin N) (x : Bool) (n : ℕ)
    (ε : ℝ) (hε : 0 ≤ ε) :
    (iidLaw I i x) {t | ε ≤ (n : ℝ)*D I i x - signedTapeScore I i x t n} ≤
      ENNReal.ofReal (Real.exp (-ε^2/(2*(n : ℝ)*(Mbound I i)^2))) := by
  let μ := iidLaw I i x
  let f (t : I.α i) := - signedReview I i x t
  let X (k : ℕ) (t : ℕ → I.α i) := D I i x + f (t k)
  let c : ℝ≥0 := (‖Mbound I i - (-Mbound I i)‖₊ / 2)^2
  have hM : 0 ≤ Mbound I i := Mbound_nonneg I i
  have hc : (c : ℝ) = (Mbound I i)^2 := by
    change ((‖Mbound I i - (-Mbound I i)‖ / 2)^2 : ℝ) = _
    rw [Real.norm_eq_abs,abs_of_nonneg (by linarith)]
    ring
  have hMeas : Measurable f := measurable_of_countable f
  have hInd : iIndepFun X μ := by
    unfold X μ iidLaw
    exact iIndepFun_infinitePi (X := fun _ y => D I i x + f y)
      (fun _ => measurable_const.add hMeas)
  have hsub (k : ℕ) : HasSubgaussianMGF (X k) c μ := by
    let u : (ℕ → I.α i) → ℝ := fun t => f (t k)
    have hm : Measurable u := hMeas.comp (measurable_pi_apply k)
    have hb : ∀ᵐ t ∂μ, u t ∈ Icc (-Mbound I i) (Mbound I i) := by
      apply ae_of_all
      intro t
      have hb := abs_le.mp (signedReview_bound I i x (t k))
      exact ⟨neg_le_neg hb.2,by dsimp [u,f]; linarith [hb.1]⟩
    have H := hasSubgaussianMGF_of_mem_Icc hm.aemeasurable hb
    have hm' : (∫ t, u t ∂μ) = - D I i x := signedReview_negative_mean I i x k
    rw [hm'] at H
    exact H.congr (ae_of_all _ (fun t => by dsimp [X,u] <;> ring))
  have H := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hInd
    (c := c) (n := n) (fun k _ => hsub k) hε
  rw [hc] at H
  have E : {t | ε ≤ ∑ k ∈ Finset.range n, X k t} =
      {t | ε ≤ (n : ℝ)*D I i x - signedTapeScore I i x t n} := by
    ext t
    simp [X,f,signedTapeScore,Finset.sum_add_distrib,Finset.sum_neg_distrib,sub_eq_add_neg]
  rw [E] at H
  change μ.real _ ≤ _ at H
  have H' := ENNReal.ofReal_le_ofReal H
  rwa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top μ _)] at H'

end TruncatedControllerPK
end CausalFailureRank

end

section

open scoped BigOperators
open Set
set_option autoImplicit false

namespace CausalFailureRank
namespace TruncatedControllerPK

theorem finite_log_sum_lower {α : Type*} (S : Finset α) (a b : α → ℝ)
    (hS : S.Nonempty) (ha : ∀ i ∈ S, 0 < a i) (hb : ∀ i ∈ S, 0 < b i) :
    (∑ i ∈ S,a i) * Real.log ((∑ i ∈ S,a i) / (∑ i ∈ S,b i)) ≤
      ∑ i ∈ S, a i * Real.log (a i / b i) := by
  let A := ∑ i ∈ S,a i
  let B := ∑ i ∈ S,b i
  have hA : 0 < A := Finset.sum_pos ha hS
  have hB : 0 < B := Finset.sum_pos hb hS
  have one (i) (hi : i ∈ S) :
      a i * Real.log (A/B) + (a i - (A/B) * b i) ≤ a i * Real.log (a i / b i) := by
    have H := Real.log_le_sub_one_of_pos
      (div_pos (div_pos hA hB) (div_pos (ha i hi) (hb i hi)))
    rw [Real.log_div (div_ne_zero hA.ne' hB.ne') (div_ne_zero (ha i hi).ne' (hb i hi).ne')] at H
    have E : a i * ((A/B)/(a i/b i) - 1) = (A/B) * b i - a i := by
      field_simp [(ha i hi).ne',(hb i hi).ne',hB.ne']
      <;> ring
    have L := mul_le_mul_of_nonneg_left H (ha i hi).le
    rw [E,mul_sub] at L
    linarith
  have H := Finset.sum_le_sum one
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum] at H
  change A * Real.log (A/B) + (A - A/B * B) ≤ _ at H
  rw [div_mul_cancel₀ _ hB.ne',sub_self,add_zero] at H
  exact H

theorem bernoulli_pinsker (a b : ℝ) (ha : 0 < a) (ha' : a < 1)
    (hb : 0 < b) (hb' : b < 1) :
    2 * (a-b)^2 ≤ a * Real.log (a/b) + (1-a) * Real.log ((1-a)/(1-b)) := by
  let f (x : ℝ) := a * (Real.log a - Real.log x) +
    (1-a) * (Real.log (1-a) - Real.log (1-x)) - 2*(a-x)^2
  have H (x : ℝ) (hx : 0 < x) (hx' : x < 1) :
      HasDerivAt f ((x-a) * ((x*(1-x))⁻¹ - 4)) x := by
    have h₁ := (hasDerivAt_id x).log hx.ne'
    have h₂ := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).log
      (sub_ne_zero.mpr hx'.ne')
    have h₃ := (((hasDerivAt_const x a).sub (hasDerivAt_id x)).pow 2).const_mul 2
    have L := ((hasDerivAt_const x (Real.log a)).sub h₁).const_mul a
    have R := ((hasDerivAt_const x (Real.log (1-a))).sub h₂).const_mul (1-a)
    convert ((L.add R).sub h₃) using 1
    all_goals first | rfl | (dsimp; field_simp [hx.ne',sub_ne_zero.mpr hx'.ne'] <;> ring)
  have coef_nonneg (x : ℝ) (hx : 0 < x) (hx' : x < 1) :
      0 ≤ (x*(1-x))⁻¹ - 4 := by
    have hp : 0 < x*(1-x) := mul_pos hx (sub_pos.mpr hx')
    rw [sub_nonneg,← one_div,le_div_iff₀ hp]
    nlinarith [sq_nonneg (x - 1/2)]
  have C : f a = 0 := by simp [f]
  have F : 0 ≤ f b := by
    by_cases hab : a ≤ b
    · have hcont : ContinuousOn f (Icc a b) := fun x hx =>
        (H x (ha.trans_le hx.1) (hx.2.trans_lt hb')).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ f (interior (Icc a b)) := fun x hx =>
        let h := interior_subset hx
        (H x (ha.trans_le h.1) (h.2.trans_lt hb')).differentiableAt.differentiableWithinAt
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont hdiff (by
        intro x hx
        have h : x ∈ Icc a b := interior_subset hx
        have hp := ha.trans_le h.1
        have hp' := h.2.trans_lt hb'
        rw [(H x hp hp').deriv]
        exact mul_nonneg (sub_nonneg.mpr h.1) (coef_nonneg x hp hp'))
      exact C ▸ hmono ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab
    · have hba := le_of_lt (lt_of_not_ge hab)
      have hcont : ContinuousOn f (Icc b a) := fun x hx =>
        (H x (hb.trans_le hx.1) (hx.2.trans_lt ha')).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ f (interior (Icc b a)) := fun x hx =>
        let h := interior_subset hx
        (H x (hb.trans_le h.1) (h.2.trans_lt ha')).differentiableAt.differentiableWithinAt
      have hanti := antitoneOn_of_deriv_nonpos (convex_Icc b a) hcont hdiff (by
        intro x hx
        have h : x ∈ Icc b a := interior_subset hx
        have hp := hb.trans_le h.1
        have hp' := h.2.trans_lt ha'
        rw [(H x hp hp').deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.2) (coef_nonneg x hp hp'))
      exact C ▸ hanti ⟨le_rfl,hba⟩ ⟨hba,le_rfl⟩ hba
  unfold f at F
  rw [Real.log_div ha.ne' hb.ne', Real.log_div (sub_ne_zero.mpr ha'.ne') (sub_ne_zero.mpr hb'.ne')]
  linarith

end TruncatedControllerPK
end CausalFailureRank

end

section

open scoped ENNReal Classical BigOperators
set_option autoImplicit false

namespace CausalFailureRank
namespace TruncatedControllerPK

theorem finite_pinsker_positive {α : Type*} [Fintype α] (a b : α → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (ha1 : ∑ i, a i = 1) (hb1 : ∑ i, b i = 1) (hne : a ≠ b) :
    0 < (1/2) * ∑ i, |a i - b i| ∧
    2 * ((1/2) * ∑ i, |a i - b i|)^2 ≤ ∑ i, a i * Real.log (a i / b i) := by
  let S := Finset.univ.filter fun i => b i < a i
  let T := Finset.univ.filter fun i => ¬ b i < a i
  let A := ∑ i ∈ S, a i
  let B := ∑ i ∈ S, b i
  have E (f : α → ℝ) : (∑ i ∈ S, f i) + (∑ i ∈ T, f i) = ∑ i, f i := by
    exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : α => b i < a i) f
  have P (i) : i ∈ S ↔ b i < a i := by simp [S]
  have Q (i) : i ∈ T ↔ a i ≤ b i := by simp [T,not_lt]
  have hS : S.Nonempty := by
    by_contra hn
    have H (i) : a i ≤ b i := le_of_not_gt (fun hi => hn ⟨i,(P i).mpr hi⟩)
    have hstrict : ∃ i, a i < b i := by
      by_contra h'
      exact hne (funext fun i => (H i).antisymm (le_of_not_gt fun h => h' ⟨i,h⟩))
    obtain ⟨i,hi⟩ := hstrict
    have hh := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => H j) ⟨i,Finset.mem_univ _,hi⟩
    rw [ha1,hb1] at hh
    exact (lt_irrefl _ hh)
  have hT : T.Nonempty := by
    by_contra hn
    have H (i) : b i < a i := lt_of_not_ge (fun hi => hn ⟨i,(Q i).mpr hi⟩)
    obtain ⟨i,hi⟩ := hS
    have hh := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => (H j).le) ⟨i,Finset.mem_univ _,H i⟩
    rw [ha1,hb1] at hh
    exact (lt_irrefl _ hh)
  have hA : 0 < A := Finset.sum_pos (fun i _ => ha i) hS
  have hB : 0 < B := Finset.sum_pos (fun i _ => hb i) hS
  have Ea : (∑ i ∈ T, a i) = 1 - A := by have H := E a; rw [ha1] at H; simpa [A] using eq_sub_of_add_eq' H
  have Eb : (∑ i ∈ T, b i) = 1 - B := by have H := E b; rw [hb1] at H; simpa [B] using eq_sub_of_add_eq' H
  have hA' : A < 1 := by
    have H := Finset.sum_pos (fun i (_ : i ∈ T) => ha i) hT
    linarith
  have hB' : B < 1 := by
    have H := Finset.sum_pos (fun i (_ : i ∈ T) => hb i) hT
    linarith
  have Habs : (1/2) * ∑ i, |a i - b i| = A - B := by
    rw [← E (fun i => |a i - b i|)]
    have HS : (∑ i ∈ S, |a i-b i|) = A-B := by
      change _ = (∑ i ∈ S, a i)-(∑ i ∈ S, b i)
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i hi => abs_of_nonneg (sub_nonneg.mpr (P i |>.mp hi).le)
    have HT : (∑ i ∈ T, |a i-b i|) = A-B := by
      calc
        _ = ∑ i ∈ T, (b i - a i) := Finset.sum_congr rfl fun i hi => by
          rw [abs_of_nonpos (sub_nonpos.mpr ((Q i).mp hi)),neg_sub]
        _ = A-B := by rw [Finset.sum_sub_distrib,Ea,Eb]; ring
    rw [HS,HT]
    ring
  rw [Habs]
  constructor
  · have H := Finset.sum_pos (fun i (hi : i ∈ S) => sub_pos.mpr ((P i).mp hi)) hS
    rwa [Finset.sum_sub_distrib] at H
  · have h₁ := finite_log_sum_lower S a b hS (fun i _ => ha i) (fun i _ => hb i)
    have h₂ := finite_log_sum_lower T a b hT (fun i _ => ha i) (fun i _ => hb i)
    rw [Ea,Eb] at h₂
    change A * Real.log (A/B) ≤ _ at h₁
    exact (bernoulli_pinsker A B hA hA' hB hB').trans
      ((add_le_add h₁ h₂).trans_eq (E (fun i => a i * Real.log (a i/b i))))

theorem pmf_toReal_sum {α : Type*} [Fintype α] (p : PMF α) :
    (∑ i, (p i).toReal) = 1 := by
  rw [← ENNReal.toReal_sum (fun i _ => p.apply_ne_top i)]
  have E : (∑ i, p i) = 1 := (tsum_fintype (f := fun i : α => p i)).symm.trans p.tsum_coe
  rw [E,ENNReal.toReal_one]

theorem dLow_pos_le_dmin {N q : ℕ} (I : Instance N q) (i : Fin N) :
    0 < dLow I i ∧ dLow I i ≤ dmin I i := by
  let a (y : I.α i) := (I.P i false y).toReal
  let b (y : I.α i) := (I.P i true y).toReal
  have ha (j) : 0 < a j := ENNReal.toReal_pos (I.P_support i false j) ((I.P i false).apply_ne_top j)
  have hb (j) : 0 < b j := ENNReal.toReal_pos (I.P_support i true j) ((I.P i true).apply_ne_top j)
  have ha' : ∑ j, a j = 1 := pmf_toReal_sum (I.P i false)
  have hb' : ∑ j, b j = 1 := pmf_toReal_sum (I.P i true)
  have e : a ≠ b := by
    intro he
    apply I.P_ne i
    ext j
    have H := congrFun he j
    change (I.P i false j).toReal = (I.P i true j).toReal at H
    rw [← ENNReal.ofReal_toReal ((I.P i false).apply_ne_top j),
      ← ENNReal.ofReal_toReal ((I.P i true).apply_ne_top j),H]
  obtain ⟨hp,hf⟩ := finite_pinsker_positive a b ha hb ha' hb' e
  have ht := (finite_pinsker_positive b a hb ha hb' ha' e.symm).2
  simp_rw [abs_sub_comm (b _) (a _)] at ht
  change 0 < 2 * ((1/2) * ∑ j, |a j - b j|)^2 ∧
    2 * ((1/2) * ∑ j, |a j - b j|)^2 ≤ min _ _
  exact ⟨mul_pos (by norm_num) (sq_pos_of_pos hp),le_min hf ht⟩

end TruncatedControllerPK
end CausalFailureRank

end

section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace TruncatedControllerPK
variable {N q : ℕ}

theorem exact_eq23 (I : Instance N q) (i : Fin N) (x : Bool) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (p : ℝ) (hp : δ / CN N ≤ p) :
    iidLaw I i x {tape | ((Qanalytic I δ i : ℕ) : ℕ∞) < stopTime (sprtRule I i p) tape} ≤
      ENNReal.ofReal (δ / (2 * N)) := by
  let d := dmin I i
  let m := Mbound I i
  let n := Qanalytic I δ i
  let b := bmax N δ + Lbound I i
  let L := Real.log (2 * N / δ)
  obtain ⟨hl,hdmin⟩ := dLow_pos_le_dmin I i
  have hd : 0 < d := hl.trans_le hdmin
  have hdD : d ≤ D I i x := by cases x; exact min_le_left _ _; exact min_le_right _ _
  have hm : 0 < m := (hd.trans_le hdD).trans_le (D_le_reviewBound I i x)
  have hnN : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt))
  have hN : (0 : ℝ) < N := zero_lt_one.trans_le hnN
  have hposL : 0 < L := Real.log_pos ((lt_div_iff₀ hδ).mpr (by nlinarith))
  have H : max (2*b/d) (8*m^2 / d^2 * L) ≤ (n : ℝ) := Nat.le_ceil _
  have H₁ : b ≤ (n : ℝ)*d/2 := by
    have H := (div_le_iff₀ hd).mp ((le_max_left _ _).trans H)
    linarith
  have H₂ : L ≤ (n : ℝ)*d^2/(8*m^2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have H := (le_max_right _ _).trans H
    rw [div_mul_eq_mul_div] at H
    have H := (div_le_iff₀ (sq_pos_of_pos hd)).mp H
    nlinarith
  have hn : (0 : ℝ) < n := (mul_pos (div_pos (by positivity) (sq_pos_of_pos hd)) hposL).trans_le
    ((le_max_right _ _).trans H)
  let ε := (n : ℝ)*d/2
  have hε : 0 ≤ ε := div_nonneg (mul_nonneg hn.le hd.le) (by norm_num)
  calc
    _ ≤ iidLaw I i x {t | ε ≤ (n : ℝ)*D I i x - signedTapeScore I i x t n} := by
      apply measure_mono
      intro t ht
      have hb := sprt_overflow_score_bound I i x δ hδ p hp t n ht
      have H := mul_le_mul_of_nonneg_left hdD hn.le
      change ε ≤ (n : ℝ)*D I i x - signedTapeScore I i x t n
      change _ < b at hb
      dsimp only [ε]
      linarith
    _ ≤ ENNReal.ofReal (Real.exp (-ε^2/(2*(n : ℝ)*m^2))) :=
      iid_score_lower_tail I i x n ε hε
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have E : -ε^2/(2*(n : ℝ)*m^2) = -((n : ℝ)*d^2/(8*m^2)) := by
        dsimp only [ε]
        field_simp [hn.ne',hm.ne']
        <;> ring
      rw [E]
      refine (Real.exp_le_exp.mpr (neg_le_neg H₂)).trans_eq ?_
      dsimp only [L]
      rw [Real.exp_neg,Real.exp_log (by positivity)]
      exact inv_div _ _

end TruncatedControllerPK
end CausalFailureRank

end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace TruncatedControllerPK
variable {N q : ℕ}

theorem exact_eq24 (I : Instance N q) (δ : ℝ) (hδ : 0 < δ) (Mbar Lbar : Fin N → ℕ)
    (hM : ∀ i, Mbound I i ≤ Mbar i) (hL : ∀ i, Lbound I i ≤ Lbar i) (i : Fin N) :
    Qanalytic I δ i ≤ Qhat I δ Mbar Lbar i := by
  obtain ⟨hl,hd⟩ := dLow_pos_le_dmin I i
  exact certificate_quota_from_divergence I δ hδ Mbar Lbar hM hL i hl hd

end TruncatedControllerPK
end CausalFailureRank

end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace TruncatedControllerPK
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

end TruncatedControllerPK
end CausalFailureRank

end

section
open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false
namespace CausalFailureRank
namespace TruncatedControllerPK
variable {N q : ℕ}

def actionCode : Action N q → ℕ × ℕ
  | .review => (0,0)
  | .write b => (if b then 2 else 1,0)
  | .commit r => (3,r.val)
  | .decline => (4,0)
  | .execute j => (5,j.val)
  | .stop => (6,0)

instance actionCountable : Countable (Action N q) := by
  apply Function.Injective.countable (f := actionCode)
  intro a b h
  cases a <;> cases b <;> simp_all [actionCode,Fin.ext_iff] <;> (try split at h) <;> (try split at h) <;> simp_all <;> omega

def eventCode (I : Instance N q) :
    Event I → (Sigma I.α) ⊕ (ℕ × Fin N × (Bool ⊕ Fin q))
  | .obs i a => .inl ⟨i,a⟩
  | .wrote i b => .inr (0,i,.inl b)
  | .report i b => .inr (1,i,.inl b)
  | .committed i r => .inr (2,i,.inr r)
  | .declined i => .inr (3,i,.inl false)
  | .executed i r => .inr (4,i,.inr r)

instance eventCountable (I : Instance N q) : Countable (Event I) := by
  apply Function.Injective.countable (f := eventCode I)
  intro a b h
  cases a <;> cases b <;> simp_all [eventCode]

instance phaseCountable : Countable Phase := by
  let code : Phase → Bool := fun p => match p with
    | .reviewing => false
    | .allocating => true
  apply Function.Injective.countable (f := code)
  intro p q h
  cases p <;> cases q <;> simp_all [code]

def stateCode (I : Instance N q) (st : State I) :=
  (st.stage,st.phase,st.reviews,st.unused,st.pending,st.wrong,st.calls,st.halted,st.history)

instance stateCountable (I : Instance N q) : Countable (State I) := by
  apply Function.Injective.countable (f := stateCode I)
  intro x y h
  cases x
  cases y
  simp_all [stateCode]

end TruncatedControllerPK
end CausalFailureRank
end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace TruncatedControllerPK
variable {N q : ℕ}

instance stateMeas {I : Instance N q} : MeasurableSpace (State I) := ⊤
instance stateDiscrete {I : Instance N q} : DiscreteMeasurableSpace (State I) := ⟨fun _ => trivial⟩
instance actionMeas : MeasurableSpace (Action N q) := ⊤
instance actionDiscrete : DiscreteMeasurableSpace (Action N q) := ⟨fun _ => trivial⟩

theorem measurable_select_countable {Ω A B : Type*} [MeasurableSpace Ω]
    [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A] [MeasurableSpace B]
    {s : Ω → A} (hs : Measurable s) (f : A → Ω → B)
    (hf : ∀ a, Measurable (f a)) : Measurable (fun x => f (s x) x) := by
  intro u hu
  have E : (fun x => f (s x) x) ⁻¹' u =
      ⋃ a, s ⁻¹' {a} ∩ f a ⁻¹' u := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun h => ⟨s x,rfl,h⟩, fun ⟨_,e,h⟩ => e.symm ▸ h⟩
  rw [E]
  exact MeasurableSet.iUnion fun a => (hs (measurableSet_singleton a)).inter (hf a hu)

theorem measurable_native_step_fixed (I : Instance N q) (κ : Contract) (caps : Caps N)
    (st : State I) (a : Action N q) :
    Measurable (fun ω : Sample I => step I κ caps ω st a) := by
  unfold step
  split
  · exact measurable_const
  · cases a <;> simp only [State.atStage] <;> (repeat' first | split | exact measurable_const)
    · rename_i hhalts hi hlegal
      let i : Fin N := ⟨st.stage,hi⟩
      let f (y : I.α i) : State I := {
        st with
        reviews := st.reviews + 1
        calls := st.calls + 1
        history := st.history ++ [.obs i y] }
      exact (measurable_of_countable f).comp
        ((measurable_pi_apply st.reviews).comp (measurable_snd.comp (measurable_pi_apply i)))
    · rename_i hhalts b hi hlegal
      let i : Fin N := ⟨st.stage,hi⟩
      let f (x : Bool) : State I :=
        let t : State I :=
          { st with
            calls := st.calls + I.normalCalls i
            history := st.history ++ [Event.wrote i b, Event.report i x] }
        if b = x then t.advance else { t with phase := .allocating, wrong := insert i st.wrong }
      exact (measurable_of_countable f).comp (measurable_fst.comp (show Measurable (fun ω : Sample I => ω i) from measurable_pi_apply i))


theorem measurable_native_run (I : Instance N q) (κ : Contract) (caps : Caps N)
    {Ω : Type*} [MeasurableSpace Ω] (ω : Ω → Sample I) (hω : Measurable ω)
    (π : Ω → History I → Action N q) (hπ : ∀ h, Measurable (fun x => π x h))
    (st : State I) (k : ℕ) :
    Measurable (fun x => runFrom I κ caps (π x) st (ω x) k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    simp only [runFrom]
    refine measurable_select_countable ih (fun t x => step I κ caps (ω x) t (π x t.history)) ?_
    intro t
    refine measurable_select_countable (hπ t.history) (fun a x => step I κ caps (ω x) t a) ?_
    intro a
    exact (measurable_native_step_fixed I κ caps t a).comp hω

theorem measurable_native_obsBill (I : Instance N q) (κ : Contract) (caps : Caps N)
    {Ω : Type*} [MeasurableSpace Ω] (ω : Ω → Sample I) (hω : Measurable ω)
    (π : Ω → History I → Action N q) (hπ : ∀ h, Measurable (fun x => π x h))
    (st : State I) : Measurable (fun x => obsBillFrom I κ caps (π x) st (ω x)) := by
  unfold obsBillFrom
  apply Measurable.iSup
  intro k
  let f (t : State I) := ENNReal.ofReal ((t.history.map Event.obsCharge).sum -
    (st.history.map Event.obsCharge).sum)
  exact (measurable_of_countable f).comp (measurable_native_run I κ caps ω hω π hπ st k)

theorem measurableSet_native_success (I : Instance N q) (κ : Contract) (caps : Caps N)
    {Ω : Type*} [MeasurableSpace Ω] (ω : Ω → Sample I) (hω : Measurable ω)
    (π : Ω → History I → Action N q) (hπ : ∀ h, Measurable (fun x => π x h))
    (st : State I) : MeasurableSet {x | SuccessFrom I κ caps (π x) st (ω x)} := by
  have E : {x | SuccessFrom I κ caps (π x) st (ω x)} =
      ⋃ k, (fun x => runFrom I κ caps (π x) st (ω x) k) ⁻¹' {t | t.stage = N ∧ t.wrong = ∅} := by
    ext x
    simp [SuccessFrom]
  rw [E]
  exact MeasurableSet.iUnion fun k => measurable_native_run I κ caps ω hω π hπ st k (by trivial)

theorem measurable_native_penalty (I : Instance N q) (κ : Contract) (caps : Caps N)
    {Ω : Type*} [MeasurableSpace Ω] (ω : Ω → Sample I) (hω : Measurable ω)
    (π : Ω → History I → Action N q) (hπ : ∀ h, Measurable (fun x => π x h))
    (st : State I) (lam : ℝ) :
    Measurable (fun x => nativePenalty I κ caps (π x) st lam (ω x)) := by
  apply (measurable_native_obsBill I κ caps ω hω π hπ st).add
  apply measurable_const.mul
  exact Measurable.ite (measurableSet_native_success I κ caps ω hω π hπ st)
    measurable_const measurable_const

end TruncatedControllerPK
end CausalFailureRank

end

section

open MeasureTheory Set
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace TruncatedControllerPK
variable {N q : ℕ}

theorem native_obsBill_at_cut_le (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (st : State I) (ω : Sample I) (k : ℕ) :
    obsBillFrom I κ caps π st ω ≤
      ENNReal.ofReal (pastObs (runFrom I κ caps π st ω k) - pastObs st) +
      obsBillFrom I κ caps π (runFrom I κ caps π st ω k) ω := by
  let t := runFrom I κ caps π st ω k
  change (⨆ n, ENNReal.ofReal (pastObs (runFrom I κ caps π st ω n) - pastObs st)) ≤
    ENNReal.ofReal (pastObs t - pastObs st) + obsBillFrom I κ caps π t ω
  apply iSup_le
  intro n
  by_cases hn : k ≤ n
  · have E : n = k + (n-k) := by omega
    rw [E,native_run_add]
    change ENNReal.ofReal (pastObs (runFrom I κ caps π t ω (n-k)) - pastObs st) ≤ _
    have H₁ : 0 ≤ pastObs t - pastObs st := sub_nonneg.mpr (pastObs_le_run I κ caps π st ω k)
    have H₂ : 0 ≤ pastObs (runFrom I κ caps π t ω (n-k)) - pastObs t :=
      sub_nonneg.mpr (pastObs_le_run I κ caps π t ω (n-k))
    have L : ENNReal.ofReal (pastObs (runFrom I κ caps π t ω (n-k)) - pastObs t) ≤
        obsBillFrom I κ caps π t ω :=
      le_iSup (fun k => ENNReal.ofReal (pastObs (runFrom I κ caps π t ω k) - pastObs t)) (n-k)
    rw [show pastObs (runFrom I κ caps π t ω (n-k)) - pastObs st =
        (pastObs t - pastObs st) + (pastObs (runFrom I κ caps π t ω (n-k)) - pastObs t) by ring,
      ENNReal.ofReal_add H₁ H₂]
    exact add_le_add (le_refl _) L
  · have hnk := le_of_lt (lt_of_not_ge hn)
    have H := pastObs_le_run I κ caps π (runFrom I κ caps π st ω n) ω (k-n)
    rw [← native_run_add,Nat.add_sub_of_le hnk] at H
    exact (ENNReal.ofReal_le_ofReal (sub_le_sub_right H _)).trans le_self_add

theorem reviewedState_obsCost {I : Instance N q} (st : State I) (i : Fin N)
    (ys : List (I.α i)) :
    pastObs (reviewedState st i ys) = pastObs st + (ys.length : ℝ) * I.c i := by
  unfold pastObs reviewedState
  simp only [List.map_append,List.sum_append]
  congr 1
  induction ys with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons,List.sum_cons,Event.obsCharge,List.length_cons,Nat.cast_succ]
    rw [ih]
    ring

theorem localChoice_stopTime {α : Type} (rule : List α → Option Bool) (t : ℕ → α) (n : ℕ)
    (b : Bool) (h : localChoice rule t = some (n,b)) : stopTime rule t = n := by
  unfold localChoice at h
  unfold stopTime
  split at h
  next E =>
    rw [dif_pos E]
    cases e : rule (tapePrefix t (Nat.find E)) with
    | none => simp [e] at h
    | some b' =>
      have he : (Nat.find E,b') = (n,b) :=
        Option.some.inj (by simpa only [e,Option.map_some] using h)
      have hh := congrArg Prod.fst he
      change Nat.find E = n at hh
      rw [hh]
  next E => simp at h

noncomputable def refTestBill (I : Instance N q) (i : Fin N) (R : Finset (Fin q)) (r : ℝ)
    (a : Bool × (ℕ → I.α i)) : ℝ≥0∞ :=
    ENNReal.ofReal (I.c i) * (stopTime (controllerTest I i R r) a.2 : ℝ≥0∞)

theorem refTestBill_at_choice (I : Instance N q) (i : Fin N) (R : Finset (Fin q)) (r : ℝ)
    (a : Bool × (ℕ → I.α i)) (n : ℕ) (b : Bool) (h : localChoice (controllerTest I i R r) a.2 = some (n,b))
    (st : State I) :
    refTestBill I i R r a = ENNReal.ofReal (pastObs (reviewedState st i (tapePrefix a.2 n)) - pastObs st) := by
  unfold refTestBill
  rw [localChoice_stopTime _ _ n b h,reviewedState_obsCost,add_sub_cancel_left]
  simp [tapePrefix,ENNReal.ofReal_mul (show 0 ≤ ((n : ℕ) : ℝ) by positivity),mul_comm]

theorem refTestBill_stuck (I : Instance N q) (i : Fin N) (R : Finset (Fin q)) (r : ℝ)
    (a : Bool × (ℕ → I.α i)) (h : localChoice (controllerTest I i R r) a.2 = none) :
    refTestBill I i R r a = ⊤ := by
  have E : ¬∃ n, (controllerTest I i R r (tapePrefix a.2 n)).isSome := by
    rintro ⟨n,hn⟩
    rw [localChoice_none _ _ h n] at hn
    contradiction
  unfold refTestBill stopTime
  rw [dif_neg E,ENat.toENNReal_top,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (I.c_pos i)).ne']

end TruncatedControllerPK
end CausalFailureRank

end

section

open MeasureTheory Set
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace TruncatedControllerPK
variable {N q : ℕ}

noncomputable def refCutObsBill (I : Instance N q)
    (π : History I → Action N q) : RefCut I → Sample I → ℝ≥0∞
  | .good s | .bad _ s => obsBillFrom I .currentPay (noCaps N) π s
  | .stuck | .abort => fun _ => 0

theorem obsBillFrom_stop_eq_zero (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (st : State I) (ω : Sample I)
    (h : π st.history = .stop) :
    obsBillFrom I κ caps π st ω = 0 := by
  have H (n : ℕ) : pastObs (runFrom I κ caps π st ω n) = pastObs st := by
    cases n with
    | zero => rfl
    | succ n =>
      by_cases hh : st.halted = true
      · rw [native_run_halted_absorbs κ caps ω π st _ hh]
      · have E : runFrom I κ caps π st ω 1 = st.halt := by
          simp only [runFrom,h,step,if_neg hh]
        rw [show n+1 = 1+n by omega,native_run_add,E,native_run_halted_absorbs κ caps ω π _ _ rfl]
        rfl
  change (⨆ n, ENNReal.ofReal (pastObs (runFrom I κ caps π st ω n) - pastObs st)) = 0
  simp only [H,sub_self,ENNReal.ofReal_zero,iSup_const]

theorem reference_observation_cut (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q)) (hsel : IsBadChildSelection I sel)
    (i₀ : ℕ) (R₀ : Finset (Fin q)) (r₀ : ℝ)
    (st : State I) (i : Fin N) (R : Finset (Fin q)) (r : ℝ)
    (h : RefGoodEntry st (initMemory i₀ R₀ r₀) i.val R r) (ω : Sample I) :
    let π := refAction I sel none i₀ R₀ r₀
    obsBillFrom I .currentPay (noCaps N) π st ω ≤
      refTestBill I i R r (ω i) + refCutObsBill I π (referenceCut I sel i R r st (ω i)) ω := by
  let π := refAction I sel none i₀ R₀ r₀
  let a := ω i
  cases hchoice : localChoice (controllerTest I i R r) a.2 with
  | none =>
    have H := refTestBill_stuck I i R r a hchoice
    change _ ≤ refTestBill I i R r a + _
    rw [H, top_add]
    exact le_top
  | some nb =>
    obtain ⟨n,b⟩ := nb
    have H := refTestBill_at_choice I i R r a n b hchoice st
    let ys := tapePrefix a.2 n
    let u := reviewedState st i ys
    let x := a.1
    let v := wrongWritten i u b x
    have hcut : referenceCut I sel i R r st a =
        if b = x then .good (writtenReport i u b x).advance
        else if db I i R = 0 then .abort else
          match sel i R with
          | none => .abort
          | some j => .bad j (commitPaid i v j) := by
      unfold referenceCut
      rw [hchoice] <;> rfl
    change _ ≤ refTestBill I i R r a + refCutObsBill I π (referenceCut I sel i R r st a) ω
    rw [H,hcut]
    have K := referenceCut_sound I sel hsel i₀ R₀ r₀ st i R r h ω
    dsimp only at K
    have hc : referenceCut I sel i R r st (ω i) = referenceCut I sel i R r st a := rfl
    rw [hc,hcut] at K
    by_cases hw : b = x
    · simp only [if_pos hw] at K ⊢
      obtain ⟨_,m,hm⟩ := K
      have B := native_obsBill_at_cut_le I .currentPay (noCaps N) π st ω m
      rw [hm] at B
      change _ ≤ ENNReal.ofReal (pastObs u - pastObs st) +
        obsBillFrom I .currentPay (noCaps N) π (writtenReport i u b x).advance ω
      simpa [writtenReport,State.advance,pastObs,List.map_append,List.sum_append,Event.obsCharge] using B
    · simp only [if_neg hw] at K ⊢
      by_cases hd : db I i R = 0
      · rw [if_pos hd]
        obtain ⟨hstep,hprefix⟩ := localChoice_some (controllerTest I i R r) a.2 n b hchoice
        have hN := ref_review_run I sel i₀ R₀ r₀ st i R r h ω n hprefix
        have hW := reviewed_write_step I sel i₀ R₀ r₀ st i R r h ys ω b hstep
        have hx : runFrom I .currentPay (noCaps N) π st ω (n+1) = v := by
          rw [runFrom,hN]
          exact hW.trans (if_neg hw)
        have hA := refAction_on_wrongWritten I sel i₀ R₀ r₀ st i R r h ys b x hw
        rw [if_pos hd] at hA
        have S : obsBillFrom I .currentPay (noCaps N) π v ω = 0 :=
          obsBillFrom_stop_eq_zero I .currentPay (noCaps N) π v ω hA
        have B := native_obsBill_at_cut_le I .currentPay (noCaps N) π st ω (n+1)
        rw [hx,S] at B
        change _ ≤ ENNReal.ofReal (pastObs u - pastObs st) + 0
        simpa [v,wrongWritten,writtenReport,pastObs,List.map_append,List.sum_append,Event.obsCharge] using B
      · obtain ⟨j,hj,_,_⟩ := hsel i R (db_nonzero_has_tool I i R hd)
        simp only [if_neg hd,hj] at K ⊢
        obtain ⟨_,_,_,m,hm⟩ := K
        have B := native_obsBill_at_cut_le I .currentPay (noCaps N) π st ω m
        rw [hm] at B
        change _ ≤ ENNReal.ofReal (pastObs u - pastObs st) +
          obsBillFrom I .currentPay (noCaps N) π (commitPaid i v j) ω
        simpa [v,commitPaid,wrongWritten,writtenReport,State.advance,pastObs,List.map_append,
          List.sum_append,Event.obsCharge] using B

end TruncatedControllerPK
end CausalFailureRank

end

section

open MeasureTheory
open scoped ENNReal
set_option autoImplicit false

namespace CausalFailureRank
namespace TruncatedControllerPK

theorem lintegral_prefix_add_lower
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure ν]
    (total : α × β → ℝ≥0∞) (spent lower : α → ℝ≥0∞)
    (future : α → β → ℝ≥0∞)
    (htotal : Measurable total)
    (hpoint : ∀ a b, spent a + future a b ≤ total (a,b))
    (hlower : ∀ a, lower a ≤ ∫⁻ b, future a b ∂ν) :
    (∫⁻ a, spent a + lower a ∂μ) ≤ ∫⁻ z, total z ∂(μ.prod ν) := by
  rw [lintegral_prod total htotal.aemeasurable]
  apply lintegral_mono
  intro a
  calc
    spent a + lower a ≤ spent a + ∫⁻ b, future a b ∂ν := add_le_add (le_refl _) (hlower a)
    _ = ∫⁻ b, spent a + future a b ∂ν := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ _ := lintegral_mono (hpoint a)

/-- A finite family of independent coordinates can be split at a deterministic cut. -/
theorem lintegral_pi_split
    {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (p : ι → Prop) [DecidablePred p]
    (f : (∀ i, X i) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂(Measure.pi μ)) =
      ∫⁻ u : (∀ i : Subtype p, X i),
        (∫⁻ v : (∀ i : {i // ¬ p i}, X i),
          f ((MeasurableEquiv.piEquivPiSubtypeProd X p).symm (u,v))
          ∂(Measure.pi fun j : {i // ¬ p i} => μ j)) ∂(Measure.pi fun j : Subtype p => μ j) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd X p
  have he := (measurePreserving_piEquivPiSubtypeProd μ p).symm e
  rw [← he.lintegral_comp_emb e.symm.measurableEmbedding f]
  exact lintegral_prod _ (hf.comp e.symm.measurable).aemeasurable

/-- A continuation selected by the current coordinate can be bounded by its unconditional
expectation if the continuation itself never reads that coordinate. The selected state need not
be independent of the current coordinate. -/
theorem lintegral_oneCoordinate_continuation_lower_succ
    {n : ℕ} {X : Fin (n+1) → Type*} [∀ j, MeasurableSpace (X j)]
    (μ : ∀ j, Measure (X j)) [∀ j, IsProbabilityMeasure (μ j)]
    (i : Fin (n+1)) {S : Type*}
    (total : (∀ j, X j) → ℝ≥0∞) (spent lower : X i → ℝ≥0∞)
    (next : X i → S) (cont : S → (∀ j, X j) → ℝ≥0∞)
    (htotal : Measurable total) (hcont : ∀ s, Measurable (cont s))
    (hindep : ∀ s x y, (∀ j, j ≠ i → x j = y j) → cont s x = cont s y)
    (hpoint : ∀ x, spent (x i) + cont (next (x i)) x ≤ total x)
    (hbound : ∀ a, lower a ≤ ∫⁻ x, cont (next a) x ∂(Measure.pi μ)) :
    (∫⁻ a, spent a + lower a ∂(μ i)) ≤ ∫⁻ x, total x ∂(Measure.pi μ) := by
  let e := MeasurableEquiv.piFinSuccAbove X i
  let ν := Measure.pi fun j => μ (i.succAbove j)
  have he := (measurePreserving_piFinSuccAbove μ i).symm e
  have at_i (a : X i) (v : ∀ j, X (i.succAbove j)) : e.symm (a,v) i = a := by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have away (a a' : X i) (v : ∀ j, X (i.succAbove j)) :
      ∀ j, j ≠ i → e.symm (a,v) j = e.symm (a',v) j := by
    refine i.forall_iff_succAbove.2 ⟨fun h => False.elim (h rfl), fun j _ => ?_⟩
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hslice (s : S) (a : X i) :
      (∫⁻ x, cont s x ∂(Measure.pi μ)) = ∫⁻ v, cont s (e.symm (a,v)) ∂ν := by
    rw [← he.lintegral_comp_emb e.symm.measurableEmbedding (cont s)]
    rw [lintegral_prod (fun z => cont s (e.symm z)) ((hcont s).comp e.symm.measurable).aemeasurable]
    calc
      _ = ∫⁻ _ : X i, (∫⁻ v, cont s (e.symm (a,v)) ∂ν) ∂(μ i) := by
        apply lintegral_congr
        intro a'
        apply lintegral_congr
        intro v
        exact hindep s _ _ (away a' a v)
      _ = _ := by simp
  rw [← he.lintegral_comp_emb e.symm.measurableEmbedding total]
  refine lintegral_prefix_add_lower (μ i) ν (fun z => total (e.symm z))
    spent lower (fun a v => cont (next a) (e.symm (a,v)))
    (htotal.comp e.symm.measurable) ?_ ?_
  · intro a v
    simpa only [at_i] using hpoint (e.symm (a,v))
  · intro a
    rw [← hslice (next a) a]
    exact hbound a

theorem lintegral_oneCoordinate_continuation_lower
    {N : ℕ} {X : Fin N → Type*} [∀ j, MeasurableSpace (X j)]
    (μ : ∀ j, Measure (X j)) [∀ j, IsProbabilityMeasure (μ j)]
    (i : Fin N) {S : Type*}
    (total : (∀ j, X j) → ℝ≥0∞) (spent lower : X i → ℝ≥0∞)
    (next : X i → S) (cont : S → (∀ j, X j) → ℝ≥0∞)
    (htotal : Measurable total) (hcont : ∀ s, Measurable (cont s))
    (hindep : ∀ s x y, (∀ j, j ≠ i → x j = y j) → cont s x = cont s y)
    (hpoint : ∀ x, spent (x i) + cont (next (x i)) x ≤ total x)
    (hbound : ∀ a, lower a ≤ ∫⁻ x, cont (next a) x ∂(Measure.pi μ)) :
    (∫⁻ a, spent a + lower a ∂(μ i)) ≤ ∫⁻ x, total x ∂(Measure.pi μ) := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
    exact @lintegral_oneCoordinate_continuation_lower_succ n X _ μ _ i S
      total spent lower next cont htotal hcont hindep hpoint hbound

end TruncatedControllerPK
end CausalFailureRank

end

section

open MeasureTheory
open scoped ENNReal
set_option autoImplicit false
namespace CausalFailureRank
namespace TruncatedControllerPK

theorem lintegral_oneCoordinate_continuation_upper_succ
    {n : ℕ} {X : Fin (n+1) → Type*} [∀ j, MeasurableSpace (X j)]
    (μ : ∀ j, Measure (X j)) [∀ j, IsProbabilityMeasure (μ j)]
    (i : Fin (n+1)) {S : Type*}
    (total : (∀ j, X j) → ℝ≥0∞) (spent lower : X i → ℝ≥0∞)
    (next : X i → S) (cont : S → (∀ j, X j) → ℝ≥0∞)
    (htotal : Measurable total) (hcont : ∀ s, Measurable (cont s))
    (hindep : ∀ s x y, (∀ j, j ≠ i → x j = y j) → cont s x = cont s y)
    (hpoint : ∀ x, total x ≤ spent (x i) + cont (next (x i)) x)
    (hbound : ∀ a, (∫⁻ x, cont (next a) x ∂(Measure.pi μ)) ≤ lower a) :
    (∫⁻ x, total x ∂(Measure.pi μ)) ≤ ∫⁻ a, spent a + lower a ∂(μ i) := by
  let e := MeasurableEquiv.piFinSuccAbove X i
  let ν := Measure.pi fun j => μ (i.succAbove j)
  have he := (measurePreserving_piFinSuccAbove μ i).symm e
  have at_i (a : X i) (v : ∀ j, X (i.succAbove j)) : e.symm (a,v) i = a := by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have away (a a' : X i) (v : ∀ j, X (i.succAbove j)) :
      ∀ j, j ≠ i → e.symm (a,v) j = e.symm (a',v) j := by
    refine i.forall_iff_succAbove.2 ⟨fun h => False.elim (h rfl), fun j _ => ?_⟩
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hslice (s : S) (a : X i) :
      (∫⁻ x, cont s x ∂(Measure.pi μ)) = ∫⁻ v, cont s (e.symm (a,v)) ∂ν := by
    rw [← he.lintegral_comp_emb e.symm.measurableEmbedding (cont s)]
    rw [lintegral_prod (fun z => cont s (e.symm z)) ((hcont s).comp e.symm.measurable).aemeasurable]
    calc
      _ = ∫⁻ _ : X i, (∫⁻ v, cont s (e.symm (a,v)) ∂ν) ∂(μ i) := by
        apply lintegral_congr
        intro a'
        apply lintegral_congr
        intro v
        exact hindep s _ _ (away a' a v)
      _ = _ := by simp
  rw [← he.lintegral_comp_emb e.symm.measurableEmbedding total]
  rw [lintegral_prod (fun z => total (e.symm z)) (htotal.comp e.symm.measurable).aemeasurable]
  apply lintegral_mono
  intro a
  calc
    _ ≤ ∫⁻ v, spent a + cont (next a) (e.symm (a,v)) ∂ν := by
      apply lintegral_mono
      intro v
      simpa only [at_i] using hpoint (e.symm (a,v))
    _ = spent a + ∫⁻ v, cont (next a) (e.symm (a,v)) ∂ν := by
      rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
    _ ≤ _ := by
      rw [← hslice (next a) a]
      exact add_le_add (le_refl _) (hbound a)

theorem lintegral_oneCoordinate_continuation_upper
    {N : ℕ} {X : Fin N → Type*} [∀ j, MeasurableSpace (X j)]
    (μ : ∀ j, Measure (X j)) [∀ j, IsProbabilityMeasure (μ j)]
    (i : Fin N) {S : Type*}
    (total : (∀ j, X j) → ℝ≥0∞) (spent lower : X i → ℝ≥0∞)
    (next : X i → S) (cont : S → (∀ j, X j) → ℝ≥0∞)
    (htotal : Measurable total) (hcont : ∀ s, Measurable (cont s))
    (hindep : ∀ s x y, (∀ j, j ≠ i → x j = y j) → cont s x = cont s y)
    (hpoint : ∀ x, total x ≤ spent (x i) + cont (next (x i)) x)
    (hbound : ∀ a, (∫⁻ x, cont (next a) x ∂(Measure.pi μ)) ≤ lower a) :
    (∫⁻ x, total x ∂(Measure.pi μ)) ≤ ∫⁻ a, spent a + lower a ∂(μ i) := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
    exact @lintegral_oneCoordinate_continuation_upper_succ n X _ μ _ i S
      total spent lower next cont htotal hcont hindep hpoint hbound

end TruncatedControllerPK
end CausalFailureRank

end

section

open MeasureTheory Set
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace TruncatedControllerPK
variable {N q : ℕ}

noncomputable def failure01 (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (st : State I) (ω : Sample I) : ℝ≥0∞ :=
  if SuccessFrom I κ caps π st ω then 0 else 1

theorem measurable_failure01 (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (st : State I) :
    Measurable (failure01 I κ caps π st) := by
  apply Measurable.ite _ measurable_const measurable_const
  exact measurableSet_native_success I κ caps id measurable_id (fun _ => π)
    (fun _ => measurable_const) st

theorem failure01_tape_suffix (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (st : State I) (ω ω' : Sample I)
    (he : ∀ i : Fin N, st.stage ≤ i.val → ω i = ω' i) :
    failure01 I κ caps π st ω = failure01 I κ caps π st ω' := by
  have E : SuccessFrom I κ caps π st ω ↔ SuccessFrom I κ caps π st ω' := by
    simp only [SuccessFrom,native_run_tape_suffix I κ caps π st ω ω' _ he]
  by_cases h : SuccessFrom I κ caps π st ω
  · simp only [failure01,if_pos h,if_pos (E.mp h)]
  · simp only [failure01,if_neg h,if_neg (fun e => h (E.mpr e))]

theorem failure01_cut (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (st : State I) (ω : Sample I) (n : ℕ) :
    failure01 I κ caps π st ω = failure01 I κ caps π (runFrom I κ caps π st ω n) ω := by
  have E := native_success_at_cut I κ caps π st ω n
  by_cases h : SuccessFrom I κ caps π st ω
  · simp only [failure01,if_pos h,if_pos (E.mp h)]
  · simp only [failure01,if_neg h,if_neg (fun e => h (E.mpr e))]

theorem failure01_probability (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (st : State I) :
    (∫⁻ ω, failure01 I κ caps π st ω ∂(tapeLaw I)) =
      tapeLaw I {ω | ¬ SuccessFrom I κ caps π st ω} := by
  have HM : MeasurableSet {ω | ¬ SuccessFrom I κ caps π st ω} := (measurableSet_native_success I κ caps id measurable_id (fun _ => π)
    (fun _ => measurable_const) st).compl
  have E : failure01 I κ caps π st =
    {ω | ¬ SuccessFrom I κ caps π st ω}.indicator (fun _ => 1) := by
    funext ω
    by_cases h : SuccessFrom I κ caps π st ω
    · simp [failure01,h]
    · simp [failure01,h]
  rw [E,lintegral_indicator_const HM,one_mul]

noncomputable def referenceFillStage {I : Instance N q} (i : Fin N) (a : Bool × (ℕ → I.α i)) :
    Sample I :=
  Function.update (fun j => (false,fun _ => (I.P j false).support_nonempty.choose)) i a

@[simp] theorem referenceFillStage_eq {I : Instance N q} (i : Fin N)
    (a : Bool × (ℕ → I.α i)) : referenceFillStage i a i = a := by
  simp [referenceFillStage]

noncomputable def refCutBudget {I : Instance N q} (i : Fin N) (R : Finset (Fin q)) (r : ℝ) :
    RefCut I → ℝ≥0∞
  | .good _ => ENNReal.ofReal (goodChildRisk I i R r)
  | .bad _ _ => ENNReal.ofReal (badChildRisk I i R r)
  | .stuck | .abort => 1

noncomputable def refCutFailure (I : Instance N q)
    (π : History I → Action N q) : RefCut I → Sample I → ℝ≥0∞
  | .good s | .bad _ s => failure01 I .currentPay (noCaps N) π s
  | .stuck | .abort => fun _ => 1

theorem reference_localize_risk (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q)) (hsel : IsBadChildSelection I sel)
    (i₀ : ℕ) (R₀ : Finset (Fin q)) (r₀ : ℝ)
    (st : State I) (i : Fin N) (R : Finset (Fin q)) (r : ℝ)
    (h : RefGoodEntry st (initMemory i₀ R₀ r₀) i.val R r)
    (good : let π := refAction I sel none i₀ R₀ r₀; ∀ s, RefGoodEntry s (initMemory i₀ R₀ r₀) (i.val+1) R (goodChildRisk I i R r) →
      (∫⁻ ω, failure01 I .currentPay (noCaps N) π s ω ∂(tapeLaw I)) ≤
        ENNReal.ofReal (goodChildRisk I i R r))
    (bad : let π := refAction I sel none i₀ R₀ r₀; ∀ j ∈ I.S i ∩ R, ∀ s, RefGoodEntry s (initMemory i₀ R₀ r₀) (i.val+1)
        (R.erase j) (badChildRisk I i R r) →
      (∫⁻ ω, failure01 I .currentPay (noCaps N) π s ω ∂(tapeLaw I)) ≤
        ENNReal.ofReal (badChildRisk I i R r)) :
    (∫⁻ ω, failure01 I .currentPay (noCaps N) (refAction I sel none i₀ R₀ r₀) st ω ∂(tapeLaw I)) ≤
      ∫⁻ a, refCutBudget i R r (referenceCut I sel i R r st a) ∂(stageLaw I i) := by
  let π := refAction I sel none i₀ R₀ r₀
  let cut := referenceCut I sel i R r st
  let cont (c : RefCut I) : Sample I → ℝ≥0∞ :=
    if c ∈ range cut then refCutFailure I π c else fun _ => 0
  have ext_sound (a : Bool × (ℕ → I.α i)) :
      match cut a with
      | .stuck | .abort => ¬ SuccessFrom I .currentPay (noCaps N) π st (referenceFillStage i a)
      | .good t => RefGoodEntry t (initMemory i₀ R₀ r₀) (i.val+1) R (goodChildRisk I i R r) ∧
          ∃ n, runFrom I .currentPay (noCaps N) π st (referenceFillStage i a) n = t
      | .bad j t => j ∈ I.S i ∩ R ∧ rank I (i.val+1) (R.erase j) = db I i R ∧
          RefGoodEntry t (initMemory i₀ R₀ r₀) (i.val+1) (R.erase j) (badChildRisk I i R r) ∧
          ∃ n, runFrom I .currentPay (noCaps N) π st (referenceFillStage i a) n = t := by
    have H := referenceCut_sound I sel hsel i₀ R₀ r₀ st i R r h (referenceFillStage i a)
    dsimp only at H
    have E : referenceCut I sel i R r st (referenceFillStage i a i) = cut a := by simp [cut]
    rw [E] at H
    cases e : cut a <;> rw [e] at H <;> exact H
  unfold tapeLaw
  simpa only [zero_add] using
    (lintegral_oneCoordinate_continuation_upper (stageLaw I) i
      (failure01 I .currentPay (noCaps N) π st) (fun _ => 0)
      (fun a => refCutBudget i R r (cut a)) cut cont
      (measurable_failure01 I .currentPay (noCaps N) π st)
      (by
        intro c
        unfold cont
        split
        · cases c
          · exact measurable_const
          · exact measurable_const
          · exact measurable_failure01 I .currentPay (noCaps N) π _
          · exact measurable_failure01 I .currentPay (noCaps N) π _
        · exact measurable_const)
      (by
        intro c ω ω' hω
        unfold cont
        split
        next hreach =>
          obtain ⟨a,ha⟩ := hreach
          have H := ext_sound a
          rw [ha] at H
          cases c with
          | stuck => rfl
          | abort => rfl
          | good t =>
            have hs := H.1.stage
            apply failure01_tape_suffix
            intro j hj
            exact hω j (by
              intro e
              subst j
              omega)
          | bad j t =>
            have hs := H.2.2.1.stage
            apply failure01_tape_suffix
            intro j' hj
            exact hω j' (by
              intro e
              subst j'
              omega)
        next _ => rfl)
      (by
        intro ω
        rw [show cont (cut (ω i)) = refCutFailure I π (cut (ω i)) by
          unfold cont
          rw [if_pos ⟨ω i,rfl⟩]]
        have H := referenceCut_sound I sel hsel i₀ R₀ r₀ st i R r h ω
        dsimp only at H
        change (match cut (ω i) with
          | .stuck | .abort => ¬ SuccessFrom I .currentPay (noCaps N) π st ω
          | .good t => RefGoodEntry t (initMemory i₀ R₀ r₀) (i.val+1) R (goodChildRisk I i R r) ∧
              ∃ n, runFrom I .currentPay (noCaps N) π st ω n = t
          | .bad j t => j ∈ I.S i ∩ R ∧ rank I (i.val+1) (R.erase j) = db I i R ∧
              RefGoodEntry t (initMemory i₀ R₀ r₀) (i.val+1) (R.erase j) (badChildRisk I i R r) ∧
              ∃ n, runFrom I .currentPay (noCaps N) π st ω n = t) at H
        cases e : cut (ω i) with
        | stuck => rw [e] at H; simp [failure01,H,refCutFailure]
        | abort => rw [e] at H; simp [failure01,H,refCutFailure]
        | good t =>
          rw [e] at H
          obtain ⟨_,n,hn⟩ := H
          rw [failure01_cut I .currentPay (noCaps N) π st ω n,hn]
          simp [refCutFailure]
        | bad j t =>
          rw [e] at H
          obtain ⟨_,_,_,n,hn⟩ := H
          rw [failure01_cut I .currentPay (noCaps N) π st ω n,hn]
          simp [refCutFailure])
      (by
        intro a
        unfold cont
        rw [if_pos ⟨a,rfl⟩]
        have H := ext_sound a
        cases e : cut a with
        | stuck => simp [refCutFailure,refCutBudget]
        | abort => simp [refCutFailure,refCutBudget]
        | good t => rw [e] at H; exact good t H.1
        | bad j t => rw [e] at H; exact bad j H.1 t H.2.2.1))

end TruncatedControllerPK
end CausalFailureRank

end

section

open MeasureTheory Set
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace TruncatedControllerPK
variable {N q : ℕ}

local instance {α : Type} : MeasurableSpace (List α) := ⊤
local instance {α : Type} : DiscreteMeasurableSpace (List α) := ⟨fun _ => trivial⟩
local instance : MeasurableSpace (Option Bool) := ⊤
local instance : DiscreteMeasurableSpace (Option Bool) := ⟨fun _ => trivial⟩

theorem measurable_tapePrefix {α : Type} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (n : ℕ) :
    Measurable (fun t : ℕ → α => tapePrefix t n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have H (t : ℕ → α) : tapePrefix t (n+1) = tapePrefix t n ++ [t n] := by
      simp [tapePrefix,List.range_succ,List.map_append]
    simp only [H]
    exact (measurable_of_countable (fun z : List α × α => z.1 ++ [z.2])).comp
      (ih.prodMk (measurable_pi_apply n))

theorem measurableSet_no_local_stop {α : Type} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (rule : List α → Option Bool) :
    MeasurableSet {t : ℕ → α | ¬ ∃ n, (rule (tapePrefix t n)).isSome} := by
  have E : {t : ℕ → α | ¬ ∃ n, (rule (tapePrefix t n)).isSome} =
      ⋂ n, (fun t : ℕ → α => tapePrefix t n) ⁻¹' {w | ¬ (rule w).isSome} := by
    ext t
    simp [not_exists]
  rw [E]
  exact MeasurableSet.iInter fun n => measurable_tapePrefix n (by trivial)

theorem stopped_none_equiv {α : Type} (rule : List α → Option Bool) (t : ℕ → α) :
    decisionOf rule t = none ↔ ¬ ∃ n, (rule (tapePrefix t n)).isSome := by
  unfold decisionOf
  split
  next h =>
    simp only [h,not_true_eq_false,iff_false]
    exact Option.isSome_iff_ne_none.mp (Nat.find_spec h)
  next h => simp [h]

theorem no_local_stop_measure_zero {α : Type} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (rule : List α → Option Bool) (μ : Measure (ℕ → α))
    (c : ℝ≥0∞) (hc : c ≠ 0)
    (hcost : (∫⁻ t, c * (stopTime rule t : ℝ≥0∞) ∂μ) ≠ ⊤) :
    μ {t | ¬ ∃ n, (rule (tapePrefix t n)).isSome} = 0 := by
  let S := {t : ℕ → α | ¬ ∃ n, (rule (tapePrefix t n)).isSome}
  have hS : MeasurableSet S := measurableSet_no_local_stop rule
  change μ S = 0
  by_contra hn
  have H : (∫⁻ t, S.indicator (fun _ => (⊤ : ℝ≥0∞)) t ∂μ) ≤
      ∫⁻ t, c * (stopTime rule t : ℝ≥0∞) ∂μ := by
    apply lintegral_mono
    intro t
    by_cases h : t ∈ S
    · have h' : ¬ ∃ n, (rule (tapePrefix t n)).isSome := h
      rw [indicator_of_mem h]
      dsimp only
      unfold stopTime
      rw [dif_neg h',ENat.toENNReal_top,ENNReal.mul_top hc]
    · simp [indicator_of_notMem h]
  rw [lintegral_indicator_const hS,ENNReal.top_mul hn] at H
  exact hcost (top_unique H)

theorem reference_local_stopping_ae (I : Instance N q) (i : Fin N)
    (rule : List (I.α i) → Option Bool)
    (H : ∀ x : Bool, (∫⁻ t, ENNReal.ofReal (I.c i) * (stopTime rule t : ℝ≥0∞)
      ∂(iidLaw I i x)) ≠ ⊤) :
    ∀ᵐ a ∂(stageLaw I i), (localChoice rule a.2).isSome := by
  let S := {t : ℕ → I.α i | ¬ ∃ n, (rule (tapePrefix t n)).isSome}
  have Hzero (x) : (iidLaw I i x) S = 0 :=
    no_local_stop_measure_zero rule (iidLaw I i x) _ (ENNReal.ofReal_pos.mpr (I.c_pos i)).ne' (H x)
  rw [ae_iff]
  have E : {a : Bool × (ℕ → I.α i) | ¬ (localChoice rule a.2).isSome} = univ ×ˢ S := by
    ext a
    simp only [Set.mem_setOf_eq,Set.mem_prod,Set.mem_univ,true_and,S]
    constructor
    · intro h
      have hh : localChoice rule a.2 = none := by
        cases e : localChoice rule a.2 <;> simp [e] at h ⊢
      rintro ⟨k,hk⟩
      simp [localChoice_none rule a.2 hh k] at hk
    · intro h
      unfold localChoice
      rw [dif_neg h]
      simp
  rw [E]
  simp [stageLaw,Measure.add_apply,Measure.smul_apply,Measure.prod_prod,Hzero]

theorem measurable_local_decision {α : Type} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (rule : List α → Option Bool) :
    Measurable (fun t : ℕ → α => decisionOf rule t) := by
  apply measurable_to_countable'
  intro b
  cases b with
  | none =>
    have E : (fun t : ℕ → α => decisionOf rule t) ⁻¹' {none} =
        {t : ℕ → α | ¬ ∃ n, (rule (tapePrefix t n)).isSome} := by
      ext t
      simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_setOf_eq,stopped_none_equiv]
    rw [E]
    exact measurableSet_no_local_stop rule
  | some b =>
    let S (n : ℕ) := (fun t : ℕ → α => tapePrefix t n) ⁻¹' {ys | rule ys = some b}
    let T (k : ℕ) := (fun t : ℕ → α => tapePrefix t k) ⁻¹' {ys | rule ys = none}
    have E : (fun t : ℕ → α => decisionOf rule t) ⁻¹' {some b} =
        ⋃ n, S n ∩ (⋂ k < n, T k) := by
      ext t
      simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_iUnion,Set.mem_iInter,Set.mem_inter_iff,
        Set.mem_setOf_eq,S,T]
      by_cases h : ∃ n, (rule (tapePrefix t n)).isSome
      · unfold decisionOf
        rw [dif_pos h]
        constructor
        · intro H
          refine ⟨Nat.find h,H,?_⟩
          intro k hk
          have HH := Nat.find_min h hk
          cases E : rule (tapePrefix t k)
          · rfl
          · exact (HH (by simp [E])).elim
        · rintro ⟨n,hn,H⟩
          have hLe := Nat.find_min' h (show (rule (tapePrefix t n)).isSome from by simp [hn])
          have E : Nat.find h = n := by
            by_contra he
            have hl := lt_of_le_of_ne hLe he
            have Hn := H _ hl
            have HH := Nat.find_spec h
            simp [Hn] at HH
          rw [E,hn]
      · unfold decisionOf
        rw [dif_neg h]
        constructor
        · simp
        · rintro ⟨k,hk,_⟩
          exact (h ⟨k,by simp [hk]⟩).elim
    rw [E]
    exact MeasurableSet.iUnion fun n => (measurable_tapePrefix n (by trivial)).inter
      (MeasurableSet.iInter fun k => MeasurableSet.iInter fun h => measurable_tapePrefix k (by trivial))

theorem measurableSet_stage_error (I : Instance N q) (i : Fin N)
    (rule : List (I.α i) → Option Bool) :
    MeasurableSet {a : Bool × (ℕ → I.α i) | decisionOf rule a.2 ≠ some a.1} := by
  have H := (measurable_local_decision rule).comp
    (measurable_snd : Measurable (Prod.snd : Bool × (ℕ → I.α i) → (ℕ → I.α i)))
  exact (measurableSet_eq_fun H ((measurable_of_countable (some : Bool → Option Bool)).comp measurable_fst)).compl

end TruncatedControllerPK
end CausalFailureRank

end

section

section
open MeasureTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace CausalFailureRank
namespace TruncatedControllerPK
variable {N q : ℕ}

theorem pointMass_real_pos (I : Instance N q) (i : Fin N) (x : Bool) (y : I.α i) :
    0 < (I.P i x y).toReal := by
  exact ENNReal.toReal_pos (I.P_support i x y) ((I.P i x).apply_ne_top y)

theorem pointMass_real_sum (I : Instance N q) (i : Fin N) (x : Bool) :
    (∑ y, (I.P i x y).toReal) = 1 := by
  rw [← ENNReal.toReal_sum (fun y _ => (I.P i x).apply_ne_top y)]
  have E : (∑ y : I.α i, I.P i x y) = 1 := by
    calc
      _ = ∑' y : I.α i, I.P i x y := (tsum_fintype (f := fun y : I.α i => I.P i x y)).symm
      _ = 1 := (I.P i x).tsum_coe
  rw [E, ENNReal.toReal_one]

theorem KL_positive (I : Instance N q) (i : Fin N) (x : Bool) : 0 < D I i x := by
  let p (y : I.α i) := (I.P i x y).toReal
  let r (y : I.α i) := (I.P i (!x) y).toReal
  have hp (y) : 0 < p y := pointMass_real_pos I i x y
  have hr (y) : 0 < r y := pointMass_real_pos I i (!x) y
  have hdiv (y) : 0 < r y / p y := div_pos (hr y) (hp y)
  have pdiff : ∃ y, r y ≠ p y := by
    by_contra h
    push_neg at h
    have H : I.P i (!x) = I.P i x := by
      ext y
      exact (ENNReal.toReal_eq_toReal_iff' ((I.P i (!x)).apply_ne_top y) ((I.P i x).apply_ne_top y)).mp (h y)
    cases x
    · exact I.P_ne i H.symm
    · exact I.P_ne i H
  obtain ⟨y,hy⟩ := pdiff
  have hd : r y / p y ≠ 1 := by
    intro he
    exact hy (by linarith [(div_eq_iff (hp y).ne').1 he])
  have hs : (∑ y, p y * Real.log (r y/p y)) < ∑ y, (r y-p y) := by
    apply Finset.sum_lt_sum
    · intro z hz
      have E := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (hdiv z)) (hp z).le
      simpa only [mul_sub,mul_one,mul_div_cancel₀ _ (hp z).ne'] using E
    · refine ⟨y,Finset.mem_univ _,?_⟩
      have E := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (hdiv y) hd) (hp y)
      simpa only [mul_sub,mul_one,mul_div_cancel₀ _ (hp y).ne'] using E
  have h0 : (∑ y, (r y - p y)) = 0 := by
    rw [Finset.sum_sub_distrib,pointMass_real_sum I i (!x),pointMass_real_sum I i x,sub_self]
  rw [h0] at hs
  unfold D
  change 0 < ∑ y, p y * Real.log (p y/r y)
  simp_rw [show ∀ z, p z/r z = (r z/p z)⁻¹ from fun z => by field_simp, Real.log_inv,mul_neg,Finset.sum_neg_distrib]
  linarith

noncomputable def boolPrior (I : Instance N q) (i : Fin N) (x : Bool) : ℝ :=
  if x then I.prior i else 1-I.prior i

noncomputable def historyMass (I : Instance N q) (i : Fin N) (x : Bool)
    (ys : List (I.α i)) : ℝ :=
  boolPrior I i x * (ys.map fun y => (I.P i x y).toReal).prod

theorem boolPrior_pos (I : Instance N q) (i : Fin N) (x : Bool) : 0 < boolPrior I i x := by
  cases x <;> simp [boolPrior, I.prior_pos i, I.prior_lt_one i, sub_pos]

theorem historyMass_pos (I : Instance N q) (i : Fin N) (x : Bool) (ys : List (I.α i)) :
    0 < historyMass I i x ys := by
  unfold historyMass
  apply mul_pos (boolPrior_pos I i x)
  induction ys with
  | nil => simp
  | cons y ys ih => simpa only [List.map_cons,List.prod_cons] using mul_pos (pointMass_real_pos I i x y) ih

theorem posterior_of_masses (I : Instance N q) (i : Fin N) (ys : List (I.α i)) :
    posterior I i ys = historyMass I i true ys/(historyMass I i true ys + historyMass I i false ys) := by
  rfl

theorem one_sub_posterior (I : Instance N q) (i : Fin N) (ys : List (I.α i)) :
    1 - posterior I i ys = historyMass I i false ys/(historyMass I i true ys + historyMass I i false ys) := by
  rw [posterior_of_masses]
  have h := add_pos (historyMass_pos I i true ys) (historyMass_pos I i false ys)
  field_simp [h.ne']
  ring

noncomputable def logOdds (I : Instance N q) (i : Fin N) (x : Bool) (ys : List (I.α i)) : ℝ :=
  Real.log (historyMass I i x ys / historyMass I i (!x) ys)

noncomputable def logIncrement (I : Instance N q) (i : Fin N) (x : Bool) (y : I.α i) : ℝ :=
  Real.log ((I.P i x y).toReal / (I.P i (!x) y).toReal)

theorem historyMass_append_singleton (I : Instance N q) (i : Fin N) (x : Bool)
    (ys : List (I.α i)) (y : I.α i) :
    historyMass I i x (ys ++ [y]) = historyMass I i x ys * (I.P i x y).toReal := by
  simp [historyMass,List.prod_append,mul_assoc]

theorem logOdds_step (I : Instance N q) (i : Fin N) (x : Bool) (ys : List (I.α i)) (y : I.α i) :
    logOdds I i x (ys ++ [y]) = logOdds I i x ys + logIncrement I i x y := by
  unfold logOdds logIncrement
  rw [historyMass_append_singleton,historyMass_append_singleton,mul_div_mul_comm,
    Real.log_mul (div_pos (historyMass_pos I i x ys) (historyMass_pos I i (!x) ys)).ne'
      (div_pos (pointMass_real_pos I i x y) (pointMass_real_pos I i (!x) y)).ne']

theorem logOdds_alive_le (I : Instance N q) (i : Fin N) (x : Bool) (p : ℝ) (hp : 0 < p)
    (ys : List (I.α i)) (h : sprtRule I i p ys = none) :
    logOdds I i x ys ≤ Real.log (1/p) := by
  classical
  have hn : p < min (posterior I i ys) (1-posterior I i ys) := by
    unfold sprtRule at h
    split at h
    · contradiction
    · exact lt_of_not_ge (by assumption)
  rw [lt_min_iff,one_sub_posterior,posterior_of_masses] at hn
  let a := historyMass I i x ys
  let b := historyMass I i (!x) ys
  have ha : 0 < a := historyMass_pos I i x ys
  have hb : 0 < b := historyMass_pos I i (!x) ys
  have hb' : p < b/(a+b) := by
    cases x
    · simpa [a,b,add_comm] using hn.1
    · simpa [a,b] using hn.2
  have C : p*(a+b) < b := (lt_div_iff₀ (add_pos ha hb)).mp hb'
  have A : p*a ≤ b := by nlinarith [mul_pos hp hb]
  apply Real.log_le_log (div_pos ha hb)
  exact (div_le_div_iff₀ hb hp).2 (by simpa [mul_comm] using A)

end TruncatedControllerPK
end CausalFailureRank
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
namespace CausalFailureRank
namespace TruncatedControllerPK
variable {N q : ℕ}

noncomputable def clippedDuration {α : Type} (rule : List α → Option Bool)
    (tape : ℕ → α) (n : ℕ) : ℕ :=
  if h : ∃ k, k ≤ n ∧ (rule (tapePrefix tape k)).isSome then Nat.find h else n

theorem clipped_le {α : Type} (rule : List α → Option Bool) (tape : ℕ → α) (n : ℕ) :
    clippedDuration rule tape n ≤ n := by
  unfold clippedDuration
  split
  next h => exact (Nat.find_spec h).1
  · exact le_rfl

theorem clipped_before {α : Type} (rule : List α → Option Bool) (tape : ℕ → α) (n k : ℕ)
    (hk : k < clippedDuration rule tape n) : rule (tapePrefix tape k) = none := by
  have H : k ≤ n := hk.le.trans (clipped_le rule tape n)
  by_contra hn
  have hn' : (rule (tapePrefix tape k)).isSome := Option.isSome_iff_ne_none.mpr hn
  unfold clippedDuration at hk
  split at hk
  next h => exact Nat.find_min h hk ⟨H,hn'⟩
  next h => exact h ⟨k,H,hn'⟩

theorem clipped_eq_min {α : Type} (rule : List α → Option Bool) (tape : ℕ → α) (n : ℕ) :
    (clippedDuration rule tape n : ℕ∞) = min (stopTime rule tape) n := by
  classical
  by_cases H : ∃ k, (rule (tapePrefix tape k)).isSome
  · rw [stopTime,dif_pos H]
    by_cases M : Nat.find H ≤ n
    · have h : ∃ k, k ≤ n ∧ (rule (tapePrefix tape k)).isSome := ⟨_,M,Nat.find_spec H⟩
      rw [clippedDuration,dif_pos h,min_eq_left (by exact_mod_cast M)]
      congr 1
      exact le_antisymm (Nat.find_min' h ⟨M,Nat.find_spec H⟩) (Nat.find_min' H (Nat.find_spec h).2)
    · have h : ¬∃ k, k ≤ n ∧ (rule (tapePrefix tape k)).isSome := by
        rintro ⟨k,hk,hS⟩
        exact M ((Nat.find_min' H hS).trans hk)
      rw [clippedDuration,dif_neg h,min_eq_right (by exact_mod_cast (not_le.mp M).le)]
  · have h : ¬∃ k, k ≤ n ∧ (rule (tapePrefix tape k)).isSome := fun ⟨k,_,Hk⟩ => H ⟨k,Hk⟩
    rw [clippedDuration,dif_neg h,stopTime,dif_neg H,min_eq_right le_top]

theorem tapePrefix_step {α : Type} (tape : ℕ → α) (k : ℕ) :
    tapePrefix tape (k+1) = tapePrefix tape k ++ [tape k] := by
  simp [tapePrefix,List.range_succ,List.map_append]

theorem logOdds_prefix_walk (I : Instance N q) (i : Fin N) (x : Bool) (tape : ℕ → I.α i) (k : ℕ) :
    logOdds I i x (tapePrefix tape k) =
      logOdds I i x [] + ∑ j ∈ Finset.range k, logIncrement I i x (tape j) := by
  induction k with
  | zero => simp [tapePrefix]
  | succ k ih =>
    rw [tapePrefix_step,logOdds_step,ih,Finset.sum_range_succ,add_assoc]

noncomputable def maxIncrement (I : Instance N q) (i : Fin N) : ℝ :=
  ∑ x : Bool, ∑ y : I.α i, |logIncrement I i x y|

theorem maxIncrement_nonneg (I : Instance N q) (i : Fin N) : 0 ≤ maxIncrement I i := by
  unfold maxIncrement
  positivity

theorem increment_le_max (I : Instance N q) (i : Fin N) (x : Bool) (y : I.α i) :
    logIncrement I i x y ≤ maxIncrement I i := by
  unfold maxIncrement
  refine (le_abs_self _).trans ((Finset.single_le_sum (f := fun z : I.α i =>
    |logIncrement I i x z|) (fun _ _ => abs_nonneg _) (Finset.mem_univ y)).trans ?_)
  exact Finset.single_le_sum (f := fun b : Bool => ∑ y : I.α i, |logIncrement I i b y|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ x)

theorem stopped_walk_le (I : Instance N q) (i : Fin N) (x : Bool) (p : ℝ) (hp : 0 < p)
    (hP : p ≤ 1) (tape : ℕ → I.α i) (n : ℕ) :
    (∑ j ∈ Finset.range (clippedDuration (sprtRule I i p) tape n),
      logIncrement I i x (tape j)) ≤ Real.log (1/p) + (maxIncrement I i + |logOdds I i x []|) := by
  generalize he : clippedDuration (sprtRule I i p) tape n = t
  cases t with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty]
    have hlog := Real.log_nonneg ((le_div_iff₀ hp).2 (by simpa using hP))
    linarith [maxIncrement_nonneg I i,abs_nonneg (logOdds I i x [])]
  | succ k =>
    have H := clipped_before (sprtRule I i p) tape n k (by rw [he]; omega)
    have C := logOdds_alive_le I i x p hp (tapePrefix tape k) H
    rw [logOdds_prefix_walk I i x tape k] at C
    have B := increment_le_max I i x (tape k)
    rw [Finset.sum_range_succ]
    linarith [neg_abs_le (logOdds I i x [])]

end TruncatedControllerPK
end CausalFailureRank
end

section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
namespace CausalFailureRank
namespace TruncatedControllerPK
variable {N q : ℕ}

def prefixFiber {α : Type} (tape : ℕ → α) (n : ℕ) : Set (ℕ → α) :=
  {ω | tapePrefix ω n = tapePrefix tape n}

theorem prefixFiber_pi {α : Type} (tape : ℕ → α) (n : ℕ) :
    prefixFiber tape n = (↑(Finset.range n) : Set ℕ).pi (fun j => {tape j}) := by
  ext ω
  simp [prefixFiber,tapePrefix,List.map_inj_left]

theorem prefixFiber_meas {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α]
    (tape : ℕ → α) (n : ℕ) : MeasurableSet (prefixFiber tape n) := by
  rw [prefixFiber_pi]
  exact MeasurableSet.pi (Finset.finite_toSet _).countable (fun _ _ => measurableSet_singleton _)

theorem iid_prefixFiber (I : Instance N q) (i : Fin N) (x : Bool) (tape : ℕ → I.α i) (n : ℕ) :
    iidLaw I i x (prefixFiber tape n) = ∏ j ∈ Finset.range n, I.P i x (tape j) := by
  unfold iidLaw
  rw [prefixFiber_pi,Measure.infinitePi_pi _ (fun j _ => measurableSet_singleton (tape j))]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

theorem tapePrefix_prod {α β : Type} [CommMonoid β] (tape : ℕ → α) (f : α → β) (n : ℕ) :
    ((tapePrefix tape n).map f).prod = ∏ j ∈ Finset.range n, f (tape j) := by
  induction n with
  | zero => simp [tapePrefix]
  | succ k ih => rw [tapePrefix_step,List.map_append,List.prod_append,ih,Finset.prod_range_succ]; simp

theorem iid_prefixFiber_real (I : Instance N q) (i : Fin N) (x : Bool) (tape : ℕ → I.α i) (n : ℕ) :
    (iidLaw I i x (prefixFiber tape n)).toReal =
      ((tapePrefix tape n).map fun y => (I.P i x y).toReal).prod := by
  rw [iid_prefixFiber, ENNReal.toReal_prod,tapePrefix_prod]

theorem stage_prefix_atom (I : Instance N q) (i : Fin N) (x : Bool) (tape : ℕ → I.α i) (n : ℕ) :
    (stageLaw I i) (({x} : Set Bool) ×ˢ prefixFiber tape n) =
      ENNReal.ofReal (historyMass I i x (tapePrefix tape n)) := by
  have E := iid_prefixFiber_real I i x tape n
  have ht : iidLaw I i x (prefixFiber tape n) ≠ ⊤ := measure_ne_top _ _
  rw [stageLaw,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,
    Measure.prod_prod,Measure.prod_prod]
  rw [historyMass,← E,ENNReal.ofReal_mul (boolPrior_pos I i x).le,ENNReal.ofReal_toReal ht]
  cases x <;> simp [boolPrior]

theorem iid_coordinate_map (I : Instance N q) (i : Fin N) (x : Bool) (j : ℕ) :
    (iidLaw I i x).map (fun tape => tape j) = (I.P i x).toMeasure := by
  unfold iidLaw
  exact Measure.infinitePi_map_eval _ j

theorem iid_coordinates_indep (I : Instance N q) (i : Fin N) (x : Bool) :
    iIndepFun (fun (j : ℕ) (tape : ℕ → I.α i) => tape j) (iidLaw I i x) := by
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map (fun _ => measurable_pi_apply _)).mpr
  rw [show (fun (ω : ℕ → I.α i) j => ω j) = id by rfl, Measure.map_id]
  simp_rw [iid_coordinate_map]
  rfl

theorem clipped_least_guard {α : Type} (rule : List α → Option Bool) (tape : ℕ → α) (n k : ℕ) :
    k < clippedDuration rule tape n ↔ k < n ∧ ∀ j ≤ k, rule (tapePrefix tape j) = none := by
  constructor
  · intro h
    exact ⟨h.trans_le (clipped_le rule tape n),fun j hj => clipped_before rule tape n j (hj.trans_lt h)⟩
  · rintro ⟨h,hj⟩
    unfold clippedDuration
    split
    next H =>
      by_contra hn
      have hh := Nat.find_spec H
      simp only [hj _ (Nat.le_of_not_gt hn),Option.isSome_none,Bool.false_eq_true] at hh
      exact hh.2
    next H => exact h

end TruncatedControllerPK
end CausalFailureRank
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
namespace CausalFailureRank
namespace TruncatedControllerPK
variable {N q : ℕ}

theorem sprt_wrong_mass_le (I : Instance N q) (i : Fin N) (p : ℝ) (ys : List (I.α i))
    (x : Bool) (hc : sprtRule I i p ys = some x) :
    historyMass I i (!x) ys ≤ p*(historyMass I i true ys + historyMass I i false ys) := by
  let a := historyMass I i true ys
  let b := historyMass I i false ys
  have H : 0 < a+b := add_pos (historyMass_pos I i true ys) (historyMass_pos I i false ys)
  unfold sprtRule at hc
  split at hc
  next ok =>
    injection hc with h
    have e₁ : posterior I i ys = a/(a+b) := posterior_of_masses I i ys
    have e₂ : 1 - posterior I i ys = b/(a+b) := one_sub_posterior I i ys
    cases x
    · have hp : posterior I i ys < 1/2 := lt_of_not_ge (of_decide_eq_false h)
      have HH : posterior I i ys ≤ 1 - posterior I i ys := by linarith
      rw [min_eq_left HH,e₁] at ok
      exact (div_le_iff₀ H).mp ok
    · have hp : (1/2 : ℝ) ≤ posterior I i ys := of_decide_eq_true h
      have HH : 1-posterior I i ys ≤ posterior I i ys := by linarith
      rw [min_eq_right HH,e₂] at ok
      exact (div_le_iff₀ H).mp ok
  next hn => contradiction

theorem sprt_wrong_atom_le (I : Instance N q) (i : Fin N) (p : ℝ) (hp : 0 ≤ p)
    (tape : ℕ → I.α i) (n : ℕ) (x : Bool) (hc : sprtRule I i p (tapePrefix tape n) = some x) :
    (stageLaw I i) (({!x} : Set Bool) ×ˢ prefixFiber tape n) ≤
      ENNReal.ofReal p * ((stageLaw I i) (({true} : Set Bool) ×ˢ prefixFiber tape n) +
        (stageLaw I i) (({false} : Set Bool) ×ˢ prefixFiber tape n)) := by
  rw [stage_prefix_atom,stage_prefix_atom,stage_prefix_atom,
    ← ENNReal.ofReal_add (historyMass_pos I i true _).le (historyMass_pos I i false _).le,
    ← ENNReal.ofReal_mul hp]
  exact ENNReal.ofReal_le_ofReal (sprt_wrong_mass_le I i p _ x hc)

theorem identicalPrefix_before {α : Type} (u v : ℕ → α) (m n : ℕ) (hle : m ≤ n)
    (h : tapePrefix u n = tapePrefix v n) : tapePrefix u m = tapePrefix v m := by
  unfold tapePrefix at *
  rw [List.map_inj_left] at h ⊢
  intro j hj
  exact h j (List.mem_range.mpr ((List.mem_range.mp hj).trans_le hle))

theorem first_stop_prefix_decision {α : Type} (rule : List α → Option Bool)
    (tape t : ℕ → α) (n : ℕ) (x : Bool) (h : rule (tapePrefix tape n) = some x)
    (hbefore : ∀ j < n, rule (tapePrefix tape j) = none) (hp : t ∈ prefixFiber tape n) :
    decisionOf rule t = some x := by
  have hcur : rule (tapePrefix t n) = some x := hp ▸ h
  have H : ∃ k, (rule (tapePrefix t k)).isSome := ⟨n,by simp [hcur]⟩
  have hfind : Nat.find H = n := by
    refine le_antisymm (Nat.find_min' H (by simp [hcur])) ?_
    by_contra ht
    have hl := Nat.find_spec H
    have HB := identicalPrefix_before t tape (Nat.find H) n (Nat.le_of_not_ge ht) hp
    rw [HB,hbefore _ (Nat.lt_of_not_ge ht)] at hl
    simp at hl
  rw [decisionOf,dif_pos H,hfind,hcur]

end TruncatedControllerPK
end CausalFailureRank
end

section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
namespace CausalFailureRank
namespace TruncatedControllerPK
variable {N q : ℕ}

noncomputable def sampleFlag {α : Type} (rule : List α → Option Bool) (tape : ℕ → α) (k : ℕ) : ℝ :=
  if ∀ j ≤ k, rule (tapePrefix tape j) = none then 1 else 0

def extendFin {α : Type} {k : ℕ} (a : α) (x : Fin k → α) (j : ℕ) : α :=
  if h : j < k then x ⟨j,h⟩ else a

theorem sampleFlag_local {α : Type} (rule : List α → Option Bool) (x y : ℕ → α) (k : ℕ)
    (h : ∀ j < k, x j = y j) : sampleFlag rule x k = sampleFlag rule y k := by
  have E (j : ℕ) (hj : j ≤ k) : tapePrefix x j = tapePrefix y j := by
    exact List.map_inj_left.mpr fun t ht => h t ((List.mem_range.mp ht).trans_le hj)
  unfold sampleFlag
  congr 1
  exact propext (forall_congr' fun j => forall_congr' fun hj => by rw [E j hj])

theorem sampleFlag_meas {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (a : α) (rule : List α → Option Bool) (k : ℕ) :
    Measurable fun tape : ℕ → α => sampleFlag rule tape k := by
  let F (z : Fin k → α) := sampleFlag rule (extendFin a z) k
  have mF : Measurable F := measurable_of_countable _
  have E : (fun tape : ℕ → α => sampleFlag rule tape k) = F ∘ (fun tape (j : Fin k) => tape j) := by
    funext tape
    apply sampleFlag_local
    intro j hj
    simp [extendFin,hj]
  rw [E]
  exact mF.comp (measurable_pi_lambda _ fun _ => measurable_pi_apply _)

theorem sampleFlag_indep {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (a : α) (rule : List α → Option Bool) (g : α → ℝ) (k : ℕ) (μ : Measure (ℕ → α))
    (hind : iIndepFun (fun (t : ℕ) (ω : ℕ → α) => ω t) μ) :
    IndepFun (fun tape : ℕ → α => sampleFlag rule tape k) (fun tape : ℕ → α => g (tape k)) μ := by
  let A := Finset.range k
  let B : Finset ℕ := {k}
  have HH : Disjoint A B := by simp [A,B]
  let f (z : A → α) (t : Fin k) := z ⟨t,Finset.mem_range.mpr t.isLt⟩
  let G (z : B → α) := z ⟨k,Finset.mem_singleton_self k⟩
  have hf : Measurable f := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have hg : Measurable G := measurable_pi_apply _
  let Y (z : Fin k → α) := sampleFlag rule (extendFin a z) k
  have mY : Measurable Y := measurable_of_countable _
  have hG : Measurable g := measurable_of_countable _
  have H := ((hind.indepFun_finset A B HH (fun _ => measurable_pi_apply _)).comp hf hg).comp mY hG
  have E : (fun tape : ℕ → α => sampleFlag rule tape k) = Y ∘ (fun tape (j : Fin k) => tape j) := by
    funext tape
    apply sampleFlag_local
    intro j hj
    simp [extendFin,hj]
  rw [E]
  exact H

theorem sampleFlag_sum {α : Type} (rule : List α → Option Bool) (tape : ℕ → α) (n : ℕ)
    (g : ℕ → ℝ) :
    (∑ k ∈ Finset.range n, sampleFlag rule tape k * g k) =
      ∑ k ∈ Finset.range (clippedDuration rule tape n), g k := by
  let m := clippedDuration rule tape n
  have hm := clipped_le rule tape n
  calc
    _ = ∑ k ∈ Finset.range n, if k < m then g k else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      have h := Finset.mem_range.mp hk
      have H : k < m ↔ ∀ j ≤ k, rule (tapePrefix tape j) = none :=
        (clipped_least_guard rule tape n k).trans (and_iff_right h)
      by_cases hK : k < m <;> simp [sampleFlag,← H,hK]
    _ = ∑ k ∈ Finset.range m, if k < m then g k else 0 := by
      symm
      apply Finset.sum_subset (Finset.range_subset_range.mpr hm)
      intro k _ h
      rw [if_neg (by simpa only [Finset.mem_range] using h)]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k h
      rw [if_pos (Finset.mem_range.mp h)]

theorem logIncrement_abs_le (I : Instance N q) (i : Fin N) (x : Bool) (y : I.α i) :
    |logIncrement I i x y| ≤ maxIncrement I i := by
  unfold maxIncrement
  refine (Finset.single_le_sum (f := fun z : I.α i =>
    |logIncrement I i x z|) (fun _ _ => abs_nonneg _) (Finset.mem_univ y)).trans ?_
  exact Finset.single_le_sum (f := fun b : Bool => ∑ y : I.α i, |logIncrement I i b y|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ x)

theorem iid_increment_mean (I : Instance N q) (i : Fin N) (x : Bool) (k : ℕ) :
    (∫ tape, logIncrement I i x (tape k) ∂iidLaw I i x) = D I i x := by
  rw [← integral_map (measurable_pi_apply k).aemeasurable
    (measurable_of_countable (logIncrement I i x)).aestronglyMeasurable, iid_coordinate_map]
  rw [integral_fintype .of_finite]
  unfold D
  congr with y
  rw [measureReal_def,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rfl

end TruncatedControllerPK
end CausalFailureRank
end

section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
namespace CausalFailureRank
namespace TruncatedControllerPK
variable {N q : ℕ}

theorem iid_wald_clipped (I : Instance N q) (i : Fin N) (x : Bool) (p : ℝ) (n : ℕ) :
    (∫ tape, ∑ k ∈ Finset.range (clippedDuration (sprtRule I i p) tape n),
      logIncrement I i x (tape k) ∂iidLaw I i x) =
    (∫ tape, (clippedDuration (sprtRule I i p) tape n : ℝ) ∂iidLaw I i x) * D I i x := by
  obtain ⟨a,_⟩ := (I.P i x).support_nonempty
  let rule := sprtRule I i p
  let μ := iidLaw I i x
  let F (k : ℕ) (tape : ℕ → I.α i) := sampleFlag rule tape k
  let G (k : ℕ) (tape : ℕ → I.α i) := logIncrement I i x (tape k)
  have fM : ∀ k, Measurable (F k) := sampleFlag_meas a rule
  have gM (k : ℕ) : Measurable (G k) := (measurable_of_countable (logIncrement I i x)).comp (measurable_pi_apply k)
  have fB (k : ℕ) (tape : ℕ → I.α i) : ‖F k tape‖ ≤ 1 := by
    unfold F sampleFlag
    split <;> norm_num
  have fI (k : ℕ) : Integrable (F k) μ := (integrable_const (1 : ℝ)).mono'
    (fM k).aestronglyMeasurable (Eventually.of_forall fun tape => by simpa using fB k tape)
  have fgI (k : ℕ) : Integrable (fun tape => F k tape * G k tape) μ := by
    apply (integrable_const (maxIncrement I i)).mono' ((fM k).mul (gM k)).aestronglyMeasurable
    apply Eventually.of_forall
    intro tape
    change ‖F k tape * G k tape‖ ≤ maxIncrement I i
    rw [norm_mul,Real.norm_eq_abs (G k tape)]
    exact (mul_le_mul_of_nonneg_right (fB k tape) (abs_nonneg _)).trans (by
      simpa [G] using logIncrement_abs_le I i x (tape k))
  have E1 (tape : ℕ → I.α i) :
      (∑ k ∈ Finset.range (clippedDuration rule tape n), logIncrement I i x (tape k)) =
        ∑ k ∈ Finset.range n, F k tape * G k tape :=
    (sampleFlag_sum rule tape n (fun k => logIncrement I i x (tape k))).symm
  have E2 (tape : ℕ → I.α i) : (clippedDuration rule tape n : ℝ) = ∑ k ∈ Finset.range n, F k tape := by
    have H := (sampleFlag_sum rule tape n (fun _ => 1)).symm
    simpa [F] using H
  change (∫ tape, ∑ k ∈ Finset.range (clippedDuration rule tape n), logIncrement I i x (tape k) ∂μ) =
    (∫ tape, (clippedDuration rule tape n : ℝ) ∂μ) * D I i x
  simp_rw [E1,E2]
  rw [integral_finset_sum _ (fun k _ => fgI k),integral_finset_sum _ (fun k _ => fI k),Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have H := sampleFlag_indep a rule (logIncrement I i x) k μ (iid_coordinates_indep I i x)
  rw [H.integral_fun_mul_eq_mul_integral (fM k).aestronglyMeasurable (gM k).aestronglyMeasurable]
  rw [iid_increment_mean]

theorem iid_clipped_real_cost (I : Instance N q) (i : Fin N) (x : Bool)
    (p : ℝ) (hp : 0 < p) (hP : p ≤ 1) (n : ℕ) :
    (∫ tape, (clippedDuration (sprtRule I i p) tape n : ℝ) ∂iidLaw I i x) ≤
      (Real.log (1/p) + (maxIncrement I i + ∑ b : Bool, |logOdds I i b []|)) / D I i x := by
  obtain ⟨a,_⟩ := (I.P i x).support_nonempty
  let μ := iidLaw I i x
  let rule := sprtRule I i p
  let F (k : ℕ) (tape : ℕ → I.α i) := sampleFlag rule tape k
  let G (k : ℕ) (tape : ℕ → I.α i) := logIncrement I i x (tape k)
  have fgI (k : ℕ) : Integrable (fun tape => F k tape * G k tape) μ := by
    have fM : Measurable (F k) := sampleFlag_meas a rule k
    have gM : Measurable (G k) := (measurable_of_countable (logIncrement I i x)).comp (measurable_pi_apply k)
    apply (integrable_const (maxIncrement I i)).mono' (fM.mul gM).aestronglyMeasurable
    apply Eventually.of_forall
    intro tape
    change ‖F k tape * G k tape‖ ≤ maxIncrement I i
    rw [norm_mul,Real.norm_eq_abs (G k tape)]
    have fB : ‖F k tape‖ ≤ 1 := by unfold F sampleFlag; split <;> norm_num
    exact (mul_le_mul_of_nonneg_right fB (abs_nonneg _)).trans (by
      simpa [G] using logIncrement_abs_le I i x (tape k))
  let C := Real.log (1/p) + (maxIncrement I i + ∑ b : Bool, |logOdds I i b []|)
  have hC : ∀ tape, (∑ k ∈ Finset.range (clippedDuration rule tape n), G k tape) ≤ C := by
    intro tape
    have H := stopped_walk_le I i x p hp hP tape n
    have B : |logOdds I i x []| ≤ ∑ b : Bool, |logOdds I i b []| :=
      Finset.single_le_sum (f := fun b : Bool => |logOdds I i b []|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
    exact H.trans (add_le_add_right (add_le_add_right B _) _)
  have EI : Integrable (fun tape => ∑ k ∈ Finset.range (clippedDuration rule tape n), G k tape) μ := by
    simp_rw [← sampleFlag_sum rule _ n]
    exact integrable_finset_sum _ (fun k _ => fgI k)
  have Hb := integral_mono_ae EI (integrable_const C) (Eventually.of_forall hC)
  rw [iid_wald_clipped I i x p n] at Hb
  apply (le_div_iff₀ (KL_positive I i x)).2
  simpa only [integral_const,probReal_univ,one_smul] using Hb

end TruncatedControllerPK
end CausalFailureRank
end

section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
namespace CausalFailureRank
namespace TruncatedControllerPK
variable {N q : ℕ}

theorem clipped_real_repr {α : Type} (rule : List α → Option Bool) (tape : ℕ → α) (n : ℕ) :
    (clippedDuration rule tape n : ℝ) = ∑ k ∈ Finset.range n, sampleFlag rule tape k := by
  simpa using (sampleFlag_sum rule tape n (fun _ => 1)).symm

theorem clipped_real_meas {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (a : α) (rule : List α → Option Bool) (n : ℕ) :
    Measurable fun tape : ℕ → α => (clippedDuration rule tape n : ℝ) := by
  simp_rw [clipped_real_repr]
  exact Finset.measurable_fun_sum _ (fun j _ => sampleFlag_meas a rule j)

theorem clipped_nat_meas {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (a : α) (rule : List α → Option Bool) (n : ℕ) :
    Measurable fun tape : ℕ → α => (clippedDuration rule tape n : ENNReal) := by
  simp_rw [← ENNReal.ofReal_natCast]
  exact (clipped_real_meas a rule n).ennreal_ofReal

theorem clipped_ennreal_sup {α : Type} (rule : List α → Option Bool) (tape : ℕ → α) :
    (⨆ n, (clippedDuration rule tape n : ENNReal)) = (stopTime rule tape : ENNReal) := by
  by_cases H : ∃ k, (rule (tapePrefix tape k)).isSome
  · have E : stopTime rule tape = (Nat.find H : ℕ∞) := by rw [stopTime,dif_pos H]
    rw [E,ENat.toENNReal_coe]
    apply le_antisymm
    · apply iSup_le
      intro n
      have hh := (clipped_eq_min rule tape n).le.trans (min_le_left _ _)
      rw [E] at hh
      exact_mod_cast hh
    · have hh := clipped_eq_min rule tape (Nat.find H)
      rw [E,min_self] at hh
      have J : clippedDuration rule tape (Nat.find H) = Nat.find H := by exact_mod_cast hh
      rw [← J]
      exact le_iSup (fun n => (clippedDuration rule tape n : ENNReal)) _
  · have E : stopTime rule tape = ⊤ := by rw [stopTime,dif_neg H]
    have J (n : ℕ) : clippedDuration rule tape n = n := by
      unfold clippedDuration
      split
      next h => exact (H ⟨Nat.find h,(Nat.find_spec h).2⟩).elim
      next h => rfl
    simp_rw [J,E,ENNReal.iSup_natCast,ENat.toENNReal_top]

theorem sprt_stop_meas (I : Instance N q) (i : Fin N) (p : ℝ) :
    Measurable fun tape => (stopTime (sprtRule I i p) tape : ENNReal) := by
  obtain ⟨a,_⟩ := (I.P i true).support_nonempty
  simp_rw [← clipped_ennreal_sup (sprtRule I i p)]
  exact Measurable.iSup fun n => clipped_nat_meas a (sprtRule I i p) n

theorem iid_stop_expectation (I : Instance N q) (i : Fin N) (x : Bool)
    (p : ℝ) (hp : 0 < p) (hP : p ≤ 1) :
    (∫⁻ tape, (stopTime (sprtRule I i p) tape : ENNReal) ∂iidLaw I i x) ≤
      ENNReal.ofReal ((Real.log (1/p) + (maxIncrement I i + ∑ b : Bool, |logOdds I i b []|)) / D I i x) := by
  obtain ⟨a,_⟩ := (I.P i x).support_nonempty
  let rule := sprtRule I i p
  let μ := iidLaw I i x
  have monot : Monotone (fun n tape => (clippedDuration rule tape n : ENNReal)) := by
    intro m n h tape
    have H : (clippedDuration rule tape m : ℕ∞) ≤ (clippedDuration rule tape n : ℕ∞) := by
      rw [clipped_eq_min,clipped_eq_min]
      exact min_le_min le_rfl (by exact_mod_cast h)
    change (clippedDuration rule tape m : ENNReal) ≤ (clippedDuration rule tape n : ENNReal)
    exact_mod_cast H
  have hm := clipped_nat_meas a rule
  change (∫⁻ tape, (stopTime rule tape : ENNReal) ∂μ) ≤ _
  simp_rw [← clipped_ennreal_sup rule]
  rw [lintegral_iSup hm monot]
  apply iSup_le
  intro n
  have int : Integrable (fun tape => (clippedDuration rule tape n : ℝ)) μ := by
    apply (integrable_const (n:ℝ)).mono' (clipped_real_meas a rule n).aestronglyMeasurable
    apply Eventually.of_forall
    intro tape
    change ‖(clippedDuration rule tape n : ℝ)‖ ≤ (n:ℝ)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact
      (show (clippedDuration rule tape n : ℝ) ≤ n by exact_mod_cast clipped_le rule tape n)
  simp_rw [← ENNReal.ofReal_natCast]
  rw [← ofReal_integral_eq_lintegral_ofReal int
      (Eventually.of_forall fun _ => Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (iid_clipped_real_cost I i x p hp hP n)

theorem iid_never_stop_zero (I : Instance N q) (i : Fin N) (x : Bool)
    (p : ℝ) (hp : 0 < p) (hP : p ≤ 1) :
    iidLaw I i x {tape | stopTime (sprtRule I i p) tape = ⊤} = 0 := by
  have h := iid_stop_expectation I i x p hp hP
  simpa only [ENat.toENNReal_eq_top] using
    measure_eq_top_of_lintegral_ne_top (sprt_stop_meas I i p).aemeasurable
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)

end TruncatedControllerPK
end CausalFailureRank
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
namespace CausalFailureRank
namespace TruncatedControllerPK

def FirstStopWitness {α : Type} (rule : List α → Option Bool) (tape : ℕ → α) (n : ℕ) (x : Bool) : Prop :=
  rule (tapePrefix tape n) = some x ∧ ∀ j < n, rule (tapePrefix tape j) = none

def StopWords {α : Type} (rule : List α → Option Bool) :=
  {ys : List α // ∃ (tape : ℕ → α) (x : Bool),
    tapePrefix tape ys.length = ys ∧ FirstStopWitness rule tape ys.length x}

noncomputable def StopWords.rep {α : Type} {rule : List α → Option Bool}
    (ys : StopWords rule) : ℕ → α :=
  Classical.choose ys.property

noncomputable def StopWords.winner {α : Type} {rule : List α → Option Bool}
    (ys : StopWords rule) : Bool :=
  Classical.choose (Classical.choose_spec ys.property)

theorem StopWords.rep_spec {α : Type} {rule : List α → Option Bool}
    (ys : StopWords rule) :
    tapePrefix ys.rep ys.val.length = ys.val ∧ FirstStopWitness rule ys.rep ys.val.length ys.winner :=
  Classical.choose_spec (Classical.choose_spec ys.property)

theorem stopWitness_same_time {α : Type} (rule : List α → Option Bool) (tape : ℕ → α)
    {m n : ℕ} {a b : Bool} (h : FirstStopWitness rule tape m a) (h' : FirstStopWitness rule tape n b) :
    m = n := by
  apply le_antisymm
  · by_contra hb
    have H := h.2 n (Nat.lt_of_not_ge hb)
    rw [h'.1] at H
    contradiction
  · by_contra hb
    have H := h'.2 m (Nat.lt_of_not_ge hb)
    rw [h.1] at H
    contradiction

theorem words_fiber_pairwise {α : Type} (rule : List α → Option Bool) :
    Pairwise (fun a b : StopWords rule => Disjoint (prefixFiber a.rep a.val.length)
      (prefixFiber b.rep b.val.length)) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  intro tape ha hb
  have E : tapePrefix tape a.val.length = a.val := ha.trans a.rep_spec.1
  have E' : tapePrefix tape b.val.length = b.val := hb.trans b.rep_spec.1
  have HA : FirstStopWitness rule tape a.val.length a.winner := by
    refine ⟨?_,fun j hj => ?_⟩
    · change rule (tapePrefix tape a.val.length) = some a.winner
      rw [show tapePrefix tape a.val.length = tapePrefix a.rep a.val.length from ha]
      exact a.rep_spec.2.1
    · rw [identicalPrefix_before tape a.rep j a.val.length hj.le ha]
      exact a.rep_spec.2.2 j hj
  have HB : FirstStopWitness rule tape b.val.length b.winner := by
    refine ⟨?_,fun j hj => ?_⟩
    · change rule (tapePrefix tape b.val.length) = some b.winner
      rw [show tapePrefix tape b.val.length = tapePrefix b.rep b.val.length from hb]
      exact b.rep_spec.2.1
    · rw [identicalPrefix_before tape b.rep j b.val.length hj.le hb]
      exact b.rep_spec.2.2 j hj
  have H := stopWitness_same_time rule tape HA HB
  exact hab (Subtype.ext (E.symm.trans ((congrArg (tapePrefix tape) H).trans E')))

theorem leaf_of_finite_stop {α : Type} (rule : List α → Option Bool) (tape : ℕ → α)
    (hs : stopTime rule tape ≠ ⊤) :
    ∃ ys : StopWords rule, tape ∈ prefixFiber ys.rep ys.val.length := by
  have H : ∃ k, (rule (tapePrefix tape k)).isSome := by
    by_contra hn
    exact hs (by rw [stopTime,dif_neg hn])
  let n := Nat.find H
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp (Nat.find_spec H)
  have he : (tapePrefix tape n).length = n := by simp [tapePrefix]
  have hw : FirstStopWitness rule tape n x := by
    refine ⟨hx,fun j hj => ?_⟩
    exact not_not.mp (Option.isSome_iff_ne_none.not.mp (Nat.find_min H hj))
  have e : ∃ (t : ℕ → α) (b : Bool), tapePrefix t (tapePrefix tape n).length = tapePrefix tape n ∧
      FirstStopWitness rule t (tapePrefix tape n).length b := ⟨tape,x,by rw [he]; exact ⟨rfl,hw⟩⟩
  let ys : StopWords rule := ⟨_,e⟩
  refine ⟨ys,?_⟩
  change tapePrefix tape (tapePrefix tape n).length = tapePrefix ys.rep ys.val.length
  rw [ys.rep_spec.1,he]
end TruncatedControllerPK
end CausalFailureRank
end

section
open MeasureTheory Set Function
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
namespace CausalFailureRank
namespace TruncatedControllerPK
variable {N q : ℕ}

theorem stage_never_stop_zero (I : Instance N q) (i : Fin N) (p : ℝ) (hp : 0 < p) (hP : p ≤ 1) :
    stageLaw I i {w | stopTime (sprtRule I i p) w.2 = ⊤} = 0 := by
  let S : Set (ℕ → I.α i) := {w | stopTime (sprtRule I i p) w = ⊤}
  have SM : MeasurableSet S := by
    change MeasurableSet {w | stopTime (sprtRule I i p) w = ⊤}
    simp_rw [← ENat.toENNReal_eq_top]
    exact (sprt_stop_meas I i p) (measurableSet_singleton _)
  have E : {w | stopTime (sprtRule I i p) w.2 = ⊤} = (Set.univ : Set Bool) ×ˢ S := by
    ext w
    simp [S]
  rw [E,stageLaw,Measure.add_apply]
  simp [Measure.smul_apply,Measure.prod_prod,S,iid_never_stop_zero I i _ p hp hP]

theorem stage_atom_mass_split (I : Instance N q) (i : Fin N) (S : Set (ℕ → I.α i))
    (hS : MeasurableSet S) :
    stageLaw I i ((Set.univ : Set Bool) ×ˢ S) =
      stageLaw I i (({true} : Set Bool) ×ˢ S) + stageLaw I i (({false} : Set Bool) ×ˢ S) := by
  have E : ((Set.univ : Set Bool) ×ˢ S) = (({true} : Set Bool) ×ˢ S) ∪ (({false} : Set Bool) ×ˢ S) := by
    ext w
    rcases w with ⟨b,w⟩
    cases b <;> simp
  rw [E]
  apply measure_union
  · exact Set.disjoint_left.mpr (fun w h h' => by
      have A : w.1 = true := h.1
      have B : w.1 = false := h'.1
      simp [A] at B)
  · exact (measurableSet_singleton _).prod hS

theorem sprt_bayes_error (I : Instance N q) (i : Fin N) (p : ℝ) (hp : 0 < p) (hP : p ≤ 1) :
    stageLaw I i {w | decisionOf (sprtRule I i p) w.2 ≠ some w.1} ≤ ENNReal.ofReal p := by
  let rule := sprtRule I i p
  letI : Countable (StopWords rule) := by unfold StopWords; infer_instance
  let μ := stageLaw I i
  let A (ys : StopWords rule) := (Set.univ : Set Bool) ×ˢ prefixFiber ys.rep ys.val.length
  let B (ys : StopWords rule) := ({!ys.winner} : Set Bool) ×ˢ prefixFiber ys.rep ys.val.length
  let S : Set (Bool × (ℕ → I.α i)) := {w | stopTime rule w.2 = ⊤}
  have hA (ys : StopWords rule) : MeasurableSet (A ys) :=
    MeasurableSet.univ.prod (prefixFiber_meas ys.rep ys.val.length)
  have hB (ys : StopWords rule) : MeasurableSet (B ys) :=
    (measurableSet_singleton _).prod (prefixFiber_meas ys.rep ys.val.length)
  have dA : Pairwise (Disjoint on A) := by
    intro a b hab
    exact Set.disjoint_left.mpr (fun w ha hb => Set.disjoint_left.mp (words_fiber_pairwise rule hab) ha.2 hb.2)
  have dB : Pairwise (Disjoint on B) := by
    intro a b hab
    exact Set.disjoint_left.mpr (fun w ha hb => Set.disjoint_left.mp (words_fiber_pairwise rule hab) ha.2 hb.2)
  have C : {w | decisionOf rule w.2 ≠ some w.1} ⊆ S ∪ ⋃ ys, B ys := by
    intro w h
    by_cases ht : stopTime rule w.2 = ⊤
    · exact Or.inl ht
    · obtain ⟨ys,hys⟩ := leaf_of_finite_stop rule w.2 ht
      have E := first_stop_prefix_decision rule ys.rep w.2 ys.val.length ys.winner
        ys.rep_spec.2.1 ys.rep_spec.2.2 hys
      have N : w.1 ≠ ys.winner := by intro he; exact h (E.trans (congrArg some he).symm)
      have J : w.1 = !ys.winner := by
        revert N
        cases hw : w.1 <;> cases hx : ys.winner <;> decide
      exact Or.inr (mem_iUnion.mpr ⟨ys,⟨J,hys⟩⟩)
  have W (ys : StopWords rule) : μ (B ys) ≤ ENNReal.ofReal p * μ (A ys) := by
    change μ (B ys) ≤ ENNReal.ofReal p * μ ((Set.univ : Set Bool) ×ˢ prefixFiber ys.rep ys.val.length)
    rw [stage_atom_mass_split I i _ (prefixFiber_meas ys.rep ys.val.length)]
    exact sprt_wrong_atom_le I i p hp.le ys.rep ys.val.length ys.winner ys.rep_spec.2.1
  refine (measure_mono C).trans ((measure_union_le _ _).trans ?_)
  rw [stage_never_stop_zero I i p hp hP,zero_add,measure_iUnion dB hB]
  calc
    _ ≤ ∑' ys, ENNReal.ofReal p * μ (A ys) := ENNReal.tsum_le_tsum W
    _ = ENNReal.ofReal p * μ (⋃ ys, A ys) := by rw [measure_iUnion dA hA,ENNReal.tsum_mul_left]
    _ ≤ _ := by
      have H : μ (⋃ ys, A ys) ≤ 1 := (measure_mono (subset_univ _)).trans (by simp [μ])
      simpa only [mul_one] using mul_le_mul_right H (ENNReal.ofReal p)

end TruncatedControllerPK
end CausalFailureRank
end

section
open MeasureTheory CausalFailureRank
open scoped ENNReal BigOperators
set_option autoImplicit false
variable {N q : ℕ}
theorem reference_sprt_verified (I : Instance N q) (i : Fin N) :
    ∃ K : ℝ, ∀ p : ℝ, 0 < p → p ≤ 1 →
      stageLaw I i {x | decisionOf (sprtRule I i p) x.2 ≠ some x.1} ≤ ENNReal.ofReal p ∧
      ∀ x : Bool,
        ∫⁻ tape, ENNReal.ofReal (I.c i) * ((stopTime (sprtRule I i p) tape : ℕ∞) : ENNReal)
            ∂(iidLaw I i x) ≤
          ENNReal.ofReal (I.c i / D I i x * (Real.log (1 / p) + K)) := by
  let K := maxIncrement I i + ∑ b : Bool, |logOdds I i b []|
  refine ⟨K,fun p hp hP => ⟨sprt_bayes_error I i p hp hP,?_⟩⟩
  intro x
  rw [lintegral_const_mul _ (sprt_stop_meas I i p)]
  refine (mul_le_mul_right (iid_stop_expectation I i x p hp hP) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (I.c_pos i).le]
  congr 1
  ring
end

end

section

open MeasureTheory Set
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace TruncatedControllerPK
variable {N q : ℕ}

theorem native_obs_suffix (I : Instance N q) (κ : Contract) (caps : Caps N)
    (π : History I → Action N q) (st : State I) (ω ω' : Sample I)
    (he : ∀ i : Fin N, st.stage ≤ i.val → ω i = ω' i) :
    obsBillFrom I κ caps π st ω = obsBillFrom I κ caps π st ω' := by
  simp only [obsBillFrom,native_run_tape_suffix I κ caps π st ω ω' _ he]

noncomputable def refCutCostBound {I : Instance N q} (g b : ℝ≥0∞) : RefCut I → ℝ≥0∞
  | .good _ => g
  | .bad _ _ => b
  | .stuck | .abort => 0

theorem refCut_bad_selection (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q)) (i : Fin N)
    (R : Finset (Fin q)) (r : ℝ) (st : State I)
    (a : Bool × (ℕ → I.α i)) (j : Fin q) (t : State I)
    (he : referenceCut I sel i R r st a = .bad j t) :
    db I i R ≠ 0 ∧ sel i R = some j := by
  unfold referenceCut at he
  split at he
  · contradiction
  · split at he
    · contradiction
    · split at he
      · contradiction
      · rename_i hdb
        split at he
        · contradiction
        · rename_i j' hj
          cases he
          exact ⟨hdb,hj⟩

theorem ref_localize_observation (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q)) (hsel : IsBadChildSelection I sel)
    (i₀ : ℕ) (R₀ : Finset (Fin q)) (r₀ : ℝ)
    (st : State I) (i : Fin N) (R : Finset (Fin q)) (r : ℝ)
    (h : RefGoodEntry st (initMemory i₀ R₀ r₀) i.val R r) (g b : ℝ≥0∞)
    (good : let π := refAction I sel none i₀ R₀ r₀; ∀ s,
      RefGoodEntry s (initMemory i₀ R₀ r₀) (i.val+1) R (goodChildRisk I i R r) →
      (∫⁻ ω, obsBillFrom I .currentPay (noCaps N) π s ω ∂(tapeLaw I)) ≤ g)
    (bad : let π := refAction I sel none i₀ R₀ r₀; ∀ j ∈ I.S i ∩ R, db I i R ≠ 0 → sel i R = some j → ∀ s,
      RefGoodEntry s (initMemory i₀ R₀ r₀) (i.val+1) (R.erase j) (badChildRisk I i R r) →
      (∫⁻ ω, obsBillFrom I .currentPay (noCaps N) π s ω ∂(tapeLaw I)) ≤ b) :
    (∫⁻ ω, obsBillFrom I .currentPay (noCaps N) (refAction I sel none i₀ R₀ r₀) st ω ∂(tapeLaw I)) ≤
      ∫⁻ a, refTestBill I i R r a + refCutCostBound g b (referenceCut I sel i R r st a)
        ∂(stageLaw I i) := by
  let π := refAction I sel none i₀ R₀ r₀
  let cut := referenceCut I sel i R r st
  let cost := obsBillFrom I .currentPay (noCaps N) π
  let cont (c : RefCut I) : Sample I → ℝ≥0∞ :=
    if c ∈ range cut then refCutObsBill I π c else fun _ => 0
  have H (a : Bool × (ℕ → I.α i)) :
      match cut a with
      | .stuck | .abort => True
      | .good t => RefGoodEntry t (initMemory i₀ R₀ r₀) (i.val+1) R (goodChildRisk I i R r)
      | .bad j t => j ∈ I.S i ∩ R ∧
          RefGoodEntry t (initMemory i₀ R₀ r₀) (i.val+1) (R.erase j) (badChildRisk I i R r) := by
    have H := referenceCut_sound I sel hsel i₀ R₀ r₀ st i R r h (referenceFillStage i a)
    dsimp only at H
    have E : referenceCut I sel i R r st (referenceFillStage i a i) = cut a := by simp [cut]
    rw [E] at H
    cases e : cut a with
    | stuck => trivial
    | abort => trivial
    | good t => rw [e] at H; exact H.1
    | bad j t => rw [e] at H; exact ⟨H.1,H.2.2.1⟩
  have hM (t : State I) : Measurable (cost t) :=
    measurable_native_obsBill I .currentPay (noCaps N) id measurable_id (fun _ => π)
      (fun _ => measurable_const) t
  unfold tapeLaw
  refine lintegral_oneCoordinate_continuation_upper (stageLaw I) i
    (cost st) (refTestBill I i R r) (fun a => refCutCostBound g b (cut a)) cut cont
    (hM st) ?_ ?_ ?_ ?_
  · intro j
    unfold cont
    split
    · cases j
      · exact measurable_const
      · exact measurable_const
      · exact hM _
      · exact hM _
    · exact measurable_const
  · intro c ω ω' hω
    unfold cont
    split
    next hc =>
      obtain ⟨a,ha⟩ := hc
      have hh := H a
      rw [ha] at hh
      cases c with
      | stuck => rfl
      | abort => rfl
      | good t =>
        have hs := hh.stage
        apply native_obs_suffix
        intro j hj
        exact hω j (by intro e; subst j; omega)
      | bad _ t =>
        have hs := hh.2.stage
        apply native_obs_suffix
        intro j hj
        exact hω j (by intro e; subst j; omega)
    next _ => rfl
  · intro ω
    unfold cont
    rw [if_pos ⟨ω i,rfl⟩]
    exact reference_observation_cut I sel hsel i₀ R₀ r₀ st i R r h ω
  · intro a
    unfold cont
    rw [if_pos ⟨a,rfl⟩]
    have hh := H a
    cases e : cut a with
    | stuck => simp [refCutObsBill,refCutCostBound]
    | abort => simp [refCutObsBill,refCutCostBound]
    | good t => rw [e] at hh; exact good t hh
    | bad j t =>
      rw [e] at hh
      have Hs := refCut_bad_selection I sel i R r st a j t e
      exact bad j hh.1 Hs.1 Hs.2 t hh.2

theorem ref_observation_stage_recurrence (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q)) (hsel : IsBadChildSelection I sel)
    (i₀ : ℕ) (R₀ : Finset (Fin q)) (r₀ : ℝ)
    (st : State I) (i : Fin N) (R : Finset (Fin q)) (r : ℝ)
    (h : RefGoodEntry st (initMemory i₀ R₀ r₀) i.val R r)
    (hr : 0 < r) (hr' : r ≤ 1/4) (hrank : rank I i.val R ≠ ⊤)
    (g b : ℝ≥0∞)
    (good : let π := refAction I sel none i₀ R₀ r₀; ∀ s,
      RefGoodEntry s (initMemory i₀ R₀ r₀) (i.val+1) R (goodChildRisk I i R r) →
      (∫⁻ ω, obsBillFrom I .currentPay (noCaps N) π s ω ∂(tapeLaw I)) ≤ g)
    (bad : let π := refAction I sel none i₀ R₀ r₀; ∀ j ∈ I.S i ∩ R, db I i R ≠ 0 → sel i R = some j → ∀ s,
      RefGoodEntry s (initMemory i₀ R₀ r₀) (i.val+1) (R.erase j) (badChildRisk I i R r) →
      (∫⁻ ω, obsBillFrom I .currentPay (noCaps N) π s ω ∂(tapeLaw I)) ≤ b) :
    (∫⁻ ω, obsBillFrom I .currentPay (noCaps N) (refAction I sel none i₀ R₀ r₀) st ω ∂(tapeLaw I)) ≤
      (∫⁻ a, refTestBill I i R r a ∂(stageLaw I i)) + g +
        b * ENNReal.ofReal (target I i R r) := by
  let p := target I i R r
  let rule := controllerTest I i R r
  let err : Set (Bool × (ℕ → I.α i)) := {a | decisionOf rule a.2 ≠ some a.1}
  have rule_eq : rule = sprtRule I i p := by
    funext l
    exact if_neg hrank
  obtain ⟨hp,hp'⟩ := target_pos_le_quarter I i R r hr hr'
  obtain ⟨K,hK⟩ := reference_sprt_verified I i
  have H := hK p hp (hp'.trans (by norm_num))
  have hErr : (stageLaw I i) err ≤ ENNReal.ofReal p := by
    change (stageLaw I i) {a | decisionOf rule a.2 ≠ some a.1} ≤ _
    rw [rule_eq]
    exact H.1
  have hMeas : MeasurableSet err := measurableSet_stage_error I i rule
  have hTest : Measurable (refTestBill I i R r) := by
    change Measurable (fun a : Bool × (ℕ → I.α i) =>
      ENNReal.ofReal (I.c i) * (stopTime rule a.2 : ℝ≥0∞))
    rw [rule_eq]
    exact measurable_const.mul ((sprt_stop_meas I i p).comp measurable_snd)
  apply (ref_localize_observation I sel hsel i₀ R₀ r₀ st i R r h g b good bad).trans
  calc
    _ ≤ ∫⁻ a, refTestBill I i R r a + (g + err.indicator (fun _ => b) a) ∂(stageLaw I i) := by
      apply lintegral_mono
      intro a
      apply add_le_add (le_refl _)
      change refCutCostBound g b (referenceCut I sel i R r st a) ≤ g + err.indicator (fun _ => b) a
      cases he : localChoice rule a.2 with
      | none =>
        have H : localChoice (controllerTest I i R r) a.2 = none := he
        rw [referenceCut,H]
        exact zero_le
      | some nb =>
        obtain ⟨n,x⟩ := nb
        have E : decisionOf rule a.2 = some x := by rw [← localChoice_snd,he]; rfl
        have H : localChoice (controllerTest I i R r) a.2 = some (n,x) := he
        rw [referenceCut,H]
        dsimp only
        by_cases hx : x = a.1
        · have hnot : a ∉ err := by simp [err,E,hx]
          simp [hx,refCutCostBound,indicator_of_notMem hnot]
        · have he' : a ∈ err := by simp [err,E,hx]
          rw [if_neg hx,indicator_of_mem he']
          split
          · exact zero_le
          · cases sel i R <;> dsimp only [refCutCostBound] <;> first | exact zero_le | exact le_add_of_nonneg_left zero_le
    _ = (∫⁻ a, refTestBill I i R r a ∂(stageLaw I i)) + (g + b*(stageLaw I i) err) := by
      rw [lintegral_add_left hTest,lintegral_add_left measurable_const,lintegral_const,measure_univ,
        mul_one,lintegral_indicator_const hMeas]
    _ ≤ _ := by
      rw [← add_assoc]
      exact add_le_add (le_refl _) (mul_le_mul_right hErr _)

end TruncatedControllerPK
end CausalFailureRank

end

section

open MeasureTheory Set
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace TruncatedControllerPK
variable {N q : ℕ}

theorem causal_D_pos (I : Instance N q) (i : Fin N) (x : Bool) : 0 < D I i x := by
  obtain ⟨hl,hd⟩ := dLow_pos_le_dmin I i
  exact (hl.trans_le hd).trans_le (by cases x; exact min_le_left _ _; exact min_le_right _ _)

theorem causal_A_pos (I : Instance N q) (i : Fin N) : 0 < A I i := by
  unfold A
  exact mul_pos (I.c_pos i) (add_pos (div_pos (I.prior_pos i) (causal_D_pos I i true))
    (div_pos (sub_pos.mpr (I.prior_lt_one i)) (causal_D_pos I i false)))

theorem stageLaw_integral_snd (I : Instance N q) (i : Fin N) (f : (ℕ → I.α i) → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ a, f a.2 ∂(stageLaw I i)) =
      ENNReal.ofReal (I.prior i) * (∫⁻ tape, f tape ∂(iidLaw I i true)) +
      ENNReal.ofReal (1-I.prior i) * (∫⁻ tape, f tape ∂(iidLaw I i false)) := by
  have B (b : Bool) : (∫⁻ a : Bool × (ℕ → I.α i), f a.2 ∂((Measure.dirac b).prod (iidLaw I i b))) =
      ∫⁻ tape, f tape ∂(iidLaw I i b) := by
    rw [lintegral_prod (fun a : Bool × (ℕ → I.α i) => f a.2) (hf.comp measurable_snd).aemeasurable]
    simp
  simp only [stageLaw,lintegral_add_measure,lintegral_smul_measure,smul_eq_mul,B]

theorem reference_local_cost_bound (I : Instance N q) (i : Fin N) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p : ℝ, 0 < p → p ≤ 1 →
      (∫⁻ a, ENNReal.ofReal (I.c i) * (stopTime (sprtRule I i p) a.2 : ℝ≥0∞) ∂(stageLaw I i)) ≤
        ENNReal.ofReal (A I i * (Real.log (1/p) + K)) := by
  obtain ⟨K,hK⟩ := reference_sprt_verified I i
  refine ⟨max K 0,le_max_right _ _,?_⟩
  intro p hp hp'
  let L := Real.log (1/p) + max K 0
  have hL : 0 ≤ L := by
    have H := Real.log_nonneg ((le_div_iff₀ hp).mpr (by simpa using hp'))
    exact add_nonneg H (le_max_right _ _)
  let f (t : ℕ → I.α i) := ENNReal.ofReal (I.c i) * (stopTime (sprtRule I i p) t : ℝ≥0∞)
  have HI (x : Bool) : (∫⁻ t, f t ∂(iidLaw I i x)) ≤ ENNReal.ofReal (I.c i / D I i x * L) := by
    refine ((hK p hp hp').2 x).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left (add_le_add (le_refl _) (le_max_left _ _))
      (div_nonneg (I.c_pos i).le (causal_D_pos I i x).le)
  change (∫⁻ a, f a.2 ∂(stageLaw I i)) ≤ ENNReal.ofReal (A I i * L)
  rw [stageLaw_integral_snd I i f (measurable_const.mul (sprt_stop_meas I i p))]
  refine (add_le_add (mul_le_mul_right (HI true) _) (mul_le_mul_right (HI false) _)).trans_eq ?_
  have hA := I.prior_pos i
  have hB := sub_pos.mpr (I.prior_lt_one i)
  rw [← ENNReal.ofReal_mul hA.le,← ENNReal.ofReal_mul hB.le,
    ← ENNReal.ofReal_add
      (mul_nonneg hA.le (mul_nonneg (div_nonneg (I.c_pos i).le (causal_D_pos I i true).le) hL))
      (mul_nonneg hB.le (mul_nonneg (div_nonneg (I.c_pos i).le (causal_D_pos I i false).le) hL))]
  congr 1
  unfold A
  ring

end TruncatedControllerPK
end CausalFailureRank

end

section

open MeasureTheory Set
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace TruncatedControllerPK
variable {N q : ℕ}

noncomputable def truncOverflow (I : Instance N q) (δ : ℝ) (Q : Fin N → ℕ) (i : Fin N) :
    Set (Sample I) :=
  {ω | ((Q i : ℕ) : ℕ∞) < stopTime (sprtRule I i (δ / CN N)) (ω i).2}

theorem trunc_stage_overflow_probability (I : Instance N q) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (Mbar Lbar : Fin N → ℕ) (hML : ∀ i, Mbound I i ≤ Mbar i ∧ Lbound I i ≤ Lbar i)
    (i : Fin N) :
    tapeLaw I (truncOverflow I δ (Qhat I δ Mbar Lbar) i) ≤ ENNReal.ofReal (δ/(2*N)) := by
  let Q := Qhat I δ Mbar Lbar
  let D : Set (ℕ → I.α i) := {t | (Q i : ℕ∞) < stopTime (sprtRule I i (δ / CN N)) t}
  let E : Set (Bool × (ℕ → I.α i)) := Prod.snd ⁻¹' D
  have PD : tapeLaw I (truncOverflow I δ Q i) = stageLaw I i E := by
    have H : truncOverflow I δ Q i = ({i} : Set (Fin N)).pi (fun j =>
        {a | (Q j : ℕ∞) < stopTime (sprtRule I j (δ / CN N)) a.2}) := by
      ext ω
      simp [truncOverflow]
    rw [H,tapeLaw,show ({i} : Set (Fin N)) = ↑({i} : Finset (Fin N)) from by simp,Measure.pi_pi_finset]
    simp [E,D,Set.preimage]
  have hD : MeasurableSet D := by
    change MeasurableSet {t | (Q i : ℕ∞) < stopTime (sprtRule I i (δ / CN N)) t}
    simp_rw [← ENat.toENNReal_lt]
    exact measurableSet_lt measurable_const (sprt_stop_meas I i _)
  have Hd (x : Bool) : iidLaw I i x D ≤ ENNReal.ofReal (δ/(2*N)) := by
    have hQ := exact_eq24 I δ hδ Mbar Lbar (fun j => (hML j).1) (fun j => (hML j).2) i
    refine (measure_mono (fun t ht => ?_)).trans (exact_eq23 I i x δ hδ hδ' _ le_rfl)
    change (↑(Qanalytic I δ i) : ℕ∞) < stopTime (sprtRule I i (δ / CN N)) t
    change (↑(Qhat I δ Mbar Lbar i) : ℕ∞) < stopTime (sprtRule I i (δ / CN N)) t at ht
    exact lt_of_le_of_lt (ENat.natCast_le_natCast.mpr hQ) ht
  have E' : stageLaw I i E =
      ENNReal.ofReal (I.prior i) * iidLaw I i true D +
      ENNReal.ofReal (1-I.prior i) * iidLaw I i false D := by
    let f : (ℕ → I.α i) → ℝ≥0∞ := D.indicator (fun _ => 1)
    have H := stageLaw_integral_snd I i f (measurable_const.indicator hD)
    have hE : MeasurableSet E := measurable_snd hD
    have HF : (fun a : Bool × (ℕ → I.α i) => f a.2) = E.indicator (fun _ => 1) := by
      funext a
      by_cases hh : a.2 ∈ D <;> simp [E, f, hh, Set.indicator]
    rw [HF] at H
    simpa only [f,lintegral_indicator_const hD,lintegral_indicator_const hE,one_mul] using H
  rw [PD,E']
  let c := ENNReal.ofReal (δ/(2*N))
  refine (add_le_add (mul_le_mul_right (Hd true) _) (mul_le_mul_right (Hd false) _)).trans_eq ?_
  change ENNReal.ofReal (I.prior i) * c + ENNReal.ofReal (1-I.prior i) * c = c
  rw [← add_mul,← ENNReal.ofReal_add (I.prior_pos i).le (sub_nonneg.mpr (I.prior_lt_one i).le)]
  simp

theorem trunc_overflow_probability (I : Instance N q) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (Mbar Lbar : Fin N → ℕ) (hML : ∀ i, Mbound I i ≤ Mbar i ∧ Lbound I i ≤ Lbar i) :
    tapeLaw I (⋃ i, truncOverflow I δ (Qhat I δ Mbar Lbar) i) ≤ ENNReal.ofReal (δ/2) := by
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum (trunc_stage_overflow_probability I δ hδ hδ' Mbar Lbar hML)).trans ?_)
  rw [tsum_fintype]
  by_cases hn : N = 0
  · subst N
    simp
  · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    apply ENNReal.ofReal_le_ofReal
    have hN : (N : ℝ) ≠ 0 := by exact_mod_cast hn
    field_simp
    <;> first | rfl | ring

end TruncatedControllerPK
end CausalFailureRank
end

section

open MeasureTheory Set
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace TruncatedControllerPK
variable {N q : ℕ}

theorem trunc_choice_of_bounded {α : Type} (rule : List α → Option Bool) (t : ℕ → α)
    (Q : ℕ) (h : stopTime rule t ≤ (Q : ℕ∞)) :
    ∃ n b, n ≤ Q ∧ localChoice rule t = some (n,b) := by
  classical
  by_cases e : ∃ n, (rule (tapePrefix t n)).isSome
  · have H := Nat.find_spec e
    unfold stopTime at h
    rw [dif_pos e] at h
    cases hb : rule (tapePrefix t (Nat.find e)) with
    | none => simp [hb] at H
    | some z =>
      exact ⟨Nat.find e,z,ENat.natCast_le_natCast.mp h,by simp [localChoice,e,hb]⟩
  · have h' : (⊤ : ℕ∞) ≤ (Q : ℕ∞) := by simpa [stopTime,e] using h
    simpa using h'

theorem trunc_lower_risk_next {δ child r : ℝ} {i : ℕ} (h : δ / 2^(i+1) ≤ r)
    (hc : r/2 ≤ child) : δ / 2^(i+1+1) ≤ child := by
  rw [pow_succ,← div_div]
  exact (div_le_div_of_nonneg_right h (by norm_num)).trans hc

theorem trunc_success_no_overflow (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q)) (hs : IsBadChildSelection I sel)
    (δ : ℝ) (hd : 0 < δ) (Q : Fin N → ℕ) (caps : Caps N)
    (hQ : ∀ i, (Q i : ℕ∞) ≤ caps.Q i)
    (i₀ : ℕ) (R₀ : Finset (Fin q)) (r₀ : ℝ)
    (k : ℕ) (hk : k ≤ N) (st : State I) (R : Finset (Fin q)) (r : ℝ)
    (h : RefGoodEntry st (initMemory i₀ R₀ r₀) k R r)
    (hr : δ / 2^(k+1) ≤ r) (hr' : r ≤ 1/4)
    (hH : ((st.calls + remainingWithReviews I Q k R : ℕ) : ℕ∞) ≤ caps.H)
    (ω : Sample I) (hω : ∀ j, ω ∉ truncOverflow I δ Q j) :
    SuccessFrom I .currentPay (noCaps N) (refAction I sel none i₀ R₀ r₀) st ω →
    SuccessFrom I .currentPay caps (refAction I sel (some Q) i₀ R₀ r₀) st ω := by
  intro hS
  let a := refAction I sel (some Q) i₀ R₀ r₀
  let b := refAction I sel none i₀ R₀ r₀
  by_cases hl : k < N
  · let i : Fin N := ⟨k,hl⟩
    let rule := controllerTest I i R r
    have hrp : 0 < r := (div_pos hd (by positivity)).trans_le hr
    have HC : ∃ n z, n ≤ Q i ∧ localChoice rule (ω i).2 = some (n,z) := by
      by_cases hI : rank I k R = ⊤
      · have E : rule = fun _ => some false := by funext l; exact if_pos hI
        exact ⟨0,false,Nat.zero_le _,by rw [E]; exact localChoice_some_always_false _⟩
      · have Ht := trunc_entry_target I i R δ r hd hr' hr hI
        have hωi : stopTime (sprtRule I i (δ / CN N)) (ω i).2 ≤ (Q i : ℕ∞) := le_of_not_gt (hω i)
        have E : rule = sprtRule I i (target I i R r) := by funext l; exact if_neg hI
        rw [E]
        exact trunc_choice_of_bounded _ _ _ ((trunc_sprt_stop_mono I i _ Ht).trans hωi)
    obtain ⟨n,z,hn,hc⟩ := HC
    let ys := tapePrefix (ω i).2 n
    let u := reviewedState st i ys
    obtain ⟨hz,hpre⟩ := localChoice_some rule (ω i).2 n z hc
    have hn' : ys.length = n := by simp [ys,tapePrefix]
    have hspace := trunc_budget_local I Q i R caps st.calls n hn hH
    have HA : runFrom I .currentPay caps a st ω n = u :=
      trunc_review_run I sel Q caps hQ i₀ R₀ r₀ st i R r h hH ω n hn hpre
    have HB : runFrom I .currentPay (noCaps N) b st ω n = u :=
      ref_review_run I sel i₀ R₀ r₀ st i R r h ω n hpre
    have he : a u.history = b u.history := by
      have E := trunc_review_action I sel Q i₀ R₀ r₀ st i R r h ys
      have F := refAction_on_reviewedState I sel i₀ R₀ r₀ st i R r h ys
      change controllerTest I i R r ys = some z at hz
      rw [hz] at E F
      exact E.trans F.symm
    have hab : ((st.calls+ys.length+I.normalCalls i : ℕ) : ℕ∞) ≤ caps.H := by
      rw [hn']
      exact blind_normal_fits I i R caps (st.calls+n) hspace
    have PA := reviewed_write_step_capped I sel i₀ R₀ r₀ st i R r h ys ω z caps hab hz
    have PB := reviewed_write_step I sel i₀ R₀ r₀ st i R r h ys ω z hz
    have AR : runFrom I .currentPay caps a st ω (n+1) =
        if z = (ω i).1 then (writtenReport i u z (ω i).1).advance
        else wrongWritten i u z (ω i).1 := by
      rw [runFrom,HA,he]
      exact PA
    have BR : runFrom I .currentPay (noCaps N) b st ω (n+1) =
        if z = (ω i).1 then (writtenReport i u z (ω i).1).advance
        else wrongWritten i u z (ω i).1 := by
      rw [runFrom,HB]
      exact PB
    have hlow := trunc_child_risk_lower I i R r hrp hr'
    by_cases hw : z = (ω i).1
    · rw [if_pos hw] at AR BR
      let v := (writtenReport i u z (ω i).1).advance
      have hv : RefGoodEntry v (initMemory i₀ R₀ r₀) (k+1) R (goodChildRisk I i R r) :=
        by simpa only [v,u,← hw] using reviewed_correct_entry I st _ i R r h ys z
      have hB : ((v.calls + remainingWithReviews I Q (k+1) R : ℕ) : ℕ∞) ≤ caps.H := by
        change ((st.calls+ys.length+I.normalCalls i+remainingWithReviews I Q (k+1) R : ℕ) : ℕ∞) ≤ _
        rw [hn']
        exact trunc_budget_next_good I Q i R caps st.calls n hn hH
      have hU : goodChildRisk I i R r ≤ 1/4 := by unfold goodChildRisk; split <;> linarith
      have last := (native_success_at_cut I .currentPay (noCaps N) b st ω (n+1)).mp hS
      rw [BR] at last
      have transported := trunc_success_no_overflow I sel hs δ hd Q caps hQ i₀ R₀ r₀ (k+1) (by omega)
        v R (goodChildRisk I i R r) hv (trunc_lower_risk_next hr hlow.1) hU hB ω hω last
      apply (native_success_at_cut I .currentPay caps a st ω (n+1)).mpr
      rw [AR]
      exact transported
    · rw [if_neg hw] at AR BR
      let v := wrongWritten i u z (ω i).1
      by_cases hdB : db I i R = 0
      · have last := (native_success_at_cut I .currentPay (noCaps N) b st ω (n+1)).mp hS
        rw [BR] at last
        exact (ref_wrong_abort_fails I sel i₀ R₀ r₀ st i R r h ys ω z (ω i).1 hw hdB last).elim
      · obtain ⟨j,hj,hcompat,_⟩ := hs i R (db_nonzero_has_tool I i R hdB)
        have hR := (Finset.mem_inter.mp hcompat).2
        have capB : ((st.calls+ys.length+I.normalCalls i+1 : ℕ) : ℕ∞) ≤ caps.H := by
          rw [hn']
          exact blind_correction_fits I i R j hR caps (st.calls+n) hspace
        have hpA := ref_wrong_commit_step_capped I sel i₀ R₀ r₀ st i R r h ys ω z (ω i).1 hw caps capB j hdB hj hcompat
        have hpB := ref_wrong_commit_step I sel i₀ R₀ r₀ st i R r h ys ω z (ω i).1 hw j hdB hj hcompat
        have hv : a v.history = b v.history := trunc_wrong_action I sel Q i₀ R₀ r₀ st i R r h ys z (ω i).1 hw
        let w := commitPaid i v j
        have Aa : runFrom I .currentPay caps a st ω (n+1+1) = w := by
          rw [runFrom,AR,hv]
          exact hpA
        have Bb : runFrom I .currentPay (noCaps N) b st ω (n+1+1) = w := by
          rw [runFrom,BR]
          exact hpB
        have hgood : RefGoodEntry w (initMemory i₀ R₀ r₀) (k+1) (R.erase j) (badChildRisk I i R r) :=
          reviewed_commit_entry I st _ i R r h ys z (ω i).1 hw j
        have hB : ((w.calls + remainingWithReviews I Q (k+1) (R.erase j) : ℕ) : ℕ∞) ≤ caps.H := by
          change ((st.calls+ys.length+I.normalCalls i+1+remainingWithReviews I Q (k+1) (R.erase j) : ℕ) : ℕ∞) ≤ _
          rw [hn']
          exact trunc_budget_next_bad I Q i R j hR caps st.calls n hn hH
        have hU : badChildRisk I i R r ≤ 1/4 := by unfold badChildRisk; split; exact hr'; exact min_le_left _ _
        have last := (native_success_at_cut I .currentPay (noCaps N) b st ω (n+1+1)).mp hS
        rw [Bb] at last
        have transported := trunc_success_no_overflow I sel hs δ hd Q caps hQ i₀ R₀ r₀ (k+1) (by omega)
          w (R.erase j) (badChildRisk I i R r) hgood (trunc_lower_risk_next hr hlow.2) hU hB ω hω last
        apply (native_success_at_cut I .currentPay caps a st ω (n+1+1)).mpr
        rw [Aa]
        exact transported
  · exact ⟨0,h.stage.trans (by omega),h.wrong⟩
termination_by N-k
decreasing_by all_goals omega

end TruncatedControllerPK
end CausalFailureRank
end

section

open MeasureTheory Set
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace TruncatedControllerPK
variable {N q : ℕ}

theorem finite_stage_budget_integral (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q)) (hsel : IsBadChildSelection I sel)
    (i : Fin N) (R : Finset (Fin q)) (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1/4)
    (hrank : rank I i.val R ≠ ⊤) (st : State I) :
    (∫⁻ a, refCutBudget i R r (referenceCut I sel i R r st a) ∂(stageLaw I i)) ≤
      ENNReal.ofReal r := by
  let p := target I i R r
  let rule := controllerTest I i R r
  let br : ℝ := if db I i R = 0 then 1 else badChildRisk I i R r
  let err : Set (Bool × (ℕ → I.α i)) := {a | decisionOf rule a.2 ≠ some a.1}
  have rule_eq : rule = sprtRule I i p := by
    funext l
    exact if_neg hrank
  obtain ⟨hp,hp'⟩ := target_pos_le_quarter I i R r hr hr'
  have hp0 : 0 < p := hp
  obtain ⟨K,hK⟩ := reference_sprt_verified I i
  have H := hK p hp (hp'.trans (by norm_num))
  have hErr : (stageLaw I i) err ≤ ENNReal.ofReal p := by
    change (stageLaw I i) {a | decisionOf rule a.2 ≠ some a.1} ≤ _
    rw [rule_eq]
    exact H.1
  have hStop := reference_local_stopping_ae I i rule (by
    intro x
    rw [rule_eq]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (H.2 x))
  have hMeas : MeasurableSet err := measurableSet_stage_error I i rule
  have hbr : 0 ≤ br := by
    unfold br
    split
    · norm_num
    · rw [badChildRisk,if_neg hrank]
      exact (reference_bad_risk_range r p hr hp).1.le
  have hgr : goodChildRisk I i R r = r/2 := if_neg hrank
  have hrbr : p * br ≤ r/2 := by
    unfold br
    split
    next hd =>
      have E : p = r/2 := by simp [p,target,hd]
      simp [E]
    next hd =>
      rw [badChildRisk,if_neg hrank]
      have h := mul_le_mul_of_nonneg_left (min_le_right (1/4) (r/(2*p))) hp.le
      have E : p*(r/(2*p)) = r/2 := by field_simp [hp0.ne']
      exact h.trans_eq E
  calc
    _ ≤ ∫⁻ a, ENNReal.ofReal (r/2) + err.indicator (fun _ => ENNReal.ofReal br) a
        ∂(stageLaw I i) := by
      apply lintegral_mono_ae
      filter_upwards [hStop] with a ha
      cases hchoice : localChoice rule a.2 with
      | none => simp [hchoice] at ha
      | some nb =>
        obtain ⟨n,b⟩ := nb
        have hdecision : decisionOf rule a.2 = some b := by
          rw [← localChoice_snd,hchoice]
          rfl
        change refCutBudget i R r (referenceCut I sel i R r st a) ≤ ENNReal.ofReal (r/2) + _
        unfold referenceCut
        rw [show localChoice (controllerTest I i R r) a.2 = some (n,b) from hchoice]
        dsimp only
        by_cases he : b = a.1
        · have he' : a ∉ err := by simp [err,hdecision,he]
          simp [he,refCutBudget,hgr,indicator_of_notMem he']
        · have he' : a ∈ err := by simp [err,hdecision,he]
          rw [if_neg he,indicator_of_mem he']
          by_cases hdb : db I i R = 0
          · simp only [br,if_pos hdb,refCutBudget,ENNReal.ofReal_one]
            exact le_add_of_nonneg_left zero_le
          · rw [if_neg hdb]
            obtain ⟨j,hj,_,_⟩ := hsel i R (db_nonzero_has_tool I i R hdb)
            simp only [hj,refCutBudget,br,if_neg hdb]
            exact le_add_of_nonneg_left zero_le
    _ = ENNReal.ofReal (r/2) + ENNReal.ofReal br * (stageLaw I i) err := by
      rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
        lintegral_indicator_const hMeas]
    _ ≤ ENNReal.ofReal (r/2) + ENNReal.ofReal br * ENNReal.ofReal p :=
      add_le_add (le_refl _) (mul_le_mul_right hErr _)
    _ ≤ _ := by
      rw [mul_comm (ENNReal.ofReal br),← ENNReal.ofReal_mul hp.le,
        ← ENNReal.ofReal_add (by positivity) (mul_nonneg hp.le hbr)]
      exact ENNReal.ofReal_le_ofReal (by linarith)

end TruncatedControllerPK
end CausalFailureRank

end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace TruncatedControllerPK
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

end TruncatedControllerPK
end CausalFailureRank

end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace TruncatedControllerPK
variable {N q : ℕ}

theorem reference_risk_native (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q)) (hsel : IsBadChildSelection I sel)
    (i₀ : ℕ) (R₀ : Finset (Fin q)) (r₀ : ℝ)
    (i : ℕ) (hi : i ≤ N) (st : State I) (R : Finset (Fin q)) (r : ℝ)
    (hs : RefGoodEntry st (initMemory i₀ R₀ r₀) i R r) (hr : 0 < r) (hr' : r ≤ 1/4) :
    (∫⁻ ω, failure01 I .currentPay (noCaps N) (refAction I sel none i₀ R₀ r₀) st ω ∂(tapeLaw I)) ≤
      ENNReal.ofReal r := by
  let π := refAction I sel none i₀ R₀ r₀
  by_cases hn : i < N
  · let j : Fin N := ⟨i,hn⟩
    by_cases hrank : rank I i R = ⊤
    · have E (ω : Sample I) : failure01 I .currentPay (noCaps N) π st ω = 0 :=
        if_pos (reference_infinite_success I sel hsel i₀ R₀ r₀ i hi st R r hs hrank ω)
      simp [π, E]
    · have hp : 0 < target I j R r := (target_pos_le_quarter I j R r hr hr').1
      have g : goodChildRisk I j R r = r/2 := if_neg hrank
      have b : badChildRisk I j R r = min (1/4) (r/(2*target I j R r)) := if_neg hrank
      have bRange := reference_bad_risk_range r (target I j R r) hr hp
      have Gpos : 0 < goodChildRisk I j R r := by rw [g]; positivity
      have Gbound : goodChildRisk I j R r ≤ 1/4 := by rw [g]; linarith
      have Bpos : 0 < badChildRisk I j R r := by rw [b]; exact bRange.1
      have Bbound : badChildRisk I j R r ≤ 1/4 := by rw [b]; exact bRange.2
      refine (reference_localize_risk I sel hsel i₀ R₀ r₀ st j R r hs ?_ ?_).trans
        (finite_stage_budget_integral I sel hsel j R r hr hr' hrank st)
      · dsimp only
        intro t hT
        exact reference_risk_native I sel hsel i₀ R₀ r₀ (i+1) (by omega)
          t R (goodChildRisk I j R r) hT Gpos Gbound
      · dsimp only
        intro q hq t hT
        exact reference_risk_native I sel hsel i₀ R₀ r₀ (i+1) (by omega)
          t (R.erase q) (badChildRisk I j R r) hT Bpos Bbound
  · have E (ω : Sample I) : failure01 I .currentPay (noCaps N) π st ω = 0 :=
      if_pos ⟨0,hs.stage.trans (le_antisymm hi (le_of_not_gt hn)),hs.wrong⟩
    simp [π,E]
termination_by N-i
decreasing_by all_goals omega

theorem exact_reference_risk (I : Instance N q) (sel : Fin N → Finset (Fin q) → Option (Fin q))
    (hsel : IsBadChildSelection I sel) (i : ℕ) (hi : i ≤ N) (R : Finset (Fin q)) (r : ℝ) (hr : 0 < r)
    (hr' : r ≤ 1 / 4) :
    tapeLaw I {ω | ¬ SuccessFrom I .currentPay (noCaps N) (refAction I sel none i R r)
      (entryState I i R) ω} ≤ ENNReal.ofReal r := by
  rw [← failure01_probability I .currentPay (noCaps N) (refAction I sel none i R r) (entryState I i R)]
  exact reference_risk_native I sel hsel i R r i hi (entryState I i R) R r (reference_entry_is_good I i R r) hr hr'

end TruncatedControllerPK
end CausalFailureRank

end

section

open MeasureTheory Set
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace TruncatedControllerPK
variable {N q : ℕ}

theorem truncated_failure_le (I : Instance N q) (sel : Fin N → Finset (Fin q) → Option (Fin q))
    (hsel : IsBadChildSelection I sel) (caps : Caps N) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (Mbar Lbar : Fin N → ℕ) (hML : ∀ i, Mbound I i ≤ Mbar i ∧ Lbound I i ≤ Lbar i)
    (hQ : ∀ i, (Qhat I δ Mbar Lbar i : ℕ∞) ≤ caps.Q i)
    (hH : ((∑ i, I.normalCalls i + ∑ i, Qhat I δ Mbar Lbar i + min N q : ℕ) : ℕ∞) ≤ caps.H) :
    tapeLaw I {ω | ¬ SuccessFrom I .currentPay caps
      (refAction I sel (some (Qhat I δ Mbar Lbar)) 0 Finset.univ (δ / 2)) (initState I) ω} ≤
        ENNReal.ofReal δ := by
  let Q := Qhat I δ Mbar Lbar
  let A : Set (Sample I) := {ω | ¬ SuccessFrom I .currentPay (noCaps N)
      (refAction I sel none 0 Finset.univ (δ/2)) (initState I) ω}
  let B : Set (Sample I) := ⋃ i, truncOverflow I δ Q i
  have H (ω : Sample I) (hn : ω ∉ A ∪ B) :
      SuccessFrom I .currentPay caps (refAction I sel (some Q) 0 Finset.univ (δ/2)) (initState I) ω := by
    have HN : ¬ (ω ∈ A ∨ ω ∈ B) := hn
    have hω : ∀ j, ω ∉ truncOverflow I δ Q j :=
      fun j hj => HN (Or.inr (mem_iUnion.mpr ⟨j,hj⟩))
    have HS : SuccessFrom I .currentPay (noCaps N)
        (refAction I sel none 0 Finset.univ (δ/2)) (initState I) ω :=
      not_not.mp (fun h => HN (Or.inl h))
    have hG : RefGoodEntry (initState I) (initMemory 0 Finset.univ (δ/2)) 0 Finset.univ (δ/2) :=
      reference_entry_is_good I 0 _ _
    have hB : (( (initState I).calls + remainingWithReviews I Q 0 Finset.univ : ℕ) : ℕ∞) ≤ caps.H := by
      simpa only [initState,zero_add] using trunc_budget_init I Q caps hH
    apply trunc_success_no_overflow I sel hsel δ hδ Q caps hQ 0 Finset.univ (δ/2)
      0 (Nat.zero_le _) (initState I) Finset.univ (δ/2) hG (by norm_num) (by linarith) hB ω hω HS
  calc
    _ ≤ tapeLaw I (A ∪ B) := measure_mono (fun ω ht => by
      change ¬ SuccessFrom I .currentPay caps (refAction I sel (some Q) 0 Finset.univ (δ/2)) (initState I) ω at ht
      by_contra hn
      exact ht (H ω hn))
    _ ≤ tapeLaw I A + tapeLaw I B := measure_union_le _ _
    _ ≤ ENNReal.ofReal (δ/2) + ENNReal.ofReal (δ/2) := by
      apply add_le_add
      · exact exact_reference_risk I sel hsel 0 (Nat.zero_le _) Finset.univ (δ/2) (by positivity) (by linarith)
      · exact trunc_overflow_probability I δ hδ hδ' Mbar Lbar hML
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity : 0 ≤ δ/2) (by positivity : 0 ≤ δ/2)]
      congr 1
      ring

end TruncatedControllerPK
end CausalFailureRank
end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace TruncatedControllerPK
variable {N q : ℕ}

theorem truncated_action_eq_or_stop (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q)) (Q : Fin N → ℕ)
    (i : ℕ) (R : Finset (Fin q)) (r : ℝ) (h : History I) :
    refAction I sel (some Q) i R r h = refAction I sel none i R r h ∨
      refAction I sel (some Q) i R r h = .stop := by
  unfold refAction
  dsimp only
  split
  · split
    · exact Or.inl rfl
    · split
      · exact Or.inl rfl
      · split
        · exact Or.inl rfl
        · split
          · exact Or.inl rfl
          · exact Or.inr rfl
  · exact Or.inl rfl

theorem capped_step_eq_or_halt (I : Instance N q) (κ : Contract) (caps : Caps N)
    (ω : Sample I) (st : State I) (a : Action N q) :
    step I κ caps ω st a = step I κ (noCaps N) ω st a ∨ step I κ caps ω st a = st.halt := by
  classical
  by_cases hh : st.halted = true
  · exact Or.inl (by simp [step,hh])
  cases a with
  | stop => exact Or.inr (by simp [step,hh])
  | decline => exact Or.inl (by simp [step,hh])
  | execute j =>
      simp only [step,hh,Bool.false_eq_true,if_false]
      split
      · split
        · next h => exact Or.inl (by simp [noCaps])
        · exact Or.inr rfl
      · exact Or.inr rfl
  | review =>
      simp only [step,hh,Bool.false_eq_true,if_false, State.atStage]
      split
      · split
        · next _ h => exact Or.inl (by simp [noCaps,h.1])
        · exact Or.inr rfl
      · exact Or.inr rfl
  | write b =>
      simp only [step,hh,Bool.false_eq_true,if_false, State.atStage]
      split
      · split
        · next _ h => exact Or.inl (by simp [noCaps,h.1])
        · exact Or.inr rfl
      · exact Or.inr rfl
  | commit r =>
      simp only [step,hh,Bool.false_eq_true,if_false, State.atStage]
      split
      · split
        · cases κ
          · exact Or.inl rfl
          · dsimp only
            split
            · exact Or.inl (by simp [noCaps])
            · exact Or.inr rfl
        · exact Or.inr rfl
      · exact Or.inr rfl

theorem truncated_run_prefix (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q)) (Q : Fin N → ℕ)
    (caps : Caps N) (i : ℕ) (R : Finset (Fin q)) (r : ℝ) (st : State I) (ω : Sample I)
    (n : ℕ) :
    let a := runFrom I .currentPay caps (refAction I sel (some Q) i R r) st ω
    let b := runFrom I .currentPay (noCaps N) (refAction I sel none i R r) st ω
    a n = b n ∨ ∃ k ≤ n, a n = (b k).halt := by
  let a := runFrom I .currentPay caps (refAction I sel (some Q) i R r) st ω
  let b := runFrom I .currentPay (noCaps N) (refAction I sel none i R r) st ω
  change a n = b n ∨ _
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rcases ih with H | ⟨k,hk,H⟩
    · change step I .currentPay caps ω (a n) (refAction I sel (some Q) i R r (a n).history) =
          b (n+1) ∨ ∃ k ≤ n+1,
            step I .currentPay caps ω (a n) (refAction I sel (some Q) i R r (a n).history) = (b k).halt
      rw [H]
      rcases truncated_action_eq_or_stop I sel Q i R r (b n).history with hsame | hstop
      · rw [hsame]
        rcases capped_step_eq_or_halt I .currentPay caps ω (b n) (refAction I sel none i R r (b n).history) with h | h
        · exact Or.inl h
        · exact Or.inr ⟨n,by omega,h⟩
      · rw [hstop]
        exact Or.inr ⟨n,by omega,by
          by_cases h : (b n).halted = true
          · simp [step,h]; cases e : b n <;> simp_all [State.halt]
          · simp [step,h]⟩
    · right
      refine ⟨k,by omega,?_⟩
      change a n = (b k).halt at H
      change step I .currentPay caps ω (a n) (refAction I sel (some Q) i R r (a n).history) = (b k).halt
      rw [H]
      simp [step,State.halt]

theorem truncated_bill_le (I : Instance N q)
    (sel : Fin N → Finset (Fin q) → Option (Fin q)) (Q : Fin N → ℕ)
    (caps : Caps N) (i : ℕ) (R : Finset (Fin q)) (r : ℝ) (st : State I) (ω : Sample I) :
    billFrom I .currentPay caps (refAction I sel (some Q) i R r) st ω ≤
    billFrom I .currentPay (noCaps N) (refAction I sel none i R r) st ω := by
  unfold billFrom
  apply iSup_le
  intro n
  rcases truncated_run_prefix I sel Q caps i R r st ω n with h|⟨k,_,h⟩
  · rw [h]
    exact le_iSup (fun k => ENNReal.ofReal
      (((runFrom I .currentPay (noCaps N) (refAction I sel none i R r) st ω k).history.map Event.charge).sum -
        (st.history.map Event.charge).sum)) n
  · rw [h]
    exact le_iSup (fun k => ENNReal.ofReal
      (((runFrom I .currentPay (noCaps N) (refAction I sel none i R r) st ω k).history.map Event.charge).sum -
        (st.history.map Event.charge).sum)) k

end TruncatedControllerPK
end CausalFailureRank
end

section

open MeasureTheory Set
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace TruncatedControllerPK
variable {N q : ℕ}

def simEventCalls {I : Instance N q} : Event I → ℕ
  | .obs _ _ | .executed _ _ => 1
  | .wrote i _ => I.normalCalls i
  | _ => 0

def simHistoryCalls {I : Instance N q} (h : History I) : ℕ :=
  (h.map simEventCalls).sum

def simDue {I : Instance N q} (h : History I) : Option (Fin N) :=
  match h.getLast? with
  | some (.committed i _) => some i
  | _ => none

def simGuard {I : Instance N q} (caps : Caps N) (h : History I) (a : Action N q) : Action N q :=
  match a with
  | .commit _ => if ((simHistoryCalls h+1 : ℕ) : ℕ∞) ≤ caps.H then a else .stop
  | _ => a

def simAction {I : Instance N q} (caps : Caps N)
    (π : History I → Action N q) (h : History I) : Action N q :=
  match simDue h with
  | some j => .execute j
  | none => simGuard caps h (π h)

def AlignedPay {I : Instance N q} (st : State I) : Prop :=
  (∀ j, st.pending j = none) ∧ simDue st.history = none ∧ simHistoryCalls st.history = st.calls

theorem alignedPay_init (I : Instance N q) : AlignedPay (initState I) := by
  exact ⟨fun _ => rfl,rfl,rfl⟩

theorem simDue_push {I : Instance N q} (h : History I) (e : Event I) :
    simDue (h ++ [e]) = match e with | .committed j _ => some j | _ => none := by
  cases e <;> simp [simDue]

theorem simDue_push₂ {I : Instance N q} (h : History I) (a b : Event I) :
    simDue (h ++ [a,b]) = match b with | .committed j _ => some j | _ => none := by
  rw [show h ++ [a,b] = (h ++ [a]) ++ [b] by simp]
  exact simDue_push _ _

theorem sim_calls_append {I : Instance N q} (h k : History I) :
    simHistoryCalls (h++k) = simHistoryCalls h + simHistoryCalls k := by
  simp [simHistoryCalls]

theorem simAligned_halt {I : Instance N q} (st : State I) (h : AlignedPay st) :
    AlignedPay st.halt := h

theorem sim_aligned_step (I : Instance N q) (caps : Caps N) (ω : Sample I)
    (st : State I) (inv : AlignedPay st) (a : Action N q) :
    AlignedPay (step I .currentPay caps ω st a) := by
  classical
  by_cases hh : st.halted = true
  · simpa only [step,hh,if_true] using inv
  simp only [step,hh,Bool.false_eq_true,if_false]
  cases a
  case stop => exact inv
  case execute j => simpa [inv.1 j] using simAligned_halt st inv
  all_goals
    simp only [State.atStage]
    split
    · split
      · try split
        all_goals
          first | exact inv | (
            rcases inv with ⟨hp,he,hc⟩
            unfold simHistoryCalls at hc
            simp [AlignedPay,State.advance,simDue_push,simDue_push₂,
              sim_calls_append,simHistoryCalls,simEventCalls,hp,hc,Nat.add_assoc])
      · exact inv
    · exact inv

theorem sim_noncommit_step (I : Instance N q) (caps : Caps N) (ω : Sample I)
    (st : State I) (π : History I → Action N q) (inv : AlignedPay st)
    (h : ∀ r, π st.history ≠ .commit r) :
    step I .current caps ω st (simAction caps π st.history) =
      step I .currentPay caps ω st (π st.history) := by
  have E : simAction caps π st.history = π st.history := by
    unfold simAction
    rw [inv.2.1]
    cases ha : π st.history
    case commit j => exact (h j ha).elim
    all_goals rfl
  rw [E]
  cases ha : π st.history
  case commit j => exact (h j ha).elim
  all_goals rfl

theorem sim_commit_no_space (I : Instance N q) (caps : Caps N) (ω : Sample I)
    (st : State I) (π : History I → Action N q) (inv : AlignedPay st)
    (j : Fin q) (h : π st.history = .commit j)
    (hC : ¬ ((st.calls+1 : ℕ) : ℕ∞) ≤ caps.H) :
    step I .current caps ω st (simAction caps π st.history) =
      step I .currentPay caps ω st (π st.history) := by
  have E : simAction caps π st.history = .stop := by
    simp only [simAction,inv.2.1,simGuard,h,inv.2.2,if_neg hC]
  by_cases hh : st.halted = true
  · simp [step,hh]
  simp only [E,h,step,hh,Bool.false_eq_true,if_false, State.atStage]
  split <;> try rfl
  split <;> simp [hC]

theorem sim_commit_invalid_step (I : Instance N q) (caps : Caps N) (ω : Sample I)
    (st : State I) (π : History I → Action N q) (inv : AlignedPay st)
    (j : Fin q) (h : π st.history = .commit j)
    (hC : ((st.calls+1 : ℕ) : ℕ∞) ≤ caps.H)
    (hn : ¬ ∃ i : Fin N, st.stage = i.val ∧ st.phase = .allocating ∧ j ∈ I.S i ∧ j ∈ st.unused) :
    step I .current caps ω st (simAction caps π st.history) =
      step I .currentPay caps ω st (π st.history) := by
  have E : simAction caps π st.history = .commit j := by
    simp only [simAction,inv.2.1,simGuard,h,inv.2.2,if_pos hC]
  by_cases hh : st.halted = true
  · simp [step,hh]
  simp only [E,h,step,hh,Bool.false_eq_true,if_false,State.atStage]
  split <;> try rfl
  next hs =>
    have H : ¬ (st.phase = .allocating ∧ j ∈ I.S ⟨st.stage,hs⟩ ∧ j ∈ st.unused) :=
      fun hp => hn ⟨⟨st.stage,hs⟩,rfl,hp⟩
    rw [if_neg H,if_neg H]

end TruncatedControllerPK
end CausalFailureRank
end

section

open MeasureTheory Set
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace TruncatedControllerPK
variable {N q : ℕ}

def simMid {I : Instance N q} (st : State I) (i : Fin N) (j : Fin q) : State I :=
  {st with unused := st.unused.erase j
           pending := Function.update st.pending i (some j)
           history := st.history ++ [Event.committed i j]}.advance

theorem sim_commit_with_space (I : Instance N q) (caps : Caps N) (ω : Sample I)
    (st : State I) (π : History I → Action N q) (inv : AlignedPay st)
    (i : Fin N) (j : Fin q) (h : π st.history = .commit j)
    (hC : ((st.calls+1 : ℕ) : ℕ∞) ≤ caps.H) (hh : st.halted = false)
    (hstage : st.stage = i.val) (hlegal : st.phase = .allocating ∧ j ∈ I.S i ∧ j ∈ st.unused) :
    runFrom I .current caps (simAction caps π) st ω 1 = simMid st i j ∧
    runFrom I .current caps (simAction caps π) st ω 2 =
      step I .currentPay caps ω st (π st.history) := by
  let mid := simMid st i j
  have E : simAction caps π st.history = .commit j := by
    simp only [simAction,inv.2.1,simGuard,h,inv.2.2,if_pos hC]
  have F : simAction caps π mid.history = .execute i := by
    simp [simAction,mid,simMid,State.advance,simDue_push]
  have X : runFrom I .current caps (simAction caps π) st ω 1 = mid := by
    rw [runFrom,runFrom,E,step,hh]
    simp only [Bool.false_eq_true,if_false]
    rw [atStage_same st i hstage,if_pos hlegal]
    simp [mid,simMid,State.advance,hh]
  refine ⟨X,?_⟩
  rw [show (2:ℕ) = 1+1 by rfl, runFrom, X, F, h]
  have hm : mid.halted = false := hh
  have hmidp : mid.pending i = some j := by simp [mid,simMid,State.advance]
  have hmidc : mid.calls = st.calls := rfl
  simp only [step,hm,hh,Bool.false_eq_true,if_false]
  rw [hmidp,hmidc,atStage_same st i hstage,if_pos hlegal]
  simp only [if_pos hC]
  have hP : Function.update (Function.update st.pending i (some j)) i none = st.pending := by
    funext l
    by_cases hel : l=i
    · subst l
      simp [inv.1 i]
    · simp [Function.update_of_ne hel]
  simp [mid,simMid,State.advance,hP]

noncomputable def simPastCharge {I : Instance N q} (st : State I) : ℝ :=
  (st.history.map Event.charge).sum

theorem sim_mid_charge {I : Instance N q} (st : State I) (i : Fin N) (j : Fin q) :
    simPastCharge (simMid st i j) = simPastCharge st := by
  simp [simPastCharge,simMid,State.advance,Event.charge]

theorem sim_one_pay_step (I : Instance N q) (caps : Caps N) (ω : Sample I)
    (st : State I) (π : History I → Action N q) (inv : AlignedPay st) :
    ∃ k : ℕ, 0 < k ∧
      runFrom I .current caps (simAction caps π) st ω k =
        step I .currentPay caps ω st (π st.history) ∧
      ∀ l < k, simPastCharge (runFrom I .current caps (simAction caps π) st ω l) =
        simPastCharge st := by
  have H (E : step I .current caps ω st (simAction caps π st.history) =
        step I .currentPay caps ω st (π st.history)) :
      ∃ k : ℕ, 0 < k ∧
        runFrom I .current caps (simAction caps π) st ω k =
          step I .currentPay caps ω st (π st.history) ∧
        ∀ l < k, simPastCharge (runFrom I .current caps (simAction caps π) st ω l) =
          simPastCharge st := by
    exact ⟨1,by omega,E,fun l hl => by
      rw [show l=0 by omega]
      rfl⟩
  by_cases hh : st.halted = true
  · exact H (by simp [step,hh])
  by_cases hc : ∃ j, π st.history = .commit j
  · obtain ⟨j,hj⟩ := hc
    by_cases hC : ((st.calls+1 : ℕ) : ℕ∞) ≤ caps.H
    · by_cases hg : ∃ i : Fin N, st.stage = i.val ∧ st.phase = .allocating ∧ j ∈ I.S i ∧ j ∈ st.unused
      · obtain ⟨i,hi,hL⟩ := hg
        have hf : st.halted = false := Bool.eq_false_iff.mpr hh
        obtain ⟨X,Y⟩ := sim_commit_with_space I caps ω st π inv i j hj hC hf hi hL
        refine ⟨2,by omega,Y,?_⟩
        intro l hl
        have H' : l=0 ∨ l=1 := by omega
        rcases H' with rfl|rfl
        · rfl
        · rw [X,sim_mid_charge]
      · exact H (sim_commit_invalid_step I caps ω st π inv j hj hC hg)
    · exact H (sim_commit_no_space I caps ω st π inv j hj hC)
  · exact H (sim_noncommit_step I caps ω st π inv (fun j hj => hc ⟨j,hj⟩))

end TruncatedControllerPK
end CausalFailureRank
end

section

open MeasureTheory Set
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace TruncatedControllerPK
variable {N q : ℕ}

theorem sim_current_prefixes (I : Instance N q) (caps : Caps N) (ω : Sample I)
    (st : State I) (π : History I → Action N q) (inv : AlignedPay st) (n : ℕ) :
    let a := runFrom I .current caps (simAction caps π) st ω
    let b := runFrom I .currentPay caps π st ω
    ∃ m ≥ n, a m = b n ∧ ∀ l ≤ m, ∃ t ≤ n, simPastCharge (a l) = simPastCharge (b t) := by
  let a := runFrom I .current caps (simAction caps π) st ω
  let b := runFrom I .currentPay caps π st ω
  change ∃ m ≥ n, a m = b n ∧ _
  have K (s : ℕ) : AlignedPay (b s) := by
    induction s with
    | zero => exact inv
    | succ s ih => exact sim_aligned_step I caps ω (b s) ih (π (b s).history)
  induction n with
  | zero =>
    exact ⟨0,le_rfl,rfl,fun l hl => ⟨0,le_rfl,by rw [Nat.eq_zero_of_le_zero hl]; rfl⟩⟩
  | succ n ih =>
    obtain ⟨m,hm,he,ht⟩ := ih
    obtain ⟨k,hk,hstep,hbefore⟩ := sim_one_pay_step I caps ω (b n) π (K n)
    have E (l : ℕ) : a (m+l) = runFrom I .current caps (simAction caps π) (b n) ω l := by
      change runFrom I .current caps (simAction caps π) st ω (m+l) = _
      rw [native_run_add,show runFrom I .current caps (simAction caps π) st ω m = b n from he]
    have H : a (m+k) = b (n+1) := (E k).trans hstep
    refine ⟨m+k,by omega,H,?_⟩
    intro l hl
    by_cases h : l ≤ m
    · obtain ⟨t,htt,chg⟩ := ht l h
      exact ⟨t,by omega,chg⟩
    · by_cases eq : l = m+k
      · exact ⟨n+1,le_rfl,by
        change simPastCharge (a l) = simPastCharge (b (n+1))
        rw [eq,H]⟩
      · refine ⟨n,by omega,?_⟩
        change simPastCharge (a l) = simPastCharge (b n)
        rw [show l = m+(l-m) by omega,E]
        exact hbefore (l-m) (by omega)

theorem sim_preserves_success (I : Instance N q) (caps : Caps N) (ω : Sample I)
    (π : History I → Action N q) :
    SuccessFrom I .currentPay caps π (initState I) ω →
      SuccessFrom I .current caps (simAction caps π) (initState I) ω := by
  rintro ⟨n,hs,hw⟩
  obtain ⟨m,_,H,_⟩ := sim_current_prefixes I caps ω (initState I) π (alignedPay_init I) n
  exact ⟨m,by rw [H]; exact hs,by rw [H]; exact hw⟩

theorem sim_preserves_bill_bound (I : Instance N q) (caps : Caps N) (ω : Sample I)
    (π : History I → Action N q) :
    billFrom I .current caps (simAction caps π) (initState I) ω ≤
      billFrom I .currentPay caps π (initState I) ω := by
  unfold billFrom
  apply iSup_le
  intro l
  obtain ⟨m,hm,_,H⟩ := sim_current_prefixes I caps ω (initState I) π (alignedPay_init I) l
  obtain ⟨k,_,Heq⟩ := H l hm
  let a := runFrom I .current caps (simAction caps π) (initState I) ω
  let b := runFrom I .currentPay caps π (initState I) ω
  change ENNReal.ofReal (simPastCharge (a l) - simPastCharge (initState I)) ≤
    ⨆ n, ENNReal.ofReal (simPastCharge (b n) - simPastCharge (initState I))
  rw [show simPastCharge (a l) = simPastCharge (b k) from Heq]
  exact le_iSup (fun n => ENNReal.ofReal (simPastCharge (b n) - simPastCharge (initState I))) k

def simPolicy (I : Instance N q) (caps : Caps N) (p : Policy I) : Policy I where
  Ω := p.Ω
  mΩ := p.mΩ
  ν := p.ν
  probν := p.probν
  act s h := simAction caps (p.act s) h
  measurable_act h b := by
    classical
    cases HD : simDue h with
    | none =>
      have E : {s | simAction caps (p.act s) h = b} =
          ⋃ a : Action N q, if simGuard caps h a = b then {s | p.act s h = a} else ∅ := by
        ext s
        simp only [Set.mem_setOf_eq,simAction,HD,Set.mem_iUnion]
        constructor
        · intro H
          exact ⟨p.act s h, by simp [H]⟩
        · rintro ⟨a,ha⟩
          split at ha
          next he => exact (congrArg (simGuard caps h) (by exact ha)).trans he
          next => exact ha.elim
      change MeasurableSet {s | simAction caps (p.act s) h = b}
      rw [E]
      apply MeasurableSet.iUnion
      intro a
      split
      · exact p.measurable_act h a
      · exact MeasurableSet.empty
    | some j =>
      change MeasurableSet {s : p.Ω | simAction caps (p.act s) h = b}
      simp only [simAction,HD]
      exact MeasurableSet.const _

theorem contract_current_value_le (I : Instance N q) (caps : Caps N) (δ : ℝ) :
    V I .current caps δ ≤ V I .currentPay caps δ := by
  unfold V
  apply le_iInf
  intro p
  apply le_iInf
  intro hp
  let p' := simPolicy I caps p
  have hf : failProb I .current caps p' ≤ failProb I .currentPay caps p := by
    unfold failProb
    apply measure_mono
    intro x hx ht
    exact hx (sim_preserves_success I caps x.2 (p.act x.1) ht)
  have hc : expBill I .current caps p' ≤ expBill I .currentPay caps p := by
    unfold expBill
    apply lintegral_mono
    intro x
    exact sim_preserves_bill_bound I caps x.2 (p.act x.1)
  exact ((iInf_le _ p').trans (iInf_le _ (hf.trans hp))).trans hc

end TruncatedControllerPK
end CausalFailureRank
end

section

open MeasureTheory
open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace TruncatedControllerPK

variable {N q : ℕ}

/-- **The truncated controller.** Zang, Li, Jin, Xu, *Causal Failure Rank Determines Statistical Depth*, preprint (STOC 2027 submission, version of 2026-11-03, sha256 721c8b0d…), App. B.5, p.19: "If a test exhausts Q̂_i without stopping, abandon
the entire task. A union bound adds at most δ/2 overflow risk to the reference risk δ/2. Couple the
actual and reference policies on the same observation tapes: until the first overflow they coincide,
and then the actual policy stops and deletes only future nonnegative charges. Its pathwise cost is thus
at most the reference cost, including every correction already executed on a path that ultimately
fails."

**Formalization Note.** Under the certificate (24), (25), at `r = δ/2` and `0 < δ ≤ 1/2`: the risk bound in
the original caps, and the pathwise comparison with the uncapped reference run. The last clause compares
the contracts: atomic commit-and-execute is simulated by commit then execute, so
`V current ≤ V currentPay`. -/
theorem truncated_controller (I : Instance N q) (sel : Fin N → Finset (Fin q) → Option (Fin q))
    (hsel : IsBadChildSelection I sel) (caps : Caps N) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (Mbar Lbar : Fin N → ℕ) (hML : ∀ i, Mbound I i ≤ Mbar i ∧ Lbound I i ≤ Lbar i)
    (hQ : ∀ i, (Qhat I δ Mbar Lbar i : ℕ∞) ≤ caps.Q i)
    (hH : ((∑ i, I.normalCalls i + ∑ i, Qhat I δ Mbar Lbar i + min N q : ℕ) : ℕ∞) ≤ caps.H) :
    tapeLaw I {ω | ¬ SuccessFrom I .currentPay caps
      (refAction I sel (some (Qhat I δ Mbar Lbar)) 0 Finset.univ (δ / 2)) (initState I) ω} ≤
        ENNReal.ofReal δ ∧
    (∀ ω, billFrom I .currentPay caps
        (refAction I sel (some (Qhat I δ Mbar Lbar)) 0 Finset.univ (δ / 2)) (initState I) ω ≤
      billFrom I .currentPay (noCaps N) (refAction I sel none 0 Finset.univ (δ / 2)) (initState I) ω) ∧
    V I .current caps δ ≤ V I .currentPay caps δ := by
  refine ⟨truncated_failure_le I sel hsel caps δ hδ hδ' Mbar Lbar hML hQ hH,?_,contract_current_value_le I caps δ⟩
  intro ω
  exact truncated_bill_le I sel (Qhat I δ Mbar Lbar) caps 0 Finset.univ (δ/2) (initState I) ω

end TruncatedControllerPK
end CausalFailureRank

end

section
open MeasureTheory CausalFailureRank CausalFailureRank.TruncatedControllerPK
open scoped ENNReal Classical
set_option autoImplicit false
variable {N q : ℕ}
theorem solution (I : Instance N q) (sel : Fin N → Finset (Fin q) → Option (Fin q))
    (hsel : IsBadChildSelection I sel) (caps : Caps N) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (Mbar Lbar : Fin N → ℕ) (hML : ∀ i, Mbound I i ≤ Mbar i ∧ Lbound I i ≤ Lbar i)
    (hQ : ∀ i, (Qhat I δ Mbar Lbar i : ℕ∞) ≤ caps.Q i)
    (hH : ((∑ i, I.normalCalls i + ∑ i, Qhat I δ Mbar Lbar i + min N q : ℕ) : ℕ∞) ≤ caps.H) :
    tapeLaw I {ω | ¬ SuccessFrom I .currentPay caps
      (refAction I sel (some (Qhat I δ Mbar Lbar)) 0 Finset.univ (δ / 2)) (initState I) ω} ≤
        ENNReal.ofReal δ ∧
    (∀ ω, billFrom I .currentPay caps
        (refAction I sel (some (Qhat I δ Mbar Lbar)) 0 Finset.univ (δ / 2)) (initState I) ω ≤
      billFrom I .currentPay (noCaps N) (refAction I sel none 0 Finset.univ (δ / 2)) (initState I) ω) ∧
    V I .current caps δ ≤ V I .currentPay caps δ := by
  exact CausalFailureRank.TruncatedControllerPK.truncated_controller I sel hsel caps δ hδ hδ' Mbar Lbar hML hQ hH

end
