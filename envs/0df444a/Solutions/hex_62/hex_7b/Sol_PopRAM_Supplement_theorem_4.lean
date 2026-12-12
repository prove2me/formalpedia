-- Prove2me | solution 1 for PopRAM.Supplement.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-12T19:04:27.792811+00:00
-- url     : https://prove2.me/submissions/86d1044a-6e9a-4b65-a6b8-15ffb9d4250d

import Definitions.hex_00.hex_81.Def_PopRAM_Reductions
import Definitions.hex_54.hex_3b.Def_PopRAM_Epidemic
import Definitions.hex_c7.hex_5a.Def_PopRAM_PhaseClock
import Mathlib
import Definitions.hex_e5.hex_a7.Def_PopRAM_SimProtocol

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
namespace PopRAM.Drift

theorem pairCard (n : ℕ) : Fintype.card (Pair n) = n * (n - 1) := by
  classical
  let s := (Finset.univ : Finset (Fin n)).offDiag
  let e : Pair n ≃ ↥s := Equiv.subtypeEquivRight fun p => by simp [s, Finset.mem_offDiag]
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.offDiag_card]
  simp [Nat.mul_sub]

private def splice {X : Type*} (k : ℕ) (p : (ℕ → X) × (ℕ → X)) (i : ℕ) : X :=
  if i < k then p.1 i else p.2 i

private lemma spliceMeas {X : Type*} [MeasurableSpace X] (k : ℕ) : Measurable (splice (X := X) k) := by
  apply measurable_pi_lambda; intro i
  by_cases h : i < k <;> simp [splice,h] <;> fun_prop

private lemma spliceLaw {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (k : ℕ) :
    let P := Measure.infinitePi (fun _ : ℕ => μ)
    (P.prod P).map (splice k) = P := by
  dsimp only
  apply Measure.eq_infinitePi
  intro s t ht
  classical
  let l := s.filter (· < k)
  let r := s.filter (fun i => ¬ i < k)
  have pre : splice k ⁻¹' Set.pi (s : Set ℕ) t = (Set.pi (l : Set ℕ) t) ×ˢ (Set.pi (r : Set ℕ) t) := by
    ext p; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, l,r, Finset.mem_filter]
    constructor
    · intro h; exact ⟨fun i hi => by simpa [splice,hi.2] using h i hi.1,
                       fun i hi => by simpa [splice,hi.2] using h i hi.1⟩
    · rintro ⟨hl,hr⟩ i hi
      by_cases hk : i < k
      · simpa [splice,hk] using hl i ⟨hi,hk⟩
      · simpa [splice,hk] using hr i ⟨hi,hk⟩
  have hmeas := (measurableSet_pi s.countable_toSet).2 (Or.inl fun i _ => ht i)
  rw [Measure.map_apply (spliceMeas k) hmeas, pre, Measure.prod_prod,
      Measure.infinitePi_pi _ (fun i _ => ht i), Measure.infinitePi_pi _ (fun i _ => ht i)]
  exact Finset.prod_filter_mul_prod_filter_not s (· < k) _


private def tail {X : Type*} (ω : ℕ → X) (i : ℕ) := ω (i+1)
private def block {X : Type*} (E : Set X) (U : Set (ℕ → X)) : Set (ℕ → X) :=
  {ω | ω 0 ∈ E ∧ tail ω ∈ U}

private lemma blockMeas {X : Type*} [MeasurableSpace X] {E : Set X} {U : Set (ℕ → X)}
    (hE : MeasurableSet E) (hU : MeasurableSet U) : MeasurableSet (block E U) :=
  ((measurable_pi_apply 0) hE).inter ((show Measurable (tail (X := X)) by unfold tail; fun_prop) hU)

private lemma blockLaw {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {E : Set X} {U : Set (ℕ → X)} (hE : MeasurableSet E) (hU : MeasurableSet U) :
    let P := Measure.infinitePi (fun _ : ℕ => μ)
    P (block E U) = μ E * P U := by
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  have hpre : splice 1 ⁻¹' block E U =
      ((fun (ω : ℕ → X) => ω 0) ⁻¹' E) ×ˢ (tail ⁻¹' U) := by
    ext p
    have ht : tail (splice 1 p) = tail p.2 := by funext i; simp [tail,splice]
    change (splice 1 p 0 ∈ E ∧ tail (splice 1 p) ∈ U) ↔ _
    simp [ht,splice]
  have law := spliceLaw μ 1
  change P (block E U) = μ E * P U
  calc
    _ = ((P.prod P).map (splice 1)) (block E U) := by rw [law]
    _ = _ := by
      rw [Measure.map_apply (spliceMeas _) (blockMeas hE hU),hpre,Measure.prod_prod,
        ← Measure.map_apply (measurable_pi_apply 0) hE,
        ← Measure.map_apply (show Measurable (tail (X := X)) by unfold tail; fun_prop) hU]
      have htail : P.map tail = P := Measure.map_infinitePi_infinitePi_of_inj (by intro i j (h : i+1=j+1); omega)
      rw [htail, Measure.infinitePi_map_eval]

private theorem countTails (x : ℕ∞) : (x : ℝ≥0∞) = ∑' k : ℕ, (if (k : ℕ∞) < x then 1 else 0) := by
  classical
  induction x using WithTop.recTopCoe with
  | top =>
    change ENat.toENNReal ⊤ = ∑' k : ℕ, (if (k : ℕ∞) < ⊤ then 1 else 0)
    simp
  | coe m =>
    change ENat.toENNReal (m : ℕ∞) = ∑' k : ℕ, (if (k : ℕ∞) < (m : ℕ∞) then 1 else 0)
    simp only [ENat.toENNReal_coe, Nat.cast_lt]
    rw [tsum_eq_sum (s := Finset.range m)]
    · symm
      calc
        _ = ∑ _k ∈ Finset.range m, (1 : ℝ≥0∞) := Finset.sum_congr rfl fun k hk => if_pos (Finset.mem_range.mp hk)
        _ = _ := by simp
    · intro k hk; simp_all


variable {Q : Type} {n : ℕ} (δ : Q → Q → Q × Q) (c : Fin n → Q) (S : Set (Fin n → Q))

lemma tailHit (ω : ℕ → Pair n) (k : ℕ) : (k : ℕ∞) < hit δ c S ω ↔ ∀ i ≤ k, run δ c ω i ∉ S := by
  rw [← ENat.natCast_add_one_le_iff, hit]; simp only [le_iInf_iff]
  constructor
  · intro h i hik hi; have hb : k+1 ≤ i := by exact_mod_cast h i hi
    omega
  · intro h i hi; have hki : k+1 ≤ i := by by_contra! lt; exact h i (by omega) hi
    exact_mod_cast hki

lemma hitBy (ω : ℕ → Pair n) (k : ℕ) : hit δ c S ω ≤ k ↔ ∃ i ≤ k, run δ c ω i ∈ S := by
  rw [← not_lt, tailHit]; push Not; rfl


def event (t : ℕ) := {ω | run δ c ω t ∈ S}

private theorem unroll (ω : ℕ → Pair n) (t : ℕ) :
    run δ c ω (t+1) = run δ (step δ c (ω 0)) (tail ω) t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (fun x => step δ x (ω (t+1))) ih

private theorem decomp (t : ℕ) :
    event δ c S (t+1) = ⋃ p : Pair n, block {p} (event δ (step δ c p) S t) := by
  ext ω; simp [event,block,unroll]

theorem measurableEvent (t : ℕ) : MeasurableSet (event δ c S t) := by
  induction t generalizing c with
  | zero => by_cases h : c ∈ S <;> simp [event,run,h]
  | succ t ih => rw [decomp]; exact MeasurableSet.iUnion fun p => blockMeas MeasurableSet.of_discrete (ih _)

noncomputable def prob (t : ℕ) := (sched n).real (event δ c S t)
noncomputable def denom (n : ℕ) : ℝ := Fintype.card (Pair n)

theorem capacity (hn : 2 ≤ n) : denom n = (n : ℝ)*(n-1) := by
  rw [denom,pairCard,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ n)]; norm_num

theorem positive (hn : 2 ≤ n) : 0 < denom n := by
  rw [capacity hn]; have : (2:ℝ) ≤ n := by exact_mod_cast hn
  exact mul_pos (by linarith) (by linarith)

theorem probability (hn : 2 ≤ n) : IsProbabilityMeasure (sched n) := by rw [sched,dif_pos hn]; infer_instance

theorem next (hn : 2 ≤ n) (t : ℕ) :
    prob δ c S (t+1) ≤ (∑ p : Pair n, prob δ (step δ c p) S t) / denom n := by
  classical
  let μ := (pairPMF n hn).toMeasure
  let M := Measure.infinitePi (fun _ : ℕ => μ)
  have law : sched n = M := dif_pos hn
  have atom (p : Pair n) : μ.real {p} = (denom n)⁻¹ := by
    let : Nonempty (Pair n) := ⟨p⟩
    simp only [measureReal_def,μ,pairPMF,PMF.toMeasure_uniformOfFintype_apply _ MeasurableSet.of_discrete]
    simp [denom]
  unfold prob; rw [law,decomp,div_eq_inv_mul,Finset.mul_sum]
  apply (measureReal_iUnion_fintype_le _).trans; apply Finset.sum_le_sum
  intro p _
  have eq : M.real (block {p} (event δ (step δ c p) S t)) = μ.real {p} * M.real (event δ (step δ c p) S t) := by
    simp only [measureReal_def,show M (block {p} (event δ (step δ c p) S t)) = _ from
      blockLaw μ MeasurableSet.of_discrete (measurableEvent ..),ENNReal.toReal_mul]; rfl
  rw [eq,atom]

end PopRAM.Drift

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
namespace PopRAM.Drift

variable {Q : Type} {n : ℕ} {δ : Q → Q → Q × Q} {c : Fin n → Q} {S : Set (Fin n → Q)}
  {I : (Fin n → Q) → Prop} {V : (Fin n → Q) → ℝ}

theorem runInvariant (closed : ∀ c, I c → ∀ p, I (step δ c p)) (hc : I c) (ω : ℕ → Pair n) (t) :
    I (run δ c ω t) := by
  induction t with
  | zero => exact hc
  | succ t ih => exact closed _ ih _

theorem fixedTime (hn : 2 ≤ n) (closed : ∀ c, I c → ∀ p, I (step δ c p)) (hc : I c)
    (pos : ∀ c, I c → 0 ≤ V c) (high : ∀ c, I c → c ∈ S → 1 ≤ V c) (r : ℝ)
    (drift : ∀ c, I c → (∑ p : Pair n, V (step δ c p)) ≤ denom n * ((1+r) * V c)) (t : ℕ) :
    prob δ c S t ≤ Real.exp (t * r) * V c := by
  classical
  have inst := probability hn
  induction t generalizing c with
  | zero =>
    by_cases h : c ∈ S
    · simpa [prob,event,run,h] using high c hc h
    · simpa [prob,event,run,h] using pos c hc
  | succ t ih =>
    apply (next δ c S hn t).trans
    apply (div_le_iff₀ (positive hn)).mpr
    calc
      _ ≤ ∑ p : Pair n, Real.exp (t*r) * V (step δ c p) := Finset.sum_le_sum fun p _ => ih (closed c hc p)
      _ ≤ Real.exp (t*r) * (denom n * ((1+r) * V c)) := by
        rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (drift c hc) (Real.exp_pos _).le
      _ ≤ Real.exp (t*r) * (denom n * (Real.exp r * V c)) := by
        have := pos c hc; have := positive hn
        gcongr; simpa [add_comm] using Real.add_one_le_exp r
      _ = _ := by rw [Nat.cast_succ,add_mul,one_mul,Real.exp_add]; ring

open scoped Classical in
theorem expected (hn : 2 ≤ n) (closed : ∀ c, I c → ∀ p, I (step δ c p)) (hc : I c)
    (pos : ∀ c, I c → 0 ≤ V c)
    (drift : ∀ c, I c → (∑ p : Pair n, V (step δ c p)) ≤ denom n * (V c - if c ∈ S then 0 else 1)) :
    sched n {ω | hit δ c S ω = ⊤} = 0 ∧ ∫⁻ ω, (hit δ c S ω : ℝ≥0∞) ∂sched n ≤ ENNReal.ofReal (V c) := by
  classical
  have inst := probability hn
  have partialBound (t : ℕ) (c : Fin n → Q) (hc : I c) : (∑ k ∈ Finset.range t, prob δ c Sᶜ k) ≤ V c := by
    induction t generalizing c with
    | zero => simpa using pos c hc
    | succ t ih =>
      rw [Finset.sum_range_succ']
      have init : prob δ c Sᶜ 0 = if c ∈ S then 0 else 1 := by by_cases h : c ∈ S <;> simp [prob,event,run,h]
      rw [init,←le_sub_iff_add_le]
      calc
        _ ≤ ∑ k ∈ Finset.range t, (∑ p : Pair n, prob δ (step δ c p) Sᶜ k) / denom n :=
          Finset.sum_le_sum fun k _ => next δ c Sᶜ hn k
        _ ≤ _ := by
          rw [←Finset.sum_div,Finset.sum_comm,div_le_iff₀ (positive hn),mul_comm _ (denom n)]
          exact (Finset.sum_le_sum fun p _ => ih _ (closed c hc p)).trans (drift c hc)
  have bound : (∑' k, sched n (event δ c Sᶜ k)) ≤ ENNReal.ofReal (V c) := by
    apply ENNReal.tsum_le_of_sum_range_le; intro m
    have a := ENNReal.ofReal_le_ofReal (partialBound m c hc)
    unfold prob at a
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => measureReal_nonneg)] at a
    simpa only [prob,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using a
  constructor
  · let never := {ω | hit δ c S ω = ⊤}
    have le : (∑' _k : ℕ, sched n never) ≤ ENNReal.ofReal (V c) := by
      apply le_trans _ bound; apply ENNReal.tsum_le_tsum; intro k; apply measure_mono
      intro ω h; exact (tailHit δ c S ω k).mp (by rw [show hit δ c S ω = ⊤ from h]; simp) k le_rfl
    by_contra ne
    rw [ENNReal.tsum_const_eq_top_of_ne_zero ne] at le
    exact ENNReal.ofReal_ne_top (top_le_iff.mp le)
  · have hm := measurableEvent δ c Sᶜ
    calc
      _ ≤ ∫⁻ ω, ∑' k, (event δ c Sᶜ k).indicator (1 : (ℕ → Pair n) → ℝ≥0∞) ω ∂sched n := by
        apply lintegral_mono; intro ω; dsimp only; rw [countTails]; apply ENNReal.tsum_le_tsum; intro k
        split
        · rename_i h; rw [Set.indicator_of_mem (show ω ∈ event δ c Sᶜ k from (tailHit δ c S ω k).mp h k le_rfl)]; rfl
        · exact bot_le
      _ ≤ _ := by
        rw [lintegral_tsum (f := fun k => (event δ c Sᶜ k).indicator (1 : (ℕ → Pair n) → ℝ≥0∞))
          (fun k => (measurable_const.indicator (hm k)).aemeasurable)]
        simp only [lintegral_indicator_one (hm _)]; exact bound

end PopRAM.Drift

set_option autoImplicit false
namespace PopRAM.Drift
variable {n : ℕ} {Q : Type}

theorem effects {R : Type} [AddCommMonoid R] (δ : Q → Q → Q × Q) (c : Fin n → Q) (p : Pair n) (f : Q → R) :
    (∑ a, f (step δ c p a)) + (f (c p.1.1) + f (c p.1.2)) =
    (∑ a, f (c a)) + (f (δ (c p.1.1) (c p.1.2)).1 + f (δ (c p.1.1) (c p.1.2)).2) := by
  classical
  obtain ⟨⟨i,j⟩,hne⟩ := p
  change i ≠ j at hne
  let u (a : Fin n) := f (c a)
  let v (a : Fin n) := f (step δ c ⟨(i,j),hne⟩ a)
  have splitF (w : Fin n → R) : ∑ a, w a = (∑ a ∈ (Finset.univ.erase i).erase j, w a) + w j + w i := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ _⟩),
        Finset.sum_erase_add _ _ (Finset.mem_univ _)]
  have eq : ∑ a ∈ (Finset.univ.erase i).erase j, v a = ∑ a ∈ (Finset.univ.erase i).erase j, u a := by
    apply Finset.sum_congr rfl; intro a ha
    have hj := (Finset.mem_erase.mp ha).1
    have hi := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
    simp [u,v,step,hi,hj]
  change (∑ a, v a) + _ = (∑ a, u a) + _
  rw [splitF v,splitF u,eq]; simp [v,u,step,hne.symm]; ac_rfl

theorem changeCount (δ : Q → Q → Q × Q) (c : Fin n → Q) (p : Pair n) (A : Q → Prop) [DecidablePred A] :
    countIn (step δ c p) A + ((if A (c p.1.1) then 1 else 0) + (if A (c p.1.2) then 1 else 0)) =
    countIn c A + ((if A (δ (c p.1.1) (c p.1.2)).1 then 1 else 0) + (if A (δ (c p.1.1) (c p.1.2)).2 then 1 else 0)) := by
  simpa only [countIn,Finset.card_filter] using effects δ c p (fun x => if A x then 1 else (0 : ℕ))

theorem rectangle (A B : Finset (Fin n)) (disj : ∀ x ∈ A, x ∉ B) (weight : Fin n → ℝ) :
    (∑ p : Pair n, if p.1.1 ∈ A ∧ p.1.2 ∈ B then weight p.1.1 else 0) =
      (B.card : ℝ) * ∑ x ∈ A, weight x := by
  classical
  rw [← Finset.sum_filter]
  calc
    _ = ∑ z ∈ A ×ˢ B, weight z.1 := by
      apply Finset.sum_bij (fun p _ => p.val)
      · intro p hp; simpa using (Finset.mem_filter.mp hp).2
      · intro p _ q _ h; exact Subtype.ext h
      · rintro ⟨i,j⟩ h; obtain ⟨hi,hj⟩ := Finset.mem_product.mp h
        have ne : i ≠ j := by intro e; subst j; exact disj i hi hj
        exact ⟨⟨(i,j),ne⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,hj⟩,rfl⟩
      · intro _ _; rfl
    _ = _ := by rw [Finset.sum_product,Finset.mul_sum]; simp

theorem pairs (A B : Finset (Fin n)) (disj : ∀ x ∈ A, x ∉ B) (a : ℝ) :
    (∑ p : Pair n, if p.1.1 ∈ A ∧ p.1.2 ∈ B then a else 0) = (A.card : ℝ) * B.card * a := by
  rw [rectangle A B disj (fun _ => a),Finset.sum_const,nsmul_eq_mul]; ring

theorem duelPairs (A : Finset (Fin n)) (a : ℝ) :
    (∑ p : Pair n, if p.1.1 ∈ A ∧ p.1.2 ∈ A then a else 0) = ((A.card*(A.card-1) : ℕ) : ℝ) * a := by
  classical
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have eq : (Finset.univ.filter (fun p : Pair n => p.1.1 ∈ A ∧ p.1.2 ∈ A)).card = A.offDiag.card := by
    apply Finset.card_bij (fun p _ => p.val)
    · intro p hp; obtain ⟨x,y⟩ := (Finset.mem_filter.mp hp).2; exact Finset.mem_offDiag.mpr ⟨x,y,p.property⟩
    · intro p _ q _ h; exact Subtype.ext h
    · rintro ⟨i,j⟩ h; obtain ⟨hi,hj,ne⟩ := Finset.mem_offDiag.mp h
      exact ⟨⟨(i,j),ne⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,hj⟩,rfl⟩
  rw [eq,Finset.offDiag_card]; simp [Nat.mul_sub]

end PopRAM.Drift

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
namespace PopRAM.Slow
open Drift
variable {Q : Type} {n : ℕ} {δ : Q → Q → Q × Q} {S : Set (Fin n → Q)} {c : Fin n → Q} {k : ℕ}

/-- Count genuine changes only. A finite certificate controls every enabled choice. -/
inductive Work (δ : Q → Q → Q × Q) (S : Set (Fin n → Q)) : ℕ → (Fin n → Q) → Prop
  | done {k : ℕ} {c : Fin n → Q} : c ∈ S → Work δ S k c
  | next {k : ℕ} {c : Fin n → Q} : (∃ p, step δ c p ≠ c) → (∀ p, step δ c p ≠ c → Work δ S k (step δ c p)) → Work δ S (k+1) c

theorem Work.weaken (w : Work δ S k c) {l} (le : k ≤ l) : Work δ S l c := by
  induction w generalizing l with
  | done h => exact .done h
  | next e _ ih =>
    cases l with
    | zero => omega
    | succ l => exact .next e fun p hp => ih p hp (by omega)

def Ready (δ : Q → Q → Q × Q) (S : Set (Fin n → Q)) (c : Fin n → Q) := ∃ k, Work δ S k c

noncomputable def rank (δ : Q → Q → Q × Q) (S : Set (Fin n → Q)) (c : Fin n → Q) : ℕ := by
  classical
  exact if h : Ready δ S c then Nat.find (show ∃ k, Work δ S k c from h) else 0

theorem Work.bound (w : Work δ S k c) : rank δ S c ≤ k := by
  classical
  have r : Ready δ S c := ⟨k,w⟩
  rw [rank,dif_pos r]; exact Nat.find_min' _ w

theorem Ready.cert (r : Ready δ S c) : Work δ S (rank δ S c) c := by
  classical
  rw [rank,dif_pos r]; exact Nat.find_spec (show ∃ j, Work δ S j c from r)

private theorem advance (r : Ready δ S c) (bad : c ∉ S) :
    (∃ p, step δ c p ≠ c) ∧ ∀ p, step δ c p ≠ c → Ready δ S (step δ c p) ∧ rank δ S (step δ c p) < rank δ S c := by
  generalize e : rank δ S c = i
  have w := r.cert; rw [e] at w
  cases w with
  | done h => contradiction
  | next ex down => exact ⟨ex,fun p hp => ⟨⟨_,down p hp⟩,Nat.lt_succ_of_le (down p hp).bound⟩⟩

theorem Work.time (w : Work δ S k c) (hn : 2 ≤ n) (fixed : ∀ z ∈ S, ∀ p, step δ z p = z) :
    sched n {ω | hit δ c S ω = ⊤} = 0 ∧
      ∫⁻ ω, (hit δ c S ω : ℝ≥0∞) ∂sched n ≤ ((n*n*k : ℕ) : ℝ≥0∞) := by
  classical
  let V (z : Fin n → Q) := denom n * rank δ S z
  have dp := positive hn
  have closed (z) (hz : Ready δ S z) (p) : Ready δ S (step δ z p) := by
    by_cases e : step δ z p = z
    · rwa [e]
    · exact ((advance hz (fun h => e (fixed z h p))).2 p e).1
  have drop (z) (hz : Ready δ S z) :
      (∑ p, V (step δ z p)) ≤ denom n * (V z - if z ∈ S then 0 else 1) := by
    by_cases h : z ∈ S
    · simp [fixed z h,h,denom]
    rw [if_neg h,mul_sub,mul_one,le_sub_iff_add_le]
    obtain ⟨⟨q,hq⟩,all⟩ := advance hz h
    have cmp (p) : V (step δ z p) + (if p = q then denom n else 0) ≤ V z := by
      unfold V
      by_cases e : step δ z p = z
      · rw [if_neg (show p ≠ q from by rintro rfl; contradiction),e,add_zero]
      have lt : (rank δ S (step δ z p):ℝ)+1 ≤ rank δ S z := by exact_mod_cast (all p e).2
      have u := mul_le_mul_of_nonneg_left lt dp.le
      rw [mul_add,mul_one] at u; split <;> linarith
    have summed := Finset.sum_le_sum (s := Finset.univ) (fun p _ => cmp p)
    simpa only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,denom] using summed
  obtain ⟨ok,t⟩ := expected hn closed (show Ready δ S c from ⟨k,w⟩) (V := V) (fun _ _ => by unfold V; positivity) drop
  refine ⟨ok,t.trans ?_⟩
  have cap : V c ≤ ((n*n*k:ℕ):ℝ) := by
    unfold V; rw [capacity hn]; push_cast; gcongr
    · linarith
    · exact w.bound
  simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal cap

end PopRAM.Slow

set_option autoImplicit false
namespace PopRAM.Slow
open Finset

/-- A power of two, or an initial segment of the binary expansion of n. -/
def coins (n : ℕ) : Finset ℕ :=
  let I := range (Nat.log 2 n + 1)
  insert 0 (I.image (fun i => 2^i) ∪ I.image (fun i => n/2^i * 2^i))

theorem cardCoins (n : ℕ) : (coins n).card ≤ 2*(Nat.log 2 n+1)+1 := by
  unfold coins; dsimp only
  apply (card_insert_le _ _).trans
  rw [two_mul]; gcongr
  exact (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (card_range _).le) (card_image_le.trans (card_range _).le))

theorem unitCoin (n : ℕ) : 1 ∈ coins n := by
  apply mem_insert_of_mem; apply mem_union_left; exact mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp⟩

theorem topCoin (n : ℕ) : n ∈ coins n := by
  apply mem_insert_of_mem; apply mem_union_right; exact mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp⟩

variable {n x y : ℕ}

private theorem powerCoin {i} (le : 2^i ≤ n) : 2^i ∈ coins n := by
  apply mem_insert_of_mem; apply mem_union_left
  exact mem_image.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) le)),rfl⟩

private theorem shape (h : x ∈ coins n) (pos : 0 < x) :
    (∃ i : ℕ, x = 2^i) ∨ ∃ i : ℕ, 2^i ∣ x ∧ n < x+2^i := by
  simp only [coins,mem_insert,mem_union,mem_image] at h
  rcases h with e|⟨i,_,e⟩|⟨i,_,e⟩
  · omega
  · exact .inl ⟨i,e.symm⟩
  · subst x; refine .inr ⟨i,dvd_mul_left _ _,?_⟩
    rw [←Nat.succ_mul]; exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)

private theorem powerBelow (h : x ∈ coins n) (pos : 0 < x) (low : x+x ≤ n) : ∃ i : ℕ, x = 2^i := by
  rcases shape h pos with p|⟨i,d,lt⟩
  · exact p
  · have := Nat.le_of_dvd pos d; omega

private theorem multiple (h : x ∈ coins n) (le : 2^y ≤ x) (bound : x+2^y ≤ n) : 2^y ∣ x := by
  rcases shape h (lt_of_lt_of_le (by positivity) le) with ⟨i,e⟩|⟨i,d,lt⟩
  · subst x; exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le)
  · have li : 2^y ≤ 2^i := by omega
    exact (pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp li)).trans d

private theorem largeCoin (le : x ≤ n) (d : 2^y ∣ x) (pos : 0 < x) (lt : n < x+2^y) : x ∈ coins n := by
  have hp : 0 < 2^y := by positivity
  have iy := Nat.le_log_of_pow_le (by decide : 1 < 2) ((Nat.le_of_dvd pos d).trans le)
  apply mem_insert_of_mem; apply mem_union_right
  refine mem_image.mpr ⟨y,mem_range.mpr (Nat.lt_succ_of_le iy),?_⟩
  have eq : n/2^y = x/2^y := by
    apply le_antisymm _ (Nat.div_le_div_right le)
    apply Nat.le_of_lt_succ; rw [Nat.div_lt_iff_lt_mul hp,Nat.succ_mul,Nat.div_mul_cancel d]; exact lt
  rw [eq,Nat.div_mul_cancel d]

private theorem distinctLow {s : Finset (Fin n)} (f : Fin n → ℕ) (k : ℕ)
    (powers : ∀ b ∈ s, ∃ i : ℕ, f b = 2^i) (lt : ∀ b ∈ s, f b < 2^k)
    (inj : Set.InjOn f s) : (∑ b ∈ s, f b) < 2^k := by
  have sub : s.image f ⊆ (range k).image (fun i => 2^i) := by
    intro v hv; obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
    obtain ⟨i,e⟩ := powers b hb; have l := lt b hb; rw [e] at l
    exact mem_image.mpr ⟨i,mem_range.mpr ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp l),e.symm⟩
  have sum (m : ℕ) : (∑ i ∈ range m, 2^i) + 1 = 2^m := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ,pow_succ]; omega
  have h := sum_le_sum_of_subset (f := fun i => i) sub
  rw [sum_image inj,sum_image (by intro i _ j _ e; exact Nat.pow_right_injective (by decide : 1 < 2) e)] at h
  have := sum k; omega

/-- Any partition of n into at least two positive coins admits another merge. -/
theorem combine (f : Fin n → ℕ) (leg : ∀ b, f b ∈ coins n) (total : ∑ b, f b = n)
    (nonfinal : ∀ b, f b < n) (hn : 2 ≤ n) :
    ∃ a b, a ≠ b ∧ 0 < f a ∧ 0 < f b ∧ f a + f b ∈ coins n := by
  classical
  haveI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have pair (a b) (ne : a ≠ b) : f a + f b ≤ n := by
    have h := sum_le_sum_of_subset (f := f) (subset_univ ({a,b} : Finset (Fin n)))
    simpa [ne,total] using h
  obtain ⟨a,_,top⟩ := exists_max_image univ f univ_nonempty
  let s := (univ.erase a).filter (fun b => 0 < f b)
  have rem : ∑ b ∈ s, f b = n-f a := by
    have e := sum_erase_add _ f (mem_univ a); rw [total] at e
    have trim : (∑ b ∈ s, f b) = ∑ b ∈ univ.erase a, f b := by
      apply sum_subset (filter_subset _ _); intro b h hb; simp [s,h] at hb; omega
    omega
  have ex : s.Nonempty := by
    by_contra! empty; rw [empty,sum_empty] at rem; have := nonfinal a; omega
  have props (i) (hi : i ∈ s) : i ≠ a ∧ 0 < f i ∧ ∃ j : ℕ, f i = 2^j := by
    have h := mem_filter.mp hi; have ne := (mem_erase.mp h.1).1
    exact ⟨ne,h.2,powerBelow (leg i) h.2 ((Nat.add_le_add_left (top i (mem_univ _)) _).trans (pair i a ne))⟩
  by_cases inj : Set.InjOn f s
  · obtain ⟨b,hb,greatest⟩ := exists_max_image s f ex
    obtain ⟨ne,pos,i,pow⟩ := props b hb
    have bound := pair a b ne.symm
    have high := top b (mem_univ _)
    refine ⟨a,b,ne.symm,by omega,pos,?_⟩
    have small := distinctLow (s := s) f (i+1) (fun j hj => (props j hj).2.2) (by
      intro j hj; have := greatest j hj; rw [pow_succ]; omega) inj
    rw [pow_succ] at small
    rw [pow] at bound high ⊢
    exact largeCoin bound (dvd_add (multiple (leg a) high bound) (dvd_refl _)) (by omega) (by omega)
  · unfold Set.InjOn at inj; push Not at inj
    obtain ⟨i,hi,j,hj,eq,ne⟩ := inj
    obtain ⟨_,pos,k,pow⟩ := props i hi
    refine ⟨i,j,ne,pos,by omega,?_⟩
    have e : f i + f j = 2^(k+1) := by rw [pow_succ]; omega
    have le := pair i j ne; rw [e] at le ⊢; exact powerCoin le

end PopRAM.Slow

set_option autoImplicit false
namespace PopRAM.Slow
open Finset
variable {n : ℕ} {Q : Type} {δ : Q → Q → Q × Q} {S : Set (Fin n → Q)}

theorem frozen (z : Fin n → Q) (p : Pair n) (eq : δ (z p.val.1) (z p.val.2) = (z p.val.1,z p.val.2)) :
    step δ z p = z := by
  funext i; simp only [step,eq]; split_ifs <;> subst_vars <;> rfl

def merge (n x y : ℕ) : Prop := 0 < x ∧ 0 < y ∧ x+y ∈ coins n
instance (n x y : ℕ) : Decidable (merge n x y) := by unfold merge; infer_instance

/-- The sites retain their original labels. Only the ticket values move. -/
structure Election (δ : Q → Q → Q × Q) (ticket : Fin n → ℕ → Q) : Prop where
  zero : ∀ i x, x ∈ coins n → 0 < x → x < n → ticket i x ≠ ticket i 0
  rule : ∀ i j x y, x ∈ coins n → y ∈ coins n → x < n → y < n →
    δ (ticket i x) (ticket j y) = if merge n x y then (ticket i (x+y),ticket j 0) else (ticket i x,ticket j y)

variable {ticket : Fin n → ℕ → Q}

def joined (f : Fin n → ℕ) (p : Pair n) (i : Fin n) :=
  if i = p.val.1 then f p.val.1 + f p.val.2 else if i = p.val.2 then 0 else f i

def pieces (f : Fin n → ℕ) := ∑ b, if 0 < f b then 1 else 0

private theorem joinSums (f : Fin n → ℕ) (p : Pair n) (ok : merge n (f p.val.1) (f p.val.2)) :
    (∑ i, joined f p i) = ∑ i, f i ∧ pieces (joined f p) + 1 = pieces f := by
  let put := fun (x y : ℕ) => (x+y,0)
  have e : joined f p = step put f p := rfl
  rw [e]
  have mass := Drift.effects put f p id
  have act := Drift.effects put f p (fun i => if 0 < i then 1 else 0)
  have pos := ok.1; have pos' := ok.2.1
  simp only [put,id_eq,if_pos pos,if_pos pos',if_pos (show 0 < f p.val.1+f p.val.2 by omega),
    lt_self_iff_false,↓reduceIte] at mass act
  unfold pieces put; constructor <;> omega

private theorem Election.fire (h : Election δ ticket) (f : Fin n → ℕ) (ok : ∀ b, f b ∈ coins n)
    (lt : ∀ b, f b < n) (p : Pair n) (en : merge n (f p.val.1) (f p.val.2)) :
    step δ (fun i => ticket i (f i)) p = (fun i => ticket i (joined f p i)) := by
  funext i; rw [step,h.rule _ _ _ _ (ok _) (ok _) (lt _) (lt _),if_pos en]
  unfold joined; split_ifs <;> subst_vars <;> rfl

private theorem Election.collect (h : Election δ ticket) (hn : 2 ≤ n) (k : ℕ)
    (finish : ∀ a : Fin n, Work δ S k (fun i => ticket i (if i = a then n else 0))) (l : ℕ)
    (f : Fin n → ℕ) (ok : ∀ b, f b ∈ coins n) (sum : ∑ b, f b = n) (budget : pieces f ≤ l) :
    Work δ S (k+l) (fun i => ticket i (f i)) := by
  induction l generalizing f with
  | zero =>
    have z (b : Fin n) : f b = 0 := by
      have le := single_le_sum (s := univ) (f := fun i => if 0 < f i then 1 else 0)
        (fun _ _ => Nat.zero_le _) (mem_univ b)
      unfold pieces at budget; split at le <;> omega
    simp [z] at sum; omega
  | succ l ih =>
    by_cases lt : ∀ b, f b < n
    · obtain ⟨a,b,ne,pa,pb,m⟩ := combine f ok sum lt hn
      apply Work.next
      · let p : Pair n := ⟨(a,b),ne⟩
        refine ⟨p,?_⟩
        rw [h.fire f ok lt p ⟨pa,pb,m⟩]
        intro eq
        have e := congrFun eq b
        exact h.zero b _ (ok b) pb (lt b) (by simpa [joined,p,ne.symm] using e.symm)
      intro p diff
      have en : merge n (f p.val.1) (f p.val.2) := by
        by_contra off; apply diff; apply frozen
        rw [h.rule _ _ _ _ (ok _) (ok _) (lt _) (lt _),if_neg off]
      rw [h.fire f ok lt p en]
      have eq := joinSums f p en
      apply ih (joined f p) _ (eq.1.trans sum) (by omega)
      intro i; unfold joined; split
      · exact en.2.2
      · split
        · exact mem_insert_self _ _
        · exact ok _
    · push Not at lt; obtain ⟨a,ha⟩ := lt
      have full : ∀ i, f i = if i = a then n else 0 := by
        intro i; split
        · subst i; have le := single_le_sum (s := univ) (f := f) (fun _ _ => Nat.zero_le _) (mem_univ a); omega
        · rename_i ne
          have le := sum_le_sum_of_subset (f := f) (subset_univ ({i,a} : Finset (Fin n)))
          simp [ne,sum] at le; omega
      simp only [full]; exact (finish a).weaken (by omega)

theorem Election.start (h : Election δ ticket) (hn : 2 ≤ n) (k : ℕ)
    (finish : ∀ a : Fin n, Work δ S k (fun i => ticket i (if i = a then n else 0))) :
    Work δ S (k+n) (fun i => ticket i 1) :=
  h.collect hn k finish n (fun _ => 1) (fun _ => unitCoin n) (by simp) (by simp [pieces])

end PopRAM.Slow

set_option autoImplicit false
namespace PopRAM.Slow
open Finset

abbrev Machine (C R : Type) := C → R → Option (C × R)

variable {C R Q : Type} {n : ℕ}

/-- A controller can request an interaction by accepting a subset of the worker states. -/
inductive Wins (go : Machine C R) (target : C → Multiset R → Prop) : ℕ → C → Multiset R → Prop
  | done {k : ℕ} {c : C} {s : Multiset R} : target c s → Wins go target k c s
  | ask {k : ℕ} {c : C} {s : Multiset R} : (∃ x ∈ s, go c x ≠ none) →
      (∀ x t d y, s = x ::ₘ t → go c x = some (d,y) → Wins go target k d (y ::ₘ t)) →
      Wins go target (k+1) c s

variable {go : Machine C R} {target : C → Multiset R → Prop} {c d : C} {x y : R} {s : Multiset R} {k : ℕ}

theorem Wins.mono (w : Wins go target k c s) {l} (le : k ≤ l) : Wins go target l c s := by
  induction w generalizing l with
  | done h => exact .done h
  | ask en _ ih =>
    cases l with
    | zero => omega
    | succ l => exact .ask en (fun x t d y eq e => ih x t d y eq e (by omega))

theorem Wins.only (found : go c x = some (d,y)) (only : ∀ z ∈ s, go c z ≠ none → z = x)
    (w : Wins go target k d (y ::ₘ s)) : Wins go target (k+1) c (x ::ₘ s) := by
  refine .ask ⟨x,by simp,by simp [found]⟩ ?_
  intro z t a b eq e
  have mem : z ∈ x ::ₘ s := by rw [eq]; simp
  have zx := (Multiset.mem_cons.mp mem).elim id (fun h => only z h (by simp [e]))
  subst z; have st := (Multiset.cons_inj_right x).mp eq; subst t
  rw [found] at e; cases e; exact w

/-- One distinguished site; its dummy worker value is not counted. -/
def bench (a : Fin n) (f : Fin n → R) := (univ.erase a).val.map f

theorem bench_spot (a b : Fin n) (ne : b ≠ a) (f : Fin n → R) :
    bench a f = f b ::ₘ ((univ.erase a).erase b).val.map f := by
  have e := Finset.insert_erase (mem_erase.mpr ⟨ne,mem_univ _⟩ : b ∈ univ.erase a)
  unfold bench; conv_lhs => rw [←e]
  rw [Finset.insert_val_of_notMem (notMem_erase _ _),Multiset.map_cons]

theorem bench_change (a b : Fin n) (f : Fin n → R) (ne : b ≠ a) (eq : bench a f = f b ::ₘ s) (z : R) :
    bench a (Function.update f b z) = z ::ₘ s := by
  rw [bench_spot a b ne f] at eq
  rw [bench_spot a b ne,Function.update_self,←(Multiset.cons_inj_right _).mp eq]
  congr 1; apply Multiset.map_congr rfl
  intro i hi; exact Function.update_of_ne (mem_erase.mp (Finset.mem_val.mp hi)).1 _ _

structure Implements (δ : Q → Q → Q × Q) (go : Machine C R) (ctrl : C → Q) (worker : R → Q) : Prop where
  left : ∀ x y, δ (worker x) (worker y) = (worker x,worker y)
  back : ∀ x c, δ (worker x) (ctrl c) = (worker x,ctrl c)
  front : ∀ c x, δ (ctrl c) (worker x) = match go c x with
    | none => (ctrl c,worker x)
    | some (d,y) => (ctrl d,worker y)

variable {δ : Q → Q → Q × Q} {ctrl : C → Q} {worker : R → Q}

def showAt (ctrl : C → Q) (worker : R → Q) (a : Fin n) (c : C) (f : Fin n → R) (i : Fin n) :=
  if i = a then ctrl c else worker (f i)

private theorem Implements.idle (h : Implements δ go ctrl worker) (a : Fin n) (c : C) (f : Fin n → R)
    (p : Pair n) (miss : p.val.1 ≠ a ∨ go c (f p.val.2) = none) :
    step δ (showAt ctrl worker a c f) p = showAt ctrl worker a c f := by
  apply frozen
  by_cases e : p.val.1 = a
  · have ne : p.val.2 ≠ a := e ▸ p.property.symm
    simp [showAt,e,ne,h.front,miss.resolve_left (not_not.mpr e)]
  by_cases b : p.val.2 = a
  · simp [showAt,e,b,h.back]
  · simp [showAt,e,b,h.left]

private theorem Implements.play (h : Implements δ go ctrl worker) (a : Fin n) (f : Fin n → R)
    (p : Pair n) (e : p.val.1 = a) (act : go c (f p.val.2) = some (d,y)) :
    step δ (showAt ctrl worker a c f) p = showAt ctrl worker a d (Function.update f p.val.2 y) := by
  subst a; funext i
  simp only [step,showAt,if_true,if_neg p.property.symm,h.front,act]
  by_cases l : i = p.val.1
  · simp [l]
  by_cases r : i = p.val.2
  · simp [r,p.property.symm]
  · simp [l,r]

theorem Wins.realize (w : Wins go target k c s) (h : Implements δ go ctrl worker) {S : Set (Fin n → Q)}
    (a : Fin n) (finish : ∀ d f, target d (bench a f) → showAt ctrl worker a d f ∈ S)
    (f : Fin n → R) (eq : bench a f = s) : Work δ S k (showAt ctrl worker a c f) := by
  induction w generalizing f with
  | done done => exact .done (finish _ _ (eq.symm ▸ done))
  | @ask k c s en _ ih =>
    subst s
    have move (p : Pair n) (e : p.val.1 = a) (act : go c (f p.val.2) ≠ none) :
        Work δ S k (step δ (showAt ctrl worker a c f) p) := by
      have ne : p.val.2 ≠ a := by rw [←e]; exact p.property.symm
      obtain ⟨⟨d,y⟩,ok⟩ := Option.ne_none_iff_exists'.mp act
      rw [h.play a f p e ok]
      exact ih _ _ _ _ (bench_spot a _ ne f) ok _ (bench_change a _ f ne (bench_spot a _ ne f) y)
    by_cases enabled : ∃ p, step δ (showAt ctrl worker a c f) p ≠ showAt ctrl worker a c f
    · apply Work.next enabled; intro p changed
      have need := mt (h.idle a c f p) changed
      rw [not_or,not_not] at need; exact move p need.1 need.2
    · push Not at enabled
      obtain ⟨x,hx,yes⟩ := en
      obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hx
      have ne := (mem_erase.mp (Finset.mem_val.mp hb)).1
      have u := move ⟨(a,b),ne.symm⟩ rfl yes
      have eq := enabled ⟨(a,b),ne.symm⟩
      exact (Eq.mp (congrArg (Work δ S k) eq) u).weaken (Nat.le_succ _)

end PopRAM.Slow

set_option autoImplicit false
namespace PopRAM.Slow
open Finset MeasureTheory

structure Plan (I O C R : Type) where
  birth : Option I → C
  raw : Option I → R
  go : Machine C R
  out : R → Option O

namespace Plan
variable {I O C R : Type} (p : Plan I O C R) {n : ℕ}

abbrev Site (n : ℕ) (I C R : Type) := ((Option I × ↥(coins n)) ⊕ (C ⊕ R))

def ctrl (c : C) : Site n I C R := .inr (.inl c)
def worker (x : R) : Site n I C R := .inr (.inr x)

def ticket (n : ℕ) (i : Option I) (v : ℕ) : Site n I C R :=
  if v = 0 then worker (p.raw i)
  else if v = n then ctrl (p.birth i)
  else if h : v ∈ coins n then .inl (i,⟨v,h⟩) else worker (p.raw i)

def action (n : ℕ) : Site n I C R → Site n I C R → Site n I C R × Site n I C R
  | .inl (i,x),.inl (j,y) =>
    if merge n x.val y.val then (p.ticket n i (x.val+y.val),p.ticket n j 0) else (.inl (i,x),.inl (j,y))
  | .inr (.inl c), .inr (.inr x) =>
    match p.go c x with
    | none => (ctrl c,worker x)
    | some (d,y) => (ctrl d,worker y)
  | u,v => (u,v)

theorem implements (n : ℕ) : Implements (p.action n) p.go ctrl worker :=
  ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem elect (lab : Fin n → Option I) : Election (p.action n) (fun b => p.ticket n (lab b)) := by
  constructor
  · intro i x hx pos lt; simp [ticket,pos.ne',lt.ne,hx,worker]
  intro i j x y hx hy lx ly
  by_cases ex : x = 0
  · subst x; by_cases ey : y = 0 <;> simp [ticket,ey,ly.ne,hy,worker,action,merge]
  by_cases ey : y = 0
  · subst y; simp [ticket,ex,lx.ne,hx,worker,action,merge]
  rw [show p.ticket n (lab i) x = .inl (lab i,⟨x,hx⟩) by simp [ticket,ex,lx.ne,hx],
      show p.ticket n (lab j) y = .inl (lab j,⟨y,hy⟩) by simp [ticket,ey,ly.ne,hy]]
  rfl

def report : Site n I C R → Option O
  | .inr (.inr x) => p.out x
  | _ => none

def Target [DecidableEq O] (goal : O → ℕ) (c : C) (s : Multiset R) : Prop :=
  (∀ x ∈ s, p.go c x = none) ∧ ∀ j, (s.filter (fun x => p.out x = some j)).card = goal j

end Plan
namespace Plan
variable {u v n : ℕ} {C R : Type} [Fintype C] [DecidableEq C] [Fintype R] [DecidableEq R]
    (p : Plan (Fin u) (Fin v) C R)

def protocol (n : ℕ) : SimProtocol u v where
  Q := Site n (Fin u) C R
  δ := p.action n
  ι := fun i => p.ticket n (some i) 1
  q₀ := p.ticket n none 1
  out := p.report

theorem card (n : ℕ) : Fintype.card (p.protocol n).Q ≤
    (u+1)*(2*(Nat.log 2 n+1)+1)+(Fintype.card C + Fintype.card R) := by
  change Fintype.card ((Option (Fin u) × ↥(coins n)) ⊕ (C ⊕ R)) ≤ _
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_option,Fintype.card_fin,Fintype.card_coe]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (cardCoins _)) _

private theorem ready (goal : Fin v → ℕ) (a : Fin n) (c : C) (f : Fin n → R) (h : p.Target goal c (bench a f)) :
    showAt ctrl worker a c f ∈ (p.protocol n).Correct goal := by
  constructor
  · intro i j ne
    let z : Fin n → Site n (Fin u) C R := showAt ctrl worker a c f
    change p.action n (z i) (z j) = (z i,z j)
    unfold z
    by_cases e : i = a
    · subst i
      have mem : f j ∈ bench a f := Multiset.mem_map_of_mem _ (mem_erase.mpr ⟨ne.symm,mem_univ _⟩)
      simp [showAt,ne.symm,(p.implements n).front,h.1 _ mem]
    by_cases j' : j = a
    · simp [showAt,e,j',(p.implements n).back]
    · simp [showAt,e,j',(p.implements n).left]
  · intro j
    have sub : (univ.filter (fun i => p.report (showAt (ctrl (n := n) (I := Fin u)) worker a c f i) = some j)) =
        (univ.erase a).filter (fun i => p.out (f i) = some j) := by
      ext i; simp only [Finset.mem_filter]; by_cases e : i = a <;> simp [e,report,showAt,ctrl,worker]
    change (univ.filter (fun i => p.report (showAt (ctrl (n := n) (I := Fin u)) worker a c f i) = some j)).card = goal j
    rw [sub,←h.2 j,bench,Multiset.filter_map,Multiset.card_map]; rfl

theorem time (hn : 2 ≤ n) (lab : Fin n → Option (Fin u)) (goal : Fin v → ℕ) (k : ℕ)
    (ok : ∀ a, Wins p.go (p.Target goal) k (p.birth (lab a)) (bench a (p.raw ∘ lab))) :
    let sim := p.protocol n
    sched n {ω | hit sim.δ (sim.init lab) (sim.Correct goal) ω = ⊤} = 0 ∧
    ∫⁻ ω, (hit sim.δ (sim.init lab) (sim.Correct goal) ω : ENNReal) ∂sched n ≤ ((n*n*(k+n) : ℕ) : ENNReal) := by
  let sim := p.protocol n
  have start : sim.init lab = fun i => p.ticket n (lab i) 1 := by
    funext i; unfold SimProtocol.init; cases lab i <;> rfl
  have w : Work sim.δ (sim.Correct goal) (k+n) (sim.init lab) := by
    rw [start]; apply (p.elect lab).start hn k; intro a
    have e : (fun i => p.ticket n (lab i) (if i = a then n else 0)) = showAt ctrl worker a (p.birth (lab a)) (p.raw ∘ lab) := by
      funext i; by_cases h : i = a <;> simp [ticket,h,showAt,show n ≠ 0 by omega]
    rw [e]; exact (ok a).realize (p.implements n) a (p.ready goal a) _ rfl
  exact w.time hn fun z h q => frozen _ q (h.1 _ _ q.property)

end Plan
end PopRAM.Slow

set_option autoImplicit false
namespace PopRAM.Leveling
open Drift Finset

/-- `none` is a site that does not take part in the balance computation. -/
abbrev Load := Option ℤ

def unit (x y : ℤ) : ℤ × ℤ :=
  if y+1 < x then (x-1,y+1) else if x+1 < y then (x+1,y-1) else (x,y)

def mix : Load → Load → Load × Load
  | some x,some y => (some (unit x y).1,some (unit x y).2)
  | x,y => (x,y)

def flip : Load → Load := Option.map Neg.neg

theorem reflection (x y : Load) : mix (flip x) (flip y) = ((flip (mix x y).1),(flip (mix x y).2)) := by
  cases x <;> cases y <;> simp [flip,mix,unit] <;> split_ifs <;> simp <;> omega

def value : Load → ℤ := fun x => x.getD 0
def site : Load → ℤ := fun x => if x.isSome then 1 else 0
def extraLoad (h : ℤ) (x : Load) := (value x - h * site x).toNat
def under (h : ℤ) (x : Load) := value x < h * site x
instance (h) (x) : Decidable (under h x) := by unfold under; infer_instance

variable {n : ℕ} {c : Fin n → Load} {h : ℤ}

def total (c : Fin n → Load) := ∑ i, value (c i)
def size (c : Fin n → Load) := ∑ i, site (c i)
def excess (h : ℤ) (c : Fin n → Load) := ∑ i, extraLoad h (c i)

structure Bound (h : ℤ) (c : Fin n → Load) : Prop where
  dense : (n : ℤ) ≤ 2 * size c
  small : ∀ i, -32 ≤ value (c i) ∧ value (c i) ≤ 32
  mean : total c + size c ≤ h * size c
  cut : -34 ≤ h ∧ h ≤ 34

theorem mass (c : Fin n → Load) (p : Pair n) : total (step mix c p) = total c ∧ size (step mix c p) = size c := by
  have keep (x y : Load) : value (mix x y).1 + value (mix x y).2 = value x + value y ∧
      site (mix x y).1 + site (mix x y).2 = site x + site y := by
    cases x <;> cases y <;> simp [mix,unit,value,site] <;> (try split_ifs) <;> simp <;> omega
  have x := effects mix c p value; have y := effects mix c p site
  rw [(keep _ _).1] at x; rw [(keep _ _).2] at y
  exact ⟨add_right_cancel x,add_right_cancel y⟩

theorem interval {l r : ℤ} (x y : Load) (a : l ≤ value x ∧ value x ≤ r) (b : l ≤ value y ∧ value y ≤ r) :
    (l ≤ value (mix x y).1 ∧ value (mix x y).1 ≤ r) ∧ (l ≤ value (mix x y).2 ∧ value (mix x y).2 ≤ r) := by
  cases x <;> cases y <;> simp [mix,unit,value] at * <;> (try split_ifs) <;> simp_all <;> omega

theorem closed (c : Fin n → Load) (ok : Bound h c) (p : Pair n) : Bound h (step mix c p) := by
  obtain ⟨sum,num⟩ := mass c p
  refine ⟨by rw [num]; exact ok.dense,?_,by rw [sum,num]; exact ok.mean,ok.cut⟩
  intro i; have both := interval _ _ (ok.small p.1.1) (ok.small p.1.2)
  unfold step; split
  · exact both.1
  split
  · exact both.2
  exact ok.small i

private theorem transfer (h : ℤ) (x y : Load) :
    extraLoad h (mix x y).1 + extraLoad h (mix x y).2 + (if 0 < extraLoad h x ∧ under h y then 1 else 0) ≤ extraLoad h x + extraLoad h y := by
  cases x <;> cases y <;> simp [under,extraLoad,site,value,mix,unit] <;> (try split_ifs) <;> simp_all <;> omega

theorem change (h : ℤ) (c : Fin n → Load) (p : Pair n) :
    excess h (step mix c p) + (if 0 < extraLoad h (c p.1.1) ∧ under h (c p.1.2) then 1 else 0) ≤ excess h c := by
  have s := effects mix c p (extraLoad h); have t := transfer h (c p.1.1) (c p.1.2)
  unfold excess; omega

abbrev donors (h : ℤ) (c : Fin n → Load) := univ.filter (fun i => 0 < extraLoad h (c i))
abbrev receivers (h : ℤ) (c : Fin n → Load) := univ.filter (fun i => under h (c i))

theorem disjoint (h : ℤ) (c : Fin n → Load) : ∀ i ∈ donors h c, i ∉ receivers h c := by
  intro i u v
  have a := (Finset.mem_filter.mp u).2
  have b := (Finset.mem_filter.mp v).2
  change 0 < (value (c i) - h * site (c i)).toNat at a
  change value (c i) < h * site (c i) at b
  omega

theorem many (ok : Bound h c) : n ≤ 132 * (receivers h c).card := by
  have e : h * size c - total c ≤ ∑ i, if under h (c i) then (66 : ℤ) else 0 := by
    rw [size,total,mul_sum,←sum_sub_distrib]; apply sum_le_sum; intro i _
    have r := ok.small i; have cap := ok.cut
    cases q : c i <;> simp [q,under,value,site] at r ⊢ <;> split_ifs <;> omega
  rw [←sum_filter,sum_const,nsmul_eq_mul] at e
  have := ok.dense; have := ok.mean; unfold receivers; omega

theorem few (ok : Bound h c) : excess h c ≤ (donors h c).card * 66 := by
  have e : excess h c = ∑ i ∈ donors h c, extraLoad h (c i) := by
    symm; apply sum_subset (filter_subset _ _); intro i hi off
    simp [donors] at off; exact off
  rw [e]
  conv_rhs => rw [← Nat.nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro i _; have r := ok.small i; have cap := ok.cut
  cases q : c i <;> simp [extraLoad,site,value,q] at r ⊢ <;> omega

end PopRAM.Leveling

set_option autoImplicit false
namespace PopRAM.Leveling
open Drift Finset
variable {n : ℕ} {c : Fin n → Load} {h : ℤ}

private theorem drop (ok : Bound h c) :
    (∑ p : Pair n, (excess h (step mix c p) : ℝ)) +
      (donors h c).card * ((receivers h c).card : ℝ) ≤ denom n * excess h c := by
  have mass := pairs _ _ (disjoint h c) 1
  rw [mul_one] at mass
  rw [←mass,←sum_add_distrib,show denom n * (excess h c : ℝ) = ∑ _p : Pair n, (excess h c : ℝ) by simp [denom]]
  apply sum_le_sum; intro p _
  simp only [donors,receivers,mem_filter,mem_univ,true_and]
  exact_mod_cast change h c p

theorem tail (hn : 2 ≤ n) (ok : Bound h c) (t : ℕ) :
    prob mix c {d | 0 < excess h d} t ≤ Real.exp (t * (-1 / (8712 * (n:ℝ)))) * (n * (66:ℝ)) := by
  have cap : (excess h c : ℝ) ≤ n*(66 : ℝ) := by
    have le : (donors h c).card ≤ n := by simpa using card_le_univ (donors h c)
    exact_mod_cast (few ok).trans (Nat.mul_le_mul_right _ le)
  apply le_trans _ (mul_le_mul_of_nonneg_left cap (Real.exp_pos _).le)
  refine fixedTime (V := fun z => (excess h z : ℝ)) hn closed ok (fun _ _ => by positivity) ?_ _ ?_ t
  · intro z _ hz; exact_mod_cast (show 1 ≤ excess h z from hz)
  intro z hz
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have enough : (n:ℝ) ≤ 132 * (receivers h z).card := by exact_mod_cast many hz
  have loss : (excess h z : ℝ) ≤ (donors h z).card * 66 := by exact_mod_cast few hz
  have step := drop hz
  have d := mul_le_mul loss enough np.le (by positivity)
  rw [capacity hn] at step ⊢
  apply (le_sub_iff_add_le.mpr step).trans
  rw [show (n:ℝ)*(n-1)*((1 + -1/(8712*n))*excess h z) =
      n*(n-1)*excess h z - (excess h z)*(n-1)/8712 by field_simp; ring]
  apply sub_le_sub_left; nlinarith

theorem reflectRun (c : Fin n → Load) (ω : ℕ → Pair n) (t : ℕ) :
    run mix (flip ∘ c) ω t = flip ∘ run mix c ω t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,ih,run]; funext i; simp only [Function.comp_apply,step,reflection]; split_ifs <;> rfl

/-- No amplification phase needs an exact consensus: a small interval suffices. -/
theorem range (c : Fin n → Load) (q : ℤ) (hi : excess (q+2) c = 0) (lo : excess (1-q) (flip ∘ c) = 0)
    (i : Fin n) {x : ℤ} (e : c i = some x) : q-1 ≤ x ∧ x ≤ q+2 := by
  have a := single_le_sum (f := fun i => extraLoad (q+2) (c i)) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have b := single_le_sum (f := fun i => extraLoad (1-q) ((flip ∘ c) i)) (fun _ _ => Nat.zero_le _) (mem_univ i)
  unfold excess at hi lo; rw [hi] at a; rw [lo] at b
  simp [e,extraLoad,site,value,flip] at a b; omega

end PopRAM.Leveling

set_option autoImplicit false
namespace PopRAM.Leveling
open Drift Finset
variable {n : ℕ} {c : Fin n → Load}

structure Fit (c : Fin n → Load) : Prop where
  dense : (n : ℤ) ≤ 2 * size c
  small : ∀ i, -32 ≤ value (c i) ∧ value (c i) ≤ 32

theorem Fit.bounds (hn : 2 ≤ n) (ok : Fit c) : ∃ q : ℤ, Bound (q+2) c ∧ Bound (1-q) (flip ∘ c) := by
  have pos : 0 < size c := by have := ok.dense; omega
  let q := total c / size c
  have low : q * size c ≤ total c := Int.ediv_mul_le _ pos.ne'
  have high : total c < (q+1)*size c := (Int.ediv_lt_iff_lt_mul pos).mp (by unfold q; omega)
  have a : -32 * size c ≤ total c := by
    rw [size,total,mul_sum]; apply sum_le_sum; intro i _; have b := ok.small i
    cases h : c i <;> simp [h,site,value] at b ⊢ <;> omega
  have b : total c ≤ 32 * size c := by
    rw [size,total,mul_sum]; apply sum_le_sum; intro i _; have b := ok.small i
    cases h : c i <;> simp [h,site,value] at b ⊢ <;> omega
  have l : -32 < q+1 := lt_of_mul_lt_mul_right (a.trans_lt high) pos.le
  have r : q ≤ 32 := le_of_mul_le_mul_right (low.trans b) pos
  have e : size (flip ∘ c) = size c := by
    apply sum_congr rfl; intro i _; cases h : c i <;> simp [flip,site,h]
  have f : total (flip ∘ c) = -total c := by
    rw [total,total,←sum_neg_distrib]; apply sum_congr rfl; intro i _; cases h : c i <;> simp [flip,value,h]
  refine ⟨q,⟨ok.dense,ok.small,by nlinarith,by omega⟩,⟨e.symm ▸ ok.dense,?_,by rw [e,f]; nlinarith,by omega⟩⟩
  intro i; have b := ok.small i
  cases h : c i <;> simp [h,flip,value] at b ⊢ <;> omega

def Close (c : Fin n → Load) := ∀ i j x y, c i = some x → c j = some y → x ≤ y+3

theorem tight {q : ℤ} (a : excess (q+2) c = 0) (b : excess (1-q) (flip ∘ c) = 0) : Close c := by
  intro i j x y hx hy; have := range c q a b i hx; have := range c q a b j hy; omega

def choice (x : ℤ) : Option Bool := if 4 ≤ x then some true else if x ≤ -4 then some false else none

def accepts (s : Bool) (x : ℤ) := if s then 0 < x else x < 0

theorem certify (good : Close c) {x : ℤ} {a : Fin n} (leader : c a = some x) (i) {y} (e : c i = some y) :
    match choice x with
    | some s => accepts s y
    | none => -12 ≤ 2*y ∧ 2*y ≤ 12 := by
  have := good a i _ _ leader e; have := good i a _ _ e leader
  unfold choice; split_ifs <;> simp [accepts] <;> omega

theorem sign (hn : 2 ≤ n) (dense : (n : ℤ) ≤ 2 * size c) (s : Bool)
    (checks : ∀ i x, c i = some x → accepts s x) : if s then 0 < total c else total c < 0 := by
  have pos : 0 < size c := by omega
  cases s with
  | true =>
    apply pos.trans_le; apply sum_le_sum; intro i _
    cases h : c i with
    | none => simp [value,site]
    | some x => have := checks i x h; simp [accepts,value,site] at *; omega
  | false =>
    apply lt_of_le_of_lt _ (neg_neg_of_pos pos)
    rw [size,←sum_neg_distrib]; apply sum_le_sum; intro i _
    cases h : c i with
    | none => simp [value,site]
    | some x => have := checks i x h; simp [accepts,value,site] at *; omega

theorem force (ok : Fit c) (d : ℤ) (nonzero : d ≠ 0) (m : ℕ) (mass : total c = 2^m*d)
    (le : (32:ℤ)*n < 2^m) : False := by
  have hi : total c ≤ ∑ _ : Fin n, (32:ℤ) := sum_le_sum fun i _ => (ok.small i).2
  have lo : (∑ _ : Fin n, (-32:ℤ)) ≤ total c := sum_le_sum fun i _ => (ok.small i).1
  simp at hi lo
  rcases lt_or_gt_of_ne nonzero with neg|pos
  · nlinarith [mul_le_mul_of_nonneg_left (show d ≤ -1 by omega) (by positivity : 0 ≤ (2:ℤ)^m)]
  · nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ d by omega) (by positivity : 0 ≤ (2:ℤ)^m)]

end PopRAM.Leveling

set_option autoImplicit false
namespace PopRAM.Recovery
open Slow
variable {u v n : ℕ}

/-- Each fast site retains enough information to start its own backup. -/
structure Guard (A B : SimProtocol u v) where
  alert : A.Q → Bool
  reset : A.Q → B.Q
  blank : reset A.q₀ = B.q₀
  label : ∀ i, reset (A.ι i) = B.ι i
  keep : ∀ x y, reset (A.δ x y).1 = reset x ∧ reset (A.δ x y).2 = reset y

namespace Guard
variable {A B : SimProtocol u v} (g : Guard A B)
abbrev State (A B : SimProtocol u v) := A.Q ⊕ B.Q

def tick : State A B → State A B → State A B × State A B
  | .inl x,.inl y => if g.alert x || g.alert y then (.inr (g.reset x),.inr (g.reset y))
      else (.inl (A.δ x y).1,.inl (A.δ x y).2)
  | .inl x,.inr y => (.inr (g.reset x),.inr y)
  | .inr x,.inl y => (.inr x,.inr (g.reset y))
  | .inr x,.inr y => (.inr (B.δ x y).1,.inr (B.δ x y).2)

def sim : SimProtocol u v where
  Q := State A B
  δ := g.tick
  ι := Sum.inl ∘ A.ι
  q₀ := .inl A.q₀
  out := Sum.elim A.out B.out

def shadow : State A B → B.Q := Sum.elim g.reset id

theorem initial (lab : Fin n → Option (Fin u)) :
    g.shadow ∘ g.sim.init lab = B.init lab := by
  funext i; change g.shadow ((lab i).elim (.inl A.q₀) (Sum.inl ∘ A.ι)) = (lab i).elim B.q₀ B.ι
  cases lab i with
  | none => exact g.blank
  | some j => exact g.label j

theorem project (c : Fin n → State A B) (p : Pair n) :
    g.shadow ∘ step g.tick c p = g.shadow ∘ c ∨
    g.shadow ∘ step g.tick c p = step B.δ (g.shadow ∘ c) p := by
  cases x : c p.1.1 <;> cases y : c p.1.2
  · left; funext i; simp only [Function.comp_apply,step,x,y,tick]
    split_ifs <;> subst_vars <;> simp [shadow,x,y,g.keep]
  · left; funext i; simp only [Function.comp_apply,step,x,y,tick]; split_ifs <;> subst_vars <;> simp [shadow,x,y]
  · left; funext i; simp only [Function.comp_apply,step,x,y,tick]; split_ifs <;> subst_vars <;> simp [shadow,x,y]
  · right; funext i; simp only [Function.comp_apply,step,x,y,tick]; split_ifs <;> rfl

end Guard
end PopRAM.Recovery

set_option autoImplicit false
namespace PopRAM.Recovery
open Slow Drift

/-- Other transitions may change state but cannot increase the remaining budget.
This is essential when sites that have yet to switch keep running the fast method. -/
structure Gauge {Q : Type} {n : ℕ} (δ : Q → Q → Q × Q) (S : Set (Fin n → Q))
    (I : (Fin n → Q) → Prop) (v : (Fin n → Q) → ℕ) : Prop where
  next : ∀ z, I z → ∀ p, I (step δ z p) ∧ v (step δ z p) ≤ v z
  drops : ∀ z, I z → z ∉ S → ∃ p, v (step δ z p) < v z

open MeasureTheory in
theorem Gauge.bound {Q : Type} {n : ℕ} {δ : Q → Q → Q × Q} {S : Set (Fin n → Q)}
    {I : (Fin n → Q) → Prop} {v : (Fin n → Q) → ℕ} {c} (h : Gauge δ S I v) (hn : 2 ≤ n) (hc : I c) :
    sched n {ω | hit δ c S ω = ⊤} = 0 ∧
      ∫⁻ ω, (hit δ c S ω : ENNReal) ∂sched n ≤ ((n*n*v c : ℕ) : ENNReal) := by
  classical
  let V (z) := denom n * v z
  have dp := positive hn
  have drop (z) (hz : I z) : (∑ p, V (step δ z p)) ≤ denom n * (V z - if z ∈ S then 0 else 1) := by
    have all (p) : V (step δ z p) ≤ V z := by
      apply mul_le_mul_of_nonneg_left _ dp.le; exact_mod_cast (h.next _ hz p).2
    by_cases good : z ∈ S
    · simp only [if_pos good,sub_zero]
      simpa [denom] using (Finset.sum_le_sum (s := Finset.univ) (fun p _ => all p))
    rw [if_neg good,mul_sub,mul_one,le_sub_iff_add_le]
    obtain ⟨q,hq⟩ := h.drops z hz good
    have cmp (p) : V (step δ z p) + (if p = q then denom n else 0) ≤ V z := by
      split
      · subst p; have lt : (v (step δ z q):ℝ)+1 ≤ v z := by exact_mod_cast hq
        simpa [V,mul_add] using mul_le_mul_of_nonneg_left lt dp.le
      · simpa using all p
    simpa only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,denom] using Finset.sum_le_sum (s := Finset.univ) (fun p _ => cmp p)
  obtain ⟨sure,time⟩ := expected hn (fun z hz p => (h.next z hz p).1) hc (V := V)
    (fun _ _ => by unfold V; positivity) drop
  have le : V c ≤ ((n*n*v c : ℕ) : ℝ) := by unfold V; rw [capacity hn]; push_cast; gcongr; linarith
  exact ⟨sure,time.trans (by simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal le)⟩

variable {u v n : ℕ} {B : SimProtocol u v} {out : Fin v → ℕ}

theorem slowMeasure : Gauge (n := n) B.δ (B.Correct out) (Ready B.δ (B.Correct out)) (rank B.δ (B.Correct out)) := by
  have move {z : Fin n → B.Q} (ok : Ready B.δ (B.Correct out) z) (bad : z ∉ B.Correct out) :
      (∃ p, step B.δ z p ≠ z) ∧ ∀ p, step B.δ z p ≠ z →
        Ready B.δ (B.Correct out) (step B.δ z p) ∧ rank B.δ (B.Correct out) (step B.δ z p) < rank B.δ (B.Correct out) z := by
    generalize e : rank B.δ (B.Correct out) z = i
    have w := ok.cert; rw [e] at w
    cases w with
    | done h => contradiction
    | next ex down => exact ⟨ex,fun p hp => ⟨⟨_,down p hp⟩,Nat.lt_succ_of_le (down p hp).bound⟩⟩
  constructor
  · intro z hz p
    by_cases e : step B.δ z p = z
    · rw [e]; exact ⟨hz,le_rfl⟩
    have res := (move hz (fun h => e (frozen z p (h.1 _ _ p.property)))).2 p e
    exact ⟨res.1,res.2.le⟩
  intro z hz bad; obtain ⟨⟨p,hp⟩,all⟩ := move hz bad
  exact ⟨p,(all p hp).2⟩

end PopRAM.Recovery

set_option autoImplicit false
namespace PopRAM.Recovery.Guard
open Slow Drift
variable {u v n : ℕ} {A B : SimProtocol u v} (g : Guard A B) (out : Fin v → ℕ)

abbrev pending (c : Fin n → State A B) := countIn c (fun q => q.isLeft = true)

def on (c : Fin n → State A B) := ∃ i, (c i).isLeft = false

theorem remains (c : Fin n → State A B) (h : on c) (p : Pair n) : on (step g.tick c p) := by
  obtain ⟨i,hi⟩ := h
  refine ⟨i,?_⟩; unfold step; split_ifs <;> subst_vars
  all_goals cases a : c p.1.1 <;> cases b : c p.1.2 <;> simp [a,b,tick] at hi ⊢ <;> assumption

theorem decreases (c : Fin n → State A B) (p : Pair n) :
    pending (step g.tick c p) ≤ pending c ∧
      ((c p.1.1).isLeft = true → (c p.1.2).isLeft = false → pending (step g.tick c p) < pending c) := by
  have ch := changeCount g.tick c p (fun q => q.isLeft = true)
  unfold pending
  cases a : c p.1.1 <;> cases b : c p.1.2 <;> simp [a,b,tick] at ch ⊢
  all_goals try split at ch
  all_goals simp_all <;> omega

theorem allSlow (c : Fin n → State A B) (none : ∀ i, (c i).isLeft = false) :
    c = Sum.inr ∘ (g.shadow ∘ c) := by
  funext i; have e := none i; cases a : c i <;> simp [a,shadow] at e ⊢

theorem terminal (b : Fin n → B.Q) (ok : b ∈ B.Correct out) : Sum.inr ∘ b ∈ g.sim.Correct out := by
  constructor
  · intro i j ne; change g.tick (.inr (b i)) (.inr (b j)) = _; rw [tick,ok.1 i j ne]; rfl
  · exact ok.2

def Tracked (c : Fin n → State A B) := Ready B.δ (B.Correct out) (g.shadow ∘ c)
noncomputable def debt (c : Fin n → State A B) := rank B.δ (B.Correct out) (g.shadow ∘ c)

theorem shadowStep (c : Fin n → State A B) (ok : g.Tracked out c) (p : Pair n) :
    g.Tracked out (step g.tick c p) ∧ g.debt out (step g.tick c p) ≤ g.debt out c := by
  unfold Tracked debt
  rcases g.project c p with e|e <;> rw [e]
  · exact ⟨ok,le_rfl⟩
  exact slowMeasure.next _ ok p

noncomputable def left (c : Fin n → State A B) := g.debt out c + pending c

theorem recovery : Gauge (n := n) g.tick (g.sim.Correct out) (fun c => g.Tracked out c ∧ on c) (g.left out) := by
  constructor
  · rintro z ⟨hz,sw⟩ p
    obtain ⟨ok,le⟩ := g.shadowStep out z hz p
    exact ⟨⟨ok,g.remains z sw p⟩,Nat.add_le_add le (g.decreases z p).1⟩
  rintro z ⟨hz,sw⟩ bad
  by_cases some : ∃ i, (z i).isLeft = true
  · obtain ⟨i,hi⟩ := some; obtain ⟨j,hj⟩ := sw
    have ne : i ≠ j := by rintro rfl; simp [hi] at hj
    let p : Pair n := ⟨(i,j),ne⟩
    exact ⟨p,Nat.add_lt_add_of_le_of_lt (g.shadowStep out z hz p).2 ((g.decreases z p).2 hi hj)⟩
  push Not at some
  have e := g.allSlow z (fun i => by simpa using some i)
  have miss : g.shadow ∘ z ∉ B.Correct out := fun h => bad (e.symm ▸ g.terminal out _ h)
  obtain ⟨p,hp⟩ := slowMeasure.drops _ hz miss
  have proj : g.shadow ∘ step g.tick z p = step B.δ (g.shadow ∘ z) p := by
    conv_lhs => rw [e]
    funext i; simp only [Function.comp_apply,step,tick]; split_ifs <;> rfl
  refine ⟨p,Nat.add_lt_add_of_lt_of_le ?_ (g.decreases z p).1⟩
  unfold debt; rw [proj]; exact hp

end PopRAM.Recovery.Guard

set_option autoImplicit false
namespace PopRAM.Recovery.Guard
open Slow Drift
variable {u v n : ℕ} {A B : SimProtocol u v} (g : Guard A B) (out : Fin v → ℕ)

abbrev onlyA (B : SimProtocol u v) (a : Fin n → A.Q) : Fin n → State A B := Sum.inl ∘ a

def trip (a : Fin n → A.Q) := ∃ i, g.alert (a i) = true

theorem liftStart (lab : Fin n → Option (Fin u)) : g.sim.init lab = onlyA (A := A) B (A.init lab) := by
  funext i; simp only [SimProtocol.init,onlyA,Function.comp_apply]; cases lab i <;> rfl

theorem liftStep (a : Fin n → A.Q) (p : Pair n)
    (safe : ¬(g.alert (a p.1.1) || g.alert (a p.1.2)) = true) :
    step g.tick (onlyA (A := A) B a) p = onlyA (A := A) B (step A.δ a p) := by
  funext i; simp only [onlyA,Function.comp_apply,step,tick,if_neg safe]; split_ifs <;> rfl

theorem liftAlarm (a : Fin n → A.Q) (p : Pair n)
    (alert : (g.alert (a p.1.1) || g.alert (a p.1.2)) = true) :
    on (step g.tick (onlyA (A := A) B a) p) := by
  exact ⟨p.1.1,by simp [step,onlyA,tick,alert]⟩

theorem untripped (a : Fin n → A.Q) (ok : ¬g.trip a) (i j) : ¬(g.alert (a i) || g.alert (a j)) = true := by
  rw [Bool.or_eq_true]; exact fun e => e.elim (fun h => ok ⟨i,h⟩) (fun h => ok ⟨j,h⟩)

theorem liftGood (a : Fin n → A.Q) (ok : ¬g.trip a) (good : a ∈ A.Correct out) :
    onlyA (A := A) B a ∈ g.sim.Correct out := by
  constructor
  · intro i j ne
    change g.tick (.inl (a i)) (.inl (a j)) = _
    rw [tick,if_neg (g.untripped a ok i j),good.1 i j ne]; rfl
  · exact good.2

theorem liftRun (lab : Fin n → Option (Fin u)) (ω : ℕ → Pair n) (t : ℕ)
    (safe : ∀ i < t, ¬g.trip (run A.δ (A.init lab) ω i)) :
    run g.sim.δ (g.sim.init lab) ω t = onlyA (A := A) B (run A.δ (A.init lab) ω t) := by
  induction t with
  | zero => exact g.liftStart lab
  | succ t ih =>
    rw [run,ih (fun i hi => safe i (by omega)),run]; exact g.liftStep _ _ (g.untripped _ (safe _ (by omega)) _ _)

theorem inherits (lab : Fin n → Option (Fin u)) (t : ℕ) :
    sched n {ω | (t : ℕ∞) < hit g.sim.δ (g.sim.init lab) (g.sim.Correct out) ω} ≤
    sched n {ω | ¬∃ i ≤ t, run A.δ (A.init lab) ω i ∈ A.Correct out ∧
      ∀ j ≤ i, ¬g.trip (run A.δ (A.init lab) ω j)} := by
  apply MeasureTheory.measure_mono
  rintro ω late ⟨i,le,ok,safe⟩
  apply (tailHit _ _ _ _ _).mp late i le
  rw [g.liftRun _ _ _ (fun j hj => safe j hj.le)]
  exact g.liftGood out _ (safe i le_rfl) ok

end PopRAM.Recovery.Guard

set_option autoImplicit false
namespace PopRAM.Recovery.Guard
open Slow Drift
variable {u v n : ℕ} {A B : SimProtocol u v} (g : Guard A B) (out : Fin v → ℕ)
    {I : (Fin n → A.Q) → Prop} {f : (Fin n → A.Q) → ℕ}

abbrev original (c : Fin n → State A B) : Fin n → A.Q := Sum.elim id (fun _ => A.q₀) ∘ c

theorem startMode (c : Fin n → State A B) (h : ¬on c) : c = onlyA (A := A) B (original c) := by
  funext i; have hi : (c i).isLeft ≠ false := fun e => h ⟨i,e⟩
  cases a : c i <;> simp [original,onlyA,a] at hi ⊢

def Active (I : (Fin n → A.Q) → Prop) (c : Fin n → State A B) :=
  g.Tracked out c ∧ (on c ∨ I (original c))

open scoped Classical in
noncomputable def pre (f : (Fin n → A.Q) → ℕ) (c : Fin n → State A B) :=
  if on c then 0 else f (original c) + 1

noncomputable def total (f : (Fin n → A.Q) → ℕ) (c : Fin n → State A B) := pre f c + g.left out c

theorem left_le (c : Fin n → State A B) (hc : g.Tracked out c) (p : Pair n) :
    g.left out (step g.tick c p) ≤ g.left out c := Nat.add_le_add (g.shadowStep out c hc p).2 (g.decreases c p).1

theorem unlift (c : Fin n → State A B) (p : Pair n) (old : ¬on c) (new : ¬on (step g.tick c p)) :
    original (step g.tick c p) = step A.δ (original c) p := by
  have safe : ¬(g.alert (original c p.1.1) || g.alert (original c p.1.2)) = true := by
    intro e; apply new; conv => arg 1; arg 2; rw [startMode c old]
    exact g.liftAlarm _ _ e
  have eq := g.liftStep (original c) p safe
  rw [←startMode c old] at eq; rw [eq]; rfl

theorem combined (hn : 2 ≤ n) (fast : Gauge A.δ (A.Correct out ∪ {a | g.trip a}) I f) :
    Gauge g.tick (g.sim.Correct out) (g.Active out I) (g.total out f) := by
  classical
  constructor
  · rintro c ⟨hc,mode⟩ p
    have tr := (g.shadowStep out c hc p).1
    have le := g.left_le out c hc p
    by_cases new : on (step g.tick c p)
    · exact ⟨⟨tr,Or.inl new⟩,Nat.add_le_add (by simp [pre,new]) le⟩
    have h : ¬on c := fun e => new (g.remains _ e p)
    have fastStep := fast.next _ (mode.resolve_left h) p
    rw [←g.unlift c p h new] at fastStep
    exact ⟨⟨tr,Or.inr fastStep.1⟩,Nat.add_le_add (by simpa [pre,h,new] using fastStep.2) le⟩
  rintro c ⟨hc,mode⟩ bad
  by_cases h : on c
  · obtain ⟨p,lt⟩ := (g.recovery out).drops c ⟨hc,h⟩ bad
    exact ⟨p,Nat.add_lt_add_of_le_of_lt (by simp [pre,g.remains c h p]) lt⟩
  have find : ∃ p, pre f (step g.tick c p) < pre f c := by
    by_cases alarm : g.trip (original c)
    · obtain ⟨i,e⟩ := alarm
      let j : Fin n := if i.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
      have ne : i ≠ j := by unfold j; split <;> simp [Fin.ext_iff] <;> omega
      let p : Pair n := ⟨(i,j),ne⟩
      have fired := g.liftAlarm (original c) p (Bool.or_eq_true_iff.mpr (.inl e))
      rw [←startMode c h] at fired
      exact ⟨p,by simp [pre,h,fired]⟩
    have fail : original c ∉ A.Correct out ∪ {a | g.trip a} := by
      intro ok; have good := g.liftGood out (original c) alarm (ok.resolve_right alarm)
      rw [←startMode c h] at good; exact bad good
    obtain ⟨p,hp⟩ := fast.drops _ (mode.resolve_left h) fail
    refine ⟨p,?_⟩
    by_cases new : on (step g.tick c p)
    · simp [pre,h,new]
    simpa [pre,h,new,g.unlift c p h new] using hp
  obtain ⟨p,lt⟩ := find
  exact ⟨p,Nat.add_lt_add_of_lt_of_le lt (g.left_le out c hc p)⟩

end PopRAM.Recovery.Guard

set_option autoImplicit false
open MeasureTheory
namespace PopRAM.Recovery
open Slow Drift
variable {Q : Type} {n : ℕ} {δ : Q → Q → Q × Q} {S : Set (Fin n → Q)}
    {I : (Fin n → Q) → Prop} {v : (Fin n → Q) → ℕ} {c z : Fin n → Q}

theorem Gauge.trail (g : Gauge δ S I v) (h : I c) (path : Reachable δ c z) : I z ∧ v z ≤ v c := by
  induction path with
  | refl => exact ⟨h,le_rfl⟩
  | tail _ e ih =>
    obtain ⟨p,rfl⟩ := e
    have next := g.next _ ih.1 p
    exact ⟨next.1,next.2.trans ih.2⟩

theorem Gauge.residual (g : Gauge δ S I v) (hn : 2 ≤ n) (h : I c) {k} (budget : v c ≤ k)
    (z : Fin n → Q) (path : Reachable δ c z) :
    ∫⁻ ω, (hit δ z S ω : ENNReal) ∂sched n ≤ ((n*n*k : ℕ) : ENNReal) := by
  obtain ⟨ok,le⟩ := g.trail h path
  exact (g.bound hn ok).2.trans (by exact_mod_cast Nat.mul_le_mul_left (n*n) (le.trans budget))

namespace Guard
variable {u t : ℕ} {A B : SimProtocol u t} (g : Guard A B) (out : Fin t → ℕ)
    {J : (Fin n → A.Q) → Prop} {f : (Fin n → A.Q) → ℕ}

theorem safeStart (lab : Fin n → Option (Fin u)) (ok : J (A.init lab)) {k}
    (proof : Work B.δ (B.Correct out) k (B.init lab)) :
    g.Active out J (g.sim.init lab) ∧ g.total out f (g.sim.init lab) ≤ f (A.init lab) + 1 + (k+n) := by
  classical
  have eq : original (g.sim.init lab) = A.init lab := by rw [g.liftStart]; rfl
  have b : g.debt out (g.sim.init lab) ≤ k := by unfold Guard.debt; rw [g.initial]; exact proof.bound
  have count : pending (g.sim.init lab) ≤ n := by unfold pending countIn; exact (Finset.card_filter_le ..).trans (by simp)
  refine ⟨⟨?_,Or.inr (eq.symm ▸ ok)⟩,Nat.add_le_add ?_ (Nat.add_le_add b count)⟩
  · unfold Guard.Tracked; rw [g.initial]; exact ⟨k,proof⟩
  · unfold pre; split
    · omega
    · rw [eq]

theorem stable (hn : 2 ≤ n) (lab : Fin n → Option (Fin u)) (ok : J (A.init lab)) {k l : ℕ}
    (fast : Gauge A.δ (A.Correct out ∪ {a | g.trip a}) J f) (low : f (A.init lab) ≤ l)
    (proof : Work B.δ (B.Correct out) k (B.init lab)) :
    let p := g.sim
    sched n {ω | hit p.δ (p.init lab) (p.Correct out) ω = ⊤} = 0 ∧
    ∀ z, Reachable p.δ (p.init lab) z → ∫⁻ ω, (hit p.δ z (p.Correct out) ω : ENNReal) ∂sched n ≤
      ((n*n*(l+1+(k+n)) : ℕ) : ENNReal) := by
  obtain ⟨initial,cap⟩ := g.safeStart (f := f) out lab ok proof
  have both := g.combined out hn fast
  exact ⟨(both.bound hn initial).1,both.residual hn initial (cap.trans (by omega))⟩

end Guard
end PopRAM.Recovery

set_option autoImplicit false
open MeasureTheory
namespace PopRAM.Drift
variable {n : ℕ}

def suffix (s : ℕ) (ω : ℕ → Pair n) (i : ℕ) := ω (s+i)

/-- The test may depend arbitrarily on the observed configuration, but must have a
uniform probability bound on fresh schedules. No union bound over configurations. -/
theorem fresh {Q : Type} (hn : 2 ≤ n) (δ : Q → Q → Q × Q) (c : Fin n → Q)
    (s : ℕ) (E : (Fin n → Q) → Set (ℕ → Pair n)) (hm : ∀ z, MeasurableSet (E z)) (p : ℝ)
    (limit : ∀ z, (sched n).real (E z) ≤ p) :
    (sched n).real {ω | suffix s ω ∈ E (run δ c ω s)} ≤ p := by
  classical
  let μ := sched n
  have inst := probability hn
  have law : (μ.prod μ).map (splice s) = μ := by unfold μ; rw [sched,dif_pos hn]; exact spliceLaw _ _
  have shift : μ.map (suffix s) = μ := by
    unfold μ; rw [sched,dif_pos hn]; exact Measure.map_infinitePi_infinitePi_of_inj (by intro i j (h : s+i=s+j); omega)
  have meas : Measurable (suffix (n := n) s) := by unfold suffix; fun_prop
  let U (z) := event δ c {z} s
  have eq (uv : (ℕ → Pair n) × (ℕ → Pair n)) (i : ℕ) (le : i ≤ s) :
      run δ c (splice s uv) i = run δ c uv.1 i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [run,run,ih (by omega)]; simp [splice,show i < s by omega]
  have one (z) : μ.real (U z ∩ suffix s ⁻¹' E z) ≤ μ.real (U z)*p := by
    have pre : splice s ⁻¹' (U z ∩ suffix s ⁻¹' E z) = (U z) ×ˢ (suffix s ⁻¹' E z) := by
      ext uv; have tail : suffix s (splice s uv) = suffix s uv.2 := by funext i; simp [suffix,splice]
      simp [U,event,eq uv s le_rfl,tail]
    apply le_trans _ (mul_le_mul_of_nonneg_left (limit z) measureReal_nonneg)
    apply le_of_eq
    have hm' := (measurableEvent δ c {z} s).inter (meas (hm z))
    have a := Measure.map_apply (spliceMeas (X := Pair n) s) hm' (μ := μ.prod μ)
    rw [law,pre,Measure.prod_prod,←Measure.map_apply meas (hm z),shift] at a
    exact (congrArg ENNReal.toReal a).trans ENNReal.toReal_mul
  have finite (t : ℕ) : ∃ A : Finset (Fin n → Q), ∀ ω, run δ c ω t ∈ A := by
    induction t with
    | zero => exact ⟨{c},fun _ => Finset.mem_singleton_self _⟩
    | succ k ih =>
      obtain ⟨A,h⟩ := ih
      refine ⟨(A ×ˢ (Finset.univ : Finset (Pair n))).image (fun z => step δ z.1 z.2),?_⟩
      intro ω; exact Finset.mem_image.mpr ⟨(run δ c ω k,ω k),Finset.mem_product.mpr ⟨h ω,Finset.mem_univ _⟩,rfl⟩
  obtain ⟨A,hA⟩ := finite s
  have cover : {ω | suffix s ω ∈ E (run δ c ω s)} ⊆ ⋃ z : ↥A, U z.val ∩ suffix s ⁻¹' E z.val :=
    fun ω h => Set.mem_iUnion.mpr ⟨⟨_,hA ω⟩, rfl,h⟩
  have sum : ∑ z : ↥A, μ.real (U z.val) = 1 := by
    have dis : Pairwise (Function.onFun Disjoint (fun z : ↥A => U z.val)) := by
      intro i j ne; exact Set.disjoint_left.mpr (fun ω a b => ne (Subtype.ext ((show run δ c ω s = i.val from a).symm.trans b)))
    have un : (⋃ z : ↥A, U z.val) = Set.univ := Set.eq_univ_of_forall fun ω => Set.mem_iUnion.mpr ⟨⟨_,hA ω⟩,rfl⟩
    rw [←measureReal_iUnion_fintype dis (fun _ => measurableEvent ..),un]; exact probReal_univ
  apply (measureReal_mono cover (measure_ne_top _ _)).trans
  apply (measureReal_iUnion_fintype_le _).trans
  simpa only [←Finset.sum_mul,sum,one_mul] using (Finset.sum_le_sum (s := Finset.univ) (fun (z : ↥A) _ => one z.val))

end PopRAM.Drift

set_option autoImplicit false
open MeasureTheory
namespace PopRAM.Drift

variable {n : ℕ} {X : Type}

/-- A path may be killed when it makes a losing wager. The payoff is a test of its last state. -/
def wager (move : X → Pair n → X) (accept : X → Pair n → Prop) (goal : X → Prop) (c : X) :
    ℕ → Set (ℕ → Pair n)
  | 0 => {ω | goal c}
  | t+1 => {ω | accept c (ω 0) ∧ tail ω ∈ wager move accept goal (move c (ω 0)) t}

variable (move : X → Pair n → X) (accept : X → Pair n → Prop) (goal : X → Prop)

private theorem wagerUnion (c : X) (t) : wager move accept goal c (t+1) =
    ⋃ p : Pair n, block {p} {ω | accept c p ∧ ω ∈ wager move accept goal (move c p) t} := by
  ext ω; simp [wager,block]

theorem wagerMeas (c : X) (t : ℕ) : MeasurableSet (wager move accept goal c t) := by
  induction t generalizing c with
  | zero => by_cases h : goal c <;> simp [h,wager]
  | succ t ih =>
    rw [wagerUnion]; apply MeasurableSet.iUnion; intro p
    apply blockMeas MeasurableSet.of_discrete
    by_cases h : accept c p <;> simp [h,ih]

open scoped Classical in
theorem betting (hn : 2 ≤ n) (V : X → ℝ) (nonneg : ∀ c, 0 ≤ V c) (pay : ∀ c, goal c → 1 ≤ V c)
    (fair : ∀ c, (∑ p, if accept c p then V (move c p) else 0) ≤ denom n * V c) (c : X) (t : ℕ) :
    (sched n).real (wager move accept goal c t) ≤ V c := by
  classical
  have inst := probability hn
  induction t generalizing c with
  | zero =>
    by_cases h : goal c
    · simpa [wager,h] using pay c h
    · simpa [wager,h] using nonneg c
  | succ t ih =>
    let μ := (pairPMF n hn).toMeasure
    let P := Measure.infinitePi (fun _ : ℕ => μ)
    have law : sched n = P := dif_pos hn
    have atom (p : Pair n) : μ.real {p} = (denom n)⁻¹ := by
      let : Nonempty (Pair n) := ⟨p⟩
      simp only [measureReal_def,μ,pairPMF,PMF.toMeasure_uniformOfFintype_apply _ MeasurableSet.of_discrete]
      simp [denom]
    rw [wagerUnion,law]
    apply (measureReal_iUnion_fintype_le _).trans
    calc
      _ ≤ ∑ p, (denom n)⁻¹ * (if accept c p then V (move c p) else 0) := by
        apply Finset.sum_le_sum; intro p _; by_cases h : accept c p
        · simp only [if_pos h,h,true_and,Set.setOf_mem_eq]
          have e := blockLaw μ (MeasurableSet.of_discrete (s := ({p} : Set (Pair n)))) (wagerMeas move accept goal (move c p) t)
          have a := ih (move c p); rw [law] at a
          rw [←atom]; apply le_of_eq_of_le _ (mul_le_mul_of_nonneg_left a (measureReal_nonneg (μ := μ) (s := {p})))
          exact (congrArg ENNReal.toReal e).trans ENNReal.toReal_mul
        · simp [h,block]
      _ ≤ _ := by rw [←Finset.mul_sum,inv_mul_le_iff₀ (positive hn)]; exact fair c

def reverse (p : Pair n) : Pair n := ⟨(p.1.2,p.1.1),p.property.symm⟩

theorem paired (f : Pair n → ℝ) (v : ℝ) (h : ∀ p, f p + f (reverse p) ≤ 2*v) :
    ∑ p, f p ≤ denom n * v := by
  let e : Pair n ≃ Pair n := ⟨reverse,reverse,fun _ => rfl,fun _ => rfl⟩
  have r : ∑ p, f (reverse p) = ∑ p, f p := Equiv.sum_comp e f
  have le := Finset.sum_le_sum (s := Finset.univ) (fun p _ => h p)
  rw [Finset.sum_add_distrib,r,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at le
  unfold denom; linarith

end PopRAM.Drift

set_option autoImplicit false
open MeasureTheory
namespace PopRAM.Toss
open Drift
variable {n R : ℕ} {X : Type}

/-- The stage calendar must not inspect orientation. Two simultaneous samples
from a specified pair are in the same stage and have opposite bits. -/
structure Game (n R : ℕ) (X : Type) where
  move : X → Pair n → X
  count : X → ℕ
  pick : X → Pair n → Option (Fin R × Bool)
  both : X → Pair n → Bool
  same : ∀ c p, both c (reverse p) = both c p
  opp : ∀ c p, pick c (reverse p) = (pick c p).map (fun x => (x.1,!x.2))
  add : ∀ c p, both c p = false → count (move c p) = count c + (pick c p).isSome.toNat

namespace Game
variable (g : Game n R X)

def allow (w : Fin R → Bool) (c : X) (p : Pair n) : Prop :=
  g.both c p = false ∧ ∀ i b, g.pick c p = some (i,b) → w i = b

def done (c : X) := g.count c = R+R

noncomputable def price (c : X) : ℝ := 2^(g.count c) / 2^(R+R)

open scoped Classical in
theorem fair (w : Fin R → Bool) (c : X) :
    (∑ p, if g.allow w c p then g.price (g.move c p) else 0) ≤ denom n * g.price c := by
  apply paired; intro p
  by_cases e : g.both c p = false
  · have rev := (g.same c p).trans e
    have r := g.add c (reverse p) rev
    rw [g.opp] at r
    simp only [price,g.add c p e,r,allow,g.opp,e,rev,true_and]
    cases h : g.pick c p with
    | none => simp; linarith
    | some q =>
      obtain ⟨i,b⟩ := q; cases b <;> cases eq : w i <;> simp [eq,pow_succ] <;> field_simp <;> linarith
  · have rev : ¬g.both c (reverse p) = false := by rw [g.same]; exact e
    rw [if_neg (fun h => e h.1),if_neg (fun h => rev h.1),add_zero]; unfold price; positivity

theorem chance (hn : 2 ≤ n) (c : X) (start : g.count c = 0) (t) :
    (sched n).real (⋃ w, wager g.move (g.allow w) g.done c t) ≤ 1/(2:ℝ)^R := by
  have inst := probability hn
  apply (measureReal_iUnion_fintype_le _).trans
  have one (w : Fin R → Bool) := betting g.move (g.allow w) g.done hn g.price
    (fun _ => by unfold price; positivity) (by intro x h; simp [price,show g.count x = R+R from h]) (g.fair w) c t
  apply (Finset.sum_le_sum (s := Finset.univ) (fun w _ => one w)).trans
  simp [price,start,Fintype.card_fun,pow_add] <;> field_simp

end Game
end PopRAM.Toss

set_option autoImplicit false
namespace PopRAM.Toss
open Drift

structure Meter where
  epoch : ℕ
  ticks : ℕ
  deriving DecidableEq

namespace Meter
variable {n R D : ℕ} {c : Fin n → Meter} {p : Pair n}

def seed : Meter := ⟨0,0⟩

def proposal (D : ℕ) (x : Meter) := if D ≤ x.ticks+1 then x.epoch+1 else x.epoch

def target (D : ℕ) (x y : Meter) := max (proposal D x) (proposal D y)

def advance (x : Meter) (r : ℕ) : Meter := if x.epoch < r then ⟨r,0⟩ else ⟨x.epoch,x.ticks+1⟩

def tick (D : ℕ) (x y : Meter) := (advance x (target D x y),advance y (target D x y))

abbrev go (D : ℕ) (c : Fin n → Meter) (p : Pair n) := step (tick D) c p

theorem flip (D : ℕ) (c : Fin n → Meter) (p : Pair n) : go D c (reverse p) = go D c p := by
  funext i; simp only [go,reverse,step,tick,target,max_comm (proposal D (c p.val.2))]; split_ifs <;> try rfl
  all_goals exact False.elim (p.property (by subst_vars; simp_all))

theorem next (D : ℕ) (c : Fin n → Meter) (p : Pair n) (i : Fin n) :
    go D c p i = if i = p.1.1 ∨ i = p.1.2 then advance (c i) (target D (c p.1.1) (c p.1.2)) else c i := by
  simp only [go,step,tick]; split_ifs <;> subst_vars <;> simp_all

theorem monotone (D : ℕ) (c : Fin n → Meter) (p : Pair n) (i : Fin n) : (c i).epoch ≤ (go D c p i).epoch := by
  rw [next]; unfold advance; split_ifs <;> simp <;> omega

theorem contact {i : Fin n} (h : (c i).epoch < (go D c p i).epoch) : i = p.1.1 ∨ i = p.1.2 := by
  by_contra off; rw [next,if_neg off] at h; omega

def number (R : ℕ) (c : Fin n → Meter) (i : Fin n) := min R (c i).epoch

abbrev rise (D R : ℕ) (c : Fin n → Meter) (p : Pair n) (i : Fin n) := number R c i < number R (go D c p) i


def sample (D R : ℕ) (c : Fin n → Meter) (p : Pair n) (i : Fin n) : Option (Fin R × Bool) :=
  if h : rise D R c p i then some (⟨(c i).epoch,by unfold rise number at h; omega⟩,decide (i = p.1.1)) else none

theorem sampleFlip (D R : ℕ) (c : Fin n → Meter) (p : Pair n) (i : Fin n) :
    sample D R c (reverse p) i = (sample D R c p i).map (fun x => (x.1,!x.2)) := by
  unfold sample rise; simp only [flip]
  split
  · rename_i h; unfold number at h
    have inc : (c i).epoch < (go D c p i).epoch := by omega
    rcases contact inc with e|e <;> simp [reverse,e,p.property,p.property.symm]
  · rfl

/-- Kill a trajectory if it skips a flip or gives the same two contenders a
simultaneous sample. Only paths where their full strings coincide are needed. -/
def kill (D R : ℕ) (a b : Fin n) (c : Fin n → Meter) (p : Pair n) : Bool :=
  decide ((rise D R c p a ∧ rise D R c p b) ∨ number R c a + 1 < number R (go D c p) a ∨
    number R c b + 1 < number R (go D c p) b)

def game (D R : ℕ) (a b : Fin n) : Game n R (Fin n → Meter) where
  move := go D
  count := fun c => number R c a + number R c b
  pick := fun c p => (sample D R c p a).or (sample D R c p b)
  both := kill D R a b
  same := by intro c p; apply Bool.eq_iff_iff.mpr; simp only [kill,decide_eq_true_eq,rise,flip]
  opp := by intro c p; rw [sampleFlip,sampleFlip]; cases sample D R c p a <;> rfl
  add := by
    intro c p ok
    simp only [kill,decide_eq_false_iff_not,rise] at ok
    have ma : number R c a ≤ number R (go D c p) a := min_le_min_left _ (monotone D c p a)
    have mb : number R c b ≤ number R (go D c p) b := min_le_min_left _ (monotone D c p b)
    by_cases x : rise D R c p a <;> by_cases y : rise D R c p b <;>
      simp [sample,x,y] <;> unfold rise at x y <;> omega

end Meter
end PopRAM.Toss

set_option autoImplicit false
open MeasureTheory
namespace PopRAM.Toss.Meter
open Drift
variable {n D R : ℕ} {a b : Fin n} {c : Fin n → Meter} {ω : ℕ → Pair n} {p : Pair n} {t : ℕ}

def Agrees (D : ℕ) (w : Fin R → Bool) (i : Fin n) (c : Fin n → Meter) (p : Pair n) :=
  ∀ k s, sample D R c p i = some (k,s) → w k = s

def Safe (D : ℕ) (c : Fin n → Meter) (p : Pair n) := ∀ i, (go D c p i).epoch ≤ (c i).epoch+1

private theorem allowed {w : Fin R → Bool} (ne : a ≠ b) (safe : Safe D c p)
    (x : Agrees D w a c p) (y : Agrees D w b c p) : (game D R a b).allow w c p := by
  have small (i) : number R (go D c p) i ≤ number R c i + 1 := by have := safe i; unfold number; omega
  have diff : ¬(rise D R c p a ∧ rise D R c p b) := by
    rintro ⟨i,j⟩
    have one {z : Fin n} (r : rise D R c p z) :
        (c z).epoch < (go D c p z).epoch ∧ (c z).epoch < R := by unfold rise number at r; omega
    have ax := contact (one i).1; have by' := contact (one j).1
    have same : (c a).epoch = (c b).epoch := by
      have h (z) (hz : rise D R c p z) : target D (c p.1.1) (c p.1.2) = (c z).epoch + 1 := by
        have lo := (one hz).1; have hi := safe z
        have active := contact lo; rw [next,if_pos active] at hi lo
        unfold advance at hi lo; split at hi <;> simp_all <;> omega
      exact Nat.succ.inj ((h a i).symm.trans (h b j))
    have ax' := x ⟨_,(one i).2⟩ (decide (a = p.1.1)) (by rw [sample,dif_pos i])
    have by'' := y ⟨_,(one j).2⟩ (decide (b = p.1.1)) (by rw [sample,dif_pos j])
    have eq : decide (a = p.1.1) = decide (b = p.1.1) := ax'.symm.trans ((congrArg w (Fin.ext same)).trans by'')
    rcases ax with ha|ha <;> rcases by' with hb|hb <;> simp [ha,hb,p.property,p.property.symm] at ne eq
  constructor
  · change kill D R a b c p = false
    rw [kill,decide_eq_false_iff_not]; exact not_or.mpr ⟨diff,not_or.mpr ⟨(small a).not_gt,(small b).not_gt⟩⟩
  intro k s e
  change (sample D R c p a).or (sample D R c p b) = some (k,s) at e
  cases h : sample D R c p a with
  | none => rw [h] at e; exact y k s e
  | some q => rw [h] at e; exact x k s (h.trans e)

def Matched (D : ℕ) (w : Fin R → Bool) (a b : Fin n) (c : Fin n → Meter) (ω : ℕ → Pair n) (t : ℕ) :=
  (∀ i < t, let z := run (tick D) c ω i
    Safe D z (ω i) ∧ Agrees D w a z (ω i) ∧ Agrees D w b z (ω i)) ∧
    R ≤ (run (tick D) c ω t a).epoch ∧ R ≤ (run (tick D) c ω t b).epoch

theorem ticket {w : Fin R → Bool} (ne : a ≠ b) (match' : Matched D w a b c ω t) :
    ω ∈ wager (game D R a b).move ((game D R a b).allow w) (game D R a b).done c t := by
  induction t generalizing c ω with
  | zero =>
    have ⟨_,ha,hb⟩ := match'
    change number R c a + number R c b = R+R
    exact congrArg₂ (·+·) (min_eq_left ha) (min_eq_left hb)
  | succ t ih =>
    obtain ⟨all,ha,hb⟩ := match'
    obtain ⟨s,x,y⟩ := all 0 (by omega)
    rw [wager]; refine ⟨allowed ne s x y,ih ?_⟩
    have shift (i) : run (tick D) (go D c (ω 0)) (fun j => ω (j+1)) i = run (tick D) c ω (i+1) := by
      induction i with
      | zero => rfl
      | succ i h => rw [run,h]; rfl
    change Matched D w a b (go D c (ω 0)) (fun j => ω (j+1)) t
    unfold Matched; simp only [shift]; exact ⟨fun i h => all (i+1) (by omega),ha,hb⟩

theorem collision (hn : 2 ≤ n) (D R t : ℕ) (ne : a ≠ b) :
    (sched n).real {ω | ∃ w : Fin R → Bool, Matched D w a b (fun _ => seed) ω t} ≤ 1/(2:ℝ)^R := by
  have inst := probability hn
  apply le_trans _ ((game D R a b).chance hn (fun _ => seed) (by simp [game,number,seed]) t)
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro ω ⟨w,h⟩; exact Set.mem_iUnion.mpr ⟨w,ticket ne h⟩

end PopRAM.Toss.Meter

set_option autoImplicit false
namespace PopRAM.Toss.Meter
open Drift Finset
variable {n D : ℕ} {ω : ℕ → Pair n}

abbrev atTime (D : ℕ) (ω : ℕ → Pair n) (t : ℕ) := run (tick D) (fun _ => seed) ω t

def score (D : ℕ) (m : Meter) := D*m.epoch+m.ticks

theorem progress (x y : Meter) (hx : x.ticks < D) :
    score D x < score D (advance x (target D x y)) ∧ (advance x (target D x y)).ticks < D := by
  have le := le_max_left (proposal D x) (proposal D y)
  unfold target advance score
  split
  · rename_i e; have := Nat.mul_le_mul_left D e; rw [Nat.mul_succ] at this; simp; omega
  · rename_i e
    have no : ¬D ≤ x.ticks+1 := by
      intro full; apply e; exact lt_of_lt_of_le (by simp [proposal,full]) le
    simp; omega

theorem speed (hd : 0 < D) (ω : ℕ → Pair n) (t : ℕ) :
    t ≤ ∑ i, score D (atTime D ω t i) ∧ ∀ i, (atTime D ω t i).ticks < D := by
  induction t with
  | zero => exact ⟨Nat.zero_le _,fun _ => hd⟩
  | succ t ih =>
    let c := atTime D ω t; let p := ω t
    have a := progress (c p.1.1) (c p.1.2) (ih.2 _)
    have b := progress (c p.1.2) (c p.1.1) (ih.2 _)
    rw [show target D (c p.1.2) (c p.1.1) = target D (c p.1.1) (c p.1.2) from max_comm _ _] at b
    have e := effects (tick D) c p (score D)
    change t+1 ≤ ∑ i, score D (go D c p i) ∧ ∀ i, (go D c p i).ticks < D
    constructor
    · have lo : t ≤ ∑ i, score D (c i) := ih.1
      simp only [tick] at e; unfold go
      omega
    intro i; unfold go step; split
    · exact a.2
    split
    · exact b.2
    exact ih.2 _

theorem reaches (hd : 0 < D) (hn : 2 ≤ n) (ω : ℕ → Pair n) (r : ℕ) :
    ∃ i, r ≤ (atTime D ω (n*(D*r)) i).epoch := by
  let t := n*(D*r)
  obtain ⟨total,valid⟩ := speed hd ω t
  by_contra! low
  haveI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have strict : (∑ i, score D (atTime D ω t i)) < ∑ _ : Fin n, D*r := by
    apply sum_lt_sum_of_nonempty univ_nonempty
    intro i _; have h := Nat.mul_le_mul_left D (low i); rw [Nat.mul_succ] at h
    unfold score; have := valid i; unfold t at *; omega
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at strict
  exact (not_lt_of_ge total) strict

def bump (x y : ℕ) := (x+1,y+1)

abbrev visits (ω : ℕ → Pair n) (t : ℕ) := run bump (fun _ => 0) ω t

theorem visit (ω : ℕ → Pair n) (t : ℕ) (i : Fin n) :
    visits ω (t+1) i = visits ω t i + if i = (ω t).1.1 ∨ i = (ω t).1.2 then 1 else 0 := by
  unfold visits; rw [run]; unfold step bump; split_ifs <;> subst_vars <;> simp_all

private theorem crowd (hn : 2 ≤ n) (c : Fin n → ℕ) :
    ∑ p : Pair n, (∑ i, (2:ℝ)^step bump c p i) ≤ denom n * ((1+4/(n:ℝ))*(∑ i, (2:ℝ)^c i)) := by
  let f := fun i => (2:ℕ)^(c i)
  have e (p : Pair n) : (∑ i, (2:ℕ)^step bump c p i) = (∑ i, f i) + (f p.1.1 + f p.1.2) := by
    have ef := effects bump c p (fun x => (2:ℕ)^x)
    simp only [bump,pow_succ] at ef; unfold f; omega
  have aux : ∑ p : Pair n, (f p.1.1 + f p.1.2) ≤ 2*n*∑ i, f i := by
    let g := fun p : Fin n × Fin n => f p.1 + f p.2
    have inj : Function.Injective (fun p : Pair n => p.val) := fun _ _ => Subtype.ext
    rw [←sum_image (f := g) (s := univ) inj.injOn]
    apply (sum_le_sum_of_subset (subset_univ _)).trans
    rw [Fintype.sum_prod_type]; simp [g,sum_add_distrib,←mul_sum]; exact le_of_eq (by ring)
  have sum : ∑ p : Pair n, (∑ i, (2:ℕ)^step bump c p i) ≤ Fintype.card (Pair n)*(∑ i, f i)+2*n*∑ i, f i := by
    simp_rw [e]; rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul]; exact Nat.add_le_add_left aux _
  have a : ∑ p : Pair n, (∑ i, (2:ℝ)^step bump c p i) ≤ denom n*(∑ i, (2:ℝ)^c i)+2*n*∑ i, (2:ℝ)^c i := by
    unfold denom; unfold f at sum; exact_mod_cast sum
  apply a.trans; rw [capacity hn]; have n2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have np : (0:ℝ)<n := by linarith
  field_simp; nlinarith [show 0 ≤ ∑ i, (2:ℝ)^c i by positivity]

theorem quick (hn : 2 ≤ n) (D t : ℕ) :
    prob bump (fun _ : Fin n => 0) {c | ∃ i, D ≤ c i} t ≤ Real.exp (t * (4/(n:ℝ))) * (n/(2:ℝ)^D) := by
  let V := fun c : Fin n → ℕ => (∑ i, (2:ℝ)^c i) / 2^D
  rw [←show V (fun _ => 0) = n/(2:ℝ)^D by simp [V]]
  refine fixedTime hn (I := fun _ => True) (fun _ _ _ => trivial) trivial (fun _ _ => by unfold V; positivity) ?_ _ ?_ t
  · rintro c _ ⟨i,h⟩
    apply (one_le_div (by positivity : 0 < (2:ℝ)^D)).mpr
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h).trans (single_le_sum (f := fun j => (2:ℝ)^c j) (fun _ _ => by positivity) (mem_univ i))
  intro c _; unfold V; rw [←sum_div,←mul_div_assoc,←mul_div_assoc]
  exact div_le_div_of_nonneg_right (crowd hn c) (by positivity)

end PopRAM.Toss.Meter

set_option autoImplicit false
namespace PopRAM.Infection
open Drift
variable {n : ℕ}

abbrev infected (c : Fin n → Bool) := Finset.univ.filter fun x => c x = true
abbrev k (c : Fin n → Bool) := (infected c).card

theorem update (c : Fin n → Bool) (p : Pair n) :
    k (step epidemicδ c p) = if p.val.1 ∈ infected c ∧ p.val.2 ∉ infected c then k c+1 else k c := by
  have h := changeCount epidemicδ c p (· = true)
  unfold k infected
  cases a : c p.val.1 <;> cases b : c p.val.2 <;> simp [a,b,epidemicδ,countIn] at h ⊢ <;> omega

theorem closed (c : Fin n → Bool) (h : 1 ≤ k c) (p : Pair n) : 1 ≤ k (step epidemicδ c p) := by
  rw [update]; split <;> omega

theorem cap (c : Fin n → Bool) : k c ≤ n := by simpa using Finset.card_le_univ (infected c)

theorem full (c : Fin n → Bool) : k c = n ↔ ∀ b, c b = true := by
  have eq : k c = n ↔ infected c = Finset.univ := by rw [← Finset.card_eq_iff_eq_univ]; simp [k]
  rw [eq]; simp [infected,Finset.eq_univ_iff_forall]

theorem mass (c : Fin n → Bool) (f : ℝ → ℝ) :
    (∑ p : Pair n, f (k (step epidemicδ c p))) = denom n * f (k c) +
      (k c : ℝ) * (n - (k c : ℝ)) * (f ((k c : ℝ)+1) - f (k c)) := by
  classical
  let B := (infected c)ᶜ
  have size : (B.card : ℝ) = n - (k c : ℝ) := by rw [Finset.card_compl,Fintype.card_fin,Nat.cast_sub (cap c)]
  have dis : ∀ x ∈ infected c, x ∉ B := by simp [B]
  rw [←size,←pairs _ B dis]
  have base : denom n * f (k c) = ∑ _ : Pair n, f (k c) := by simp [denom]
  rw [base,←Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro p _
  rw [update]; simp only [B,Finset.mem_compl]; split <;> push_cast <;> ring

private theorem increment (x : ℝ) (hx : 1 ≤ x) (m : ℕ) :
    x*((x+1)^m-x^m) ≤ 3^m*x^m := by
  have xp : 0 < x := by linarith
  induction m with
  | zero => norm_num
  | succ m ih =>
    calc
      _ = (x+1)*(x*((x+1)^m-x^m)) + x*x^m := by ring
      _ ≤ (2*x)*(3^m*x^m)+x*(3^m*x^m) := by
        have h3 : (1:ℝ) ≤ 3^m := one_le_pow₀ (by norm_num)
        have xp' : x^m ≤ 3^m*x^m := le_mul_of_one_le_left (by positivity) h3
        exact add_le_add (mul_le_mul (by linarith) ih (mul_nonneg xp.le (sub_nonneg.mpr (pow_le_pow_left₀ xp.le (by linarith) m))) (by positivity)) (mul_le_mul_of_nonneg_left xp' xp.le)
      _ = _ := by ring

private noncomputable def earlyFn (n m : ℕ) (x : ℝ) := x^m/(n:ℝ)^m
private noncomputable def lateFn (n : ℕ) (x : ℝ) := n*((n:ℝ)-x)/x

theorem early (hn : 2 ≤ n) (c : Fin n → Bool) (initial : k c = 1) (m t : ℕ) :
    prob epidemicδ c {z | ∀ b, z b = true} t ≤ Real.exp (t*(3^m/(n:ℝ))) * (1/(n:ℝ)^m) := by
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let V := fun z : Fin n → Bool => earlyFn n m (k z)
  have start : V c = 1 / (n:ℝ)^m := by simp [V,earlyFn,initial]
  rw [←start]
  refine fixedTime hn closed initial.ge (fun z _ => by unfold V earlyFn; positivity) ?_ _ ?_ t
  · intro z _ all; change ∀ b, z b = true at all; simp [V,earlyFn,(full z).mpr all,np.ne']
  intro z hz
  have lo : (1:ℝ) ≤ k z := by exact_mod_cast hz
  have hi : (k z:ℝ) ≤ n := by exact_mod_cast cap z
  unfold V; rw [mass,capacity hn]; unfold earlyFn
  have h := mul_le_mul_of_nonneg_left (increment (k z) lo m) (sub_nonneg.mpr hi)
  have h' := h.trans (mul_le_mul_of_nonneg_right (show (n:ℝ) - k z ≤ n - 1 by linarith) (by positivity))
  field_simp; nlinarith [mul_le_mul_of_nonneg_left h' np.le]

theorem late (hn : 2 ≤ n) (c : Fin n → Bool) (initial : k c = 1) (t : ℕ) :
    prob epidemicδ c {z | ¬∀ b, z b = true} t ≤ Real.exp (t*(-1/(2*(n:ℝ)))) * ((n:ℝ)^2) := by
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let V := fun z : Fin n → Bool => lateFn n (k z)
  have start : V c ≤ (n:ℝ)^2 := by simp [V,lateFn,initial]; nlinarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left start (Real.exp_pos _).le)
  refine fixedTime hn closed initial.ge ?_ ?_ _ ?_ t
  · intro z _; have h : (0:ℝ) ≤ n - (k z : ℝ) := sub_nonneg.mpr (by exact_mod_cast cap z)
    unfold V lateFn; positivity
  · intro z hz bad
    have lt : k z < n := lt_of_le_of_ne (cap z) (fun h => bad ((full z).mp h))
    have hi : (k z:ℝ)+1 ≤ n := by exact_mod_cast lt
    have lo : (1:ℝ) ≤ k z := by exact_mod_cast hz
    unfold V lateFn; rw [le_div_iff₀ (by linarith : (0:ℝ) < k z)]; nlinarith
  intro z hz
  have lo : (1:ℝ) ≤ k z := by exact_mod_cast hz
  have hi : (k z:ℝ) ≤ n := by exact_mod_cast cap z
  unfold V; rw [mass,capacity hn]; unfold lateFn
  have kp : (0:ℝ) < k z := by linarith
  have aux : ((n:ℝ)-1)*((k z:ℝ)+1) ≤ 2*n*(k z:ℝ) := by nlinarith
  field_simp; nlinarith [mul_le_mul_of_nonneg_left aux (sub_nonneg.mpr hi)]

end PopRAM.Infection

set_option autoImplicit false
namespace PopRAM.Fine

abbrev Stamp := Bool × ℕ

def update (x y : Stamp) : Stamp × Stamp :=
  ((x.1,if x.1 then max x.2 (y.2+1) else x.2),(y.1,max x.2 y.2))

variable {n : ℕ} {a : Fin n} {c d : Fin n → Stamp}

def seed (a : Fin n) (b : Fin n) : Stamp := (decide (b = a),0)

structure Good (a : Fin n) (c : Fin n → Stamp) : Prop where
  role : ∀ b, (c b).1 = true ↔ b = a
  top : ∀ b, (c b).2 ≤ (c a).2

abbrev tick (c : Fin n → Stamp) (p : Pair n) := step update c p

theorem start (a : Fin n) : Good a (seed a) := ⟨fun _ => by simp [seed],fun _ => le_rfl⟩

theorem grow (c : Fin n → Stamp) (p : Pair n) (b) : (c b).2 ≤ (tick c p b).2 := by
  unfold tick step; split
  · rename_i e; rw [e]; simp [update]; split <;> omega
  · split
    · rename_i e; rw [e]; exact le_max_right _ _
    · exact le_rfl

theorem closed (c : Fin n → Stamp) (h : Good a c) (p : Pair n) : Good a (tick c p) := by
  constructor
  · intro b; rw [←h.role b]; unfold tick step; split_ifs <;> subst_vars <;> rfl
  intro b; by_cases e : b = a
  · subst b; exact le_rfl
  apply le_trans _ (grow c p a)
  unfold tick step; split
  · rename_i eq; rw [←eq]; simp only [update,h.role,if_neg e]; exact h.top b
  · split
    · exact max_le (h.top _) (h.top _)
    · exact h.top b

theorem limit (h : Good a c) (p : Pair n) : (tick c p a).2 ≤ (c a).2 + 1 := by
  have l := h.top p.val.1; have r := h.top p.val.2
  unfold tick step; split_ifs <;> simp [update] <;> (try split_ifs) <;> omega

theorem transmit (p : Pair n) : (c p.val.1).2 ≤ (tick c p p.val.2).2 := by
  simp [tick,step,p.property.symm,update]

theorem dominates (h : Good a c) (k : Good a d) (le : ∀ b, (c b).2 ≤ (d b).2) (p : Pair n) :
    ∀ b, (tick c p b).2 ≤ (tick d p b).2 := by
  intro b; have li := le p.val.1; have lj := le p.val.2; have lb := le b
  unfold tick step; split_ifs <;> (try simp only [update,h.role,k.role]) <;> (try split_ifs) <;> omega

theorem shift (c : Fin n → Stamp) (k : ℕ) (p : Pair n) (b : Fin n) :
    tick (fun i => ((c i).1,(c i).2+k)) p b = ((tick c p b).1,(tick c p b).2+k) := by
  unfold tick step update; split_ifs <;> simp <;> omega

end PopRAM.Fine

set_option autoImplicit false
namespace PopRAM.Fine
open Drift
variable {n : ℕ} {a : Fin n} {c : Fin n → Stamp}

def weight (n : ℕ) (x : Stamp) := n^x.2
def total (c : Fin n → Stamp) := ∑ b, weight n (c b)

private theorem pay (h : Good a c) (p : Pair n) :
    total (tick c p) ≤ total c + (weight n (c p.val.1) + if p.val.1 = a then weight n (c p.val.2)*n else 0) := by
  have eq := effects update c p (weight n)
  have pair : weight n (update (c p.val.1) (c p.val.2)).1 + weight n (update (c p.val.1) (c p.val.2)).2 ≤
      weight n (c p.val.1) + weight n (c p.val.2) +
        (weight n (c p.val.1) + if p.val.1 = a then weight n (c p.val.2)*n else 0) := by
    simp only [weight,update,h.role]
    have split (i j : ℕ) : n^(max i j) ≤ n^i + n^j := by
      rcases le_total i j with e|e
      · rw [max_eq_right e]; omega
      · rw [max_eq_left e]; omega
    have b := split (c p.val.1).2 (c p.val.2).2
    split
    · have u := split (c p.val.1).2 ((c p.val.2).2+1); rw [pow_succ] at u; omega
    · omega
  unfold total tick; omega

private theorem sumCap (f : Fin n × Fin n → ℕ) : (∑ p : Pair n, f p.val) ≤ ∑ i, ∑ j, f (i,j) := by
  rw [←Fintype.sum_prod_type]
  have injective : Function.Injective (fun p : Pair n => p.val) := fun _ _ => Subtype.ext
  rw [←Finset.sum_image (f := f) (s := Finset.univ) injective.injOn]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private theorem average (h : Good a c) :
    ∑ p : Pair n, total (tick c p) ≤ Fintype.card (Pair n) * total c + 2*n*total c := by
  let f := fun p : Fin n × Fin n => weight n (c p.1) + if p.1 = a then weight n (c p.2)*n else 0
  apply (Finset.sum_le_sum (s := Finset.univ) fun p _ => pay h p).trans
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  apply Nat.add_le_add_left
  apply (sumCap f).trans
  simp only [f,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,←Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i j => if i = a then weight n (c j)*n else 0)]
  simp [total,←Finset.sum_mul]; exact le_of_eq (by ring)

private theorem ratio (hn : 2 ≤ n) (h : Good a c) (b : ℝ) (bp : 0 < b) :
    (∑ p, (total (tick c p):ℝ)/b) ≤ denom n * ((1+4/(n:ℝ)) * (total c / b)) := by
  have aux : (∑ p, (total (tick c p):ℝ)) ≤ denom n * total c + 2*(n:ℝ)*total c := by
    unfold denom; exact_mod_cast average h
  rw [←Finset.sum_div,←mul_div_assoc,←mul_div_assoc]; apply div_le_div_of_nonneg_right _ bp.le
  apply aux.trans; rw [capacity hn]
  have n2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have np : (0:ℝ) < n := by linarith
  field_simp; nlinarith [Nat.cast_nonneg (α := ℝ) (total c)]

theorem fast (hn : 2 ≤ n) (a : Fin n) (m T : ℕ) :
    prob update (seed a) {z | m ≤ (z a).2} T ≤ Real.exp ((T:ℝ) * (4/n)) * (n/(n:ℝ)^m) := by
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let V (z : Fin n → Stamp) := (total z:ℝ)/(n:ℝ)^m
  have init : V (seed a) = (n:ℝ)/(n:ℝ)^m := by simp [V,total,weight,seed]
  rw [←init]
  apply fixedTime hn closed (start a) (fun _ _ => by unfold V; positivity) _ _ (fun _ h => ratio hn h _ (by positivity)) T
  intro z _ high; change m ≤ (z a).2 at high
  have fit : n^m ≤ total z := (Nat.pow_le_pow_right (by omega : 0<n) high).trans
    (Finset.single_le_sum (s := Finset.univ) (f := fun b => weight n (z b)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
  apply (one_le_div (by positivity : 0 < (n:ℝ)^m)).mpr; exact_mod_cast fit

end PopRAM.Fine

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
namespace PopRAM.Fine
open Drift
variable {n : ℕ}

def shiftBy (s : ℕ) (ω : ℕ → Pair n) (i : ℕ) := ω (s+i)

theorem shiftProb (hn : 2 ≤ n) (s : ℕ) {E : Set (ℕ → Pair n)} (h : MeasurableSet E) :
    (sched n).real (shiftBy s ⁻¹' E) = (sched n).real E := by
  have measurable : Measurable (shiftBy (n := n) s) := by unfold shiftBy; fun_prop
  have law : (sched n).map (shiftBy s) = sched n := by
    rw [sched,dif_pos hn]; exact Measure.map_infinitePi_infinitePi_of_inj (by intro i j (h : s+i=s+j); omega)
  rw [measureReal_def,←Measure.map_apply measurable h,law]; rfl

theorem restart {Q : Type} (δ : Q → Q → Q × Q) (c : Fin n → Q) (ω : ℕ → Pair n) (s t : ℕ) :
    run δ c ω (s+t) = run δ (run δ c ω s) (shiftBy s ω) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [←Nat.add_assoc,run,ih]; rfl



end PopRAM.Fine

set_option autoImplicit false
namespace PopRAM.Toss.Meter
open Drift Fine
variable {n D r B H s t : ℕ} {ω : ℕ → Pair n}

def Friendly (ω : ℕ → Pair n) (D B H : ℕ) := ∀ s ≤ H,
    (∀ i, visits (shiftBy s ω) (2*B) i < D) ∧
    ∀ i j, run epidemicδ (fun a => decide (a=i)) (shiftBy s ω) B j = true

theorem older (D : ℕ) (ω : ℕ → Pair n) (i) : Monotone fun t => (atTime D ω t i).epoch :=
  monotone_nat_of_le_succ fun _ => monotone _ _ _ _

/-- An epidemic may also carry a payload known to spread only in a particular window. -/
theorem spread {P : ℕ → Fin n → Prop} {a : Fin n} (seeded : P s a)
    (stay : ∀ i, s ≤ i → i < s+B → ∀ b, P i b → P (i+1) b)
    (pass : ∀ i, s ≤ i → i < s+B → P i (ω i).1.1 → P (i+1) (ω i).1.2)
    (done : ∀ j, run epidemicδ (fun b => decide (b=a)) (shiftBy s ω) B j = true) :
    ∀ j, P (s+B) j := by
  have loop (t) (le : t ≤ B) (i) : run epidemicδ (fun b => decide (b=a)) (shiftBy s ω) t i = true → P (s+t) i := by
    induction t generalizing i with
    | zero => intro e; simp [run] at e; subst i; exact seeded
    | succ t ih =>
      have h := ih (by omega)
      intro e; rw [run,step] at e; rw [←Nat.add_assoc]
      have keep (ok : run epidemicδ (fun b => decide (b=a)) (shiftBy s ω) t i = true) :=
        stay (s+t) (by omega) (by omega) i (h i ok)
      split at e
      · rename_i eq; subst i; exact keep e
      split at e
      · rename_i eq; subst i; simp only [epidemicδ,Bool.or_eq_true] at e
        exact e.elim (fun x => pass _ (by omega) (by omega) (h _ x)) keep
      exact keep e
  exact fun j => loop B le_rfl j (done j)

theorem announced (g : Friendly ω D B H) (hs : s ≤ H) (a : Fin n) (seen : r ≤ (atTime D ω s a).epoch) :
    ∀ i, r ≤ (atTime D ω (s+B) i).epoch := by
  apply spread (P := fun t i => r ≤ (atTime D ω t i).epoch) seen _ _ ((g s hs).2 a)
  · intro i _ _ b h; exact h.trans (older D ω b (Nat.le_succ i))
  intro i _ _ h
  let z := atTime D ω i
  let p := ω i
  have le : (z p.1.1).epoch ≤ target D (z p.1.1) (z p.1.2) := by unfold target proposal; split_ifs <;> omega
  change r ≤ (go D z p p.1.2).epoch
  change r ≤ (z p.1.1).epoch at h
  apply h.trans; rw [next,if_pos (Or.inr rfl)]; unfold advance; split <;> simp <;> omega

def First (D : ℕ) (ω : ℕ → Pair n) (r s : ℕ) :=
  (∃ i, r ≤ (atTime D ω s i).epoch) ∧ ∀ t < s, ∀ i, (atTime D ω t i).epoch < r

theorem First.reset (first : First D ω r s) (i) :
    (atTime D ω s i).epoch < r ∨ ((atTime D ω s i).epoch = r ∧ (atTime D ω s i).ticks = 0) := by
  cases s with
  | zero => simp [atTime,run,seed]; omega
  | succ s =>
    let z := atTime D ω s
    have old : ∀ j, (z j).epoch < r := first.2 s (by omega)
    have le : target D (z (ω s).1.1) (z (ω s).1.2) ≤ r := by
      have := old (ω s).1.1; have := old (ω s).1.2; unfold target proposal; split_ifs <;> omega
    have := old i
    change (go D z (ω s) i).epoch < r ∨ ((go D z (ω s) i).epoch = r ∧ (go D z (ω s) i).ticks = 0)
    rw [next]; unfold advance; split_ifs <;> (try dsimp only) <;> omega

theorem First.hold (first : First D ω r s) (g : Friendly ω D B H) (hs : s ≤ H) (t : ℕ) (le : t ≤ 2*B) :
    ∀ i, (atTime D ω (s+t) i).epoch ≤ r := by
  let d := shiftBy s ω
  have low (l : ℕ) (lt : l ≤ 2*B) (i) : visits d l i < D := by
    have mono : Monotone fun j => visits d j i := monotone_nat_of_le_succ fun j => by rw [visit]; omega
    exact (mono lt).trans_lt ((g s hs).1 i)
  have main (l) (hl : l ≤ 2*B) : ∀ i, (atTime D ω (s+l) i).epoch < r ∨
      ((atTime D ω (s+l) i).epoch = r ∧ (atTime D ω (s+l) i).ticks ≤ visits d l i) := by
    induction l with
    | zero => intro i; simpa [visits,run] using first.reset i
    | succ l ih =>
      let z := atTime D ω (s+l); let p := d l
      have old (i) : (z i).epoch < r ∨ ((z i).epoch = r ∧ (z i).ticks ≤ visits d l i) := ih (by omega) i
      have prop (i) (active : i = p.1.1 ∨ i = p.1.2) : proposal D (z i) ≤ r := by
        have v := low (l+1) hl i; rw [visit,if_pos active] at v
        have := old i; unfold proposal; split <;> omega
      have bound : target D (z p.1.1) (z p.1.2) ≤ r := max_le (prop _ (.inl rfl)) (prop _ (.inr rfl))
      intro i; rw [←Nat.add_assoc]
      change (go D z p i).epoch < r ∨ ((go D z p i).epoch = r ∧ (go D z p i).ticks ≤ visits d (l+1) i)
      have := old i; rw [visit,next]; unfold advance; change _ ∨ (_ ∧ _ ≤ _ + if i = p.1.1 ∨ i = p.1.2 then 1 else 0)
      split_ifs <;> simp <;> omega
  intro i; have := main t le i; omega

end PopRAM.Toss.Meter

set_option autoImplicit false
namespace PopRAM.Toss.Meter
variable {n D B H r s t : ℕ} {ω : ℕ → Pair n}

theorem firstBy (seen : ∃ i, r ≤ (atTime D ω t i).epoch) : ∃ s ≤ t, First D ω r s := by
  classical
  have ex : ∃ j, ∃ i, r ≤ (atTime D ω j i).epoch := ⟨t,seen⟩
  refine ⟨Nat.find ex,Nat.find_min' ex seen,Nat.find_spec ex,?_⟩
  intro l lt i; exact lt_of_not_ge fun ge => Nat.find_min ex lt ⟨i,ge⟩

theorem First.start (first : First D ω r s) (g : Friendly ω D B H) (hs : s ≤ H) :
    ∀ j, r ≤ (atTime D ω (s+B) j).epoch := by
  obtain ⟨i,h⟩ := first.1; exact announced g hs i h

theorem First.window (first : First D ω r s) (g : Friendly ω D B H) (hs : s ≤ H)
    (lo : s+B ≤ t) (hi : t ≤ s+2*B) : ∀ j, (atTime D ω t j).epoch = r := by
  intro j; have b := first.hold g hs (t-s) (by omega) j
  rw [Nat.add_sub_of_le (by omega)] at b
  exact le_antisymm b ((first.start g hs j).trans (older _ _ _ lo))

theorem First.gap (first : First D ω r s) (g : Friendly ω D B H) (hs : s ≤ H) (i)
    (high : r < (atTime D ω t i).epoch) : s+2*B < t := by
  by_contra! le
  have low : s ≤ t := by by_contra! lt; have := first.2 t lt i; omega
  have := first.hold g hs (t-s) (by omega) i; rw [Nat.add_sub_of_le low] at this; omega

theorem Friendly.safe (g : Friendly ω D B H) (lt : t < H) : Safe D (atTime D ω t) (ω t) := by
  intro i; by_contra! bad
  let r := (atTime D ω t i).epoch+1
  have high : r < (atTime D ω (t+1) i).epoch := bad
  obtain ⟨s,le,first⟩ := firstBy (t := t+1) (D := D) (ω := ω) (r := r) ⟨i,high.le⟩
  have gap := first.gap g (by omega) _ high
  have seen := (first.start g (by omega) i).trans (older D ω i (show s+B ≤ t by omega))
  exact (Nat.not_succ_le_self _) seen

theorem Friendly.ends (g : Friendly ω D B H) (hd : 0 < D) (hn : 2 ≤ n) (limit : n*(D*r)+B ≤ H) :
    ∀ j, r ≤ (atTime D ω H j).epoch := by
  obtain ⟨a,high⟩ := reaches hd hn ω r
  intro j; exact (announced g (by omega) a high j).trans (older _ _ _ limit)

/-- If a site advances past r, it must have participated in the common window
at r (in the sense that it was already there and could not yet have left). -/
theorem Friendly.cut (g : Friendly ω D B H) (ht : t ≤ H) (a) (hi : r < (atTime D ω t a).epoch) :
    ∃ s, First D ω r s ∧ s+2*B < t ∧ ∀ j, (atTime D ω (s+B) j).epoch = r := by
  obtain ⟨s,le,first⟩ := firstBy (t := t) (D := D) (ω := ω) (r := r) ⟨a,hi.le⟩
  exact ⟨s,first,first.gap g (by omega) _ hi,first.window g (by omega) le_rfl (by omega)⟩

end PopRAM.Toss.Meter

open MeasureTheory
set_option autoImplicit false
namespace PopRAM.Toss.Meter
open Drift Fine
variable {n : ℕ}

noncomputable def danger (n D B : ℕ) := Real.exp (((2*B:ℕ):ℝ)*(4/(n:ℝ)))*(n/(2:ℝ)^D) +
  n * (Real.exp (B * (-1/(2*(n:ℝ)))) * ((n:ℝ)^2))

theorem delays (hn : 2 ≤ n) (D B H : ℕ) :
    (sched n).real {ω | ¬Friendly ω D B H} ≤ ((H+1:ℕ):ℝ) * danger n D B := by
  have inst := probability hn
  let E := event bump (fun _ : Fin n => 0) {z | ∃ i, D ≤ z i} (2*B)
  let c := fun (i j : Fin n) => decide (j=i)
  let U := fun i => event epidemicδ (c i) {z | ¬∀ b, z b = true} B
  let bad := fun j => shiftBy j ⁻¹' (E ∪ ⋃ i, U i)
  have one (j) : (sched n).real (bad j) ≤ danger n D B := by
    unfold bad; rw [shiftProb hn _ ((measurableEvent ..).union (MeasurableSet.iUnion fun _ => measurableEvent ..))]
    apply (measureReal_union_le _ _).trans
    apply add_le_add (quick hn D (2*B))
    apply (measureReal_iUnion_fintype_le U).trans
    have single (i) : Infection.k (c i) = 1 := by
      have e : Infection.infected (c i) = {i} := by ext; simp [Infection.infected,c]
      simp [Infection.k,e]
    simpa only [prob,U,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => Infection.late hn (c i) (single i) B)
  apply le_trans (measureReal_mono (μ := sched n) (s₂ := ⋃ j ∈ Finset.range (H+1), bad j) ?_ (measure_ne_top _ _))
  · apply (measureReal_biUnion_finset_le _ bad).trans
    simpa using Finset.sum_le_sum (s := Finset.range (H+1)) (fun j _ => one j)
  intro ω no; by_contra miss; apply no
  intro s hs
  have both : shiftBy s ω ∉ E ∪ ⋃ i, U i := fun e => miss (Set.mem_iUnion₂.mpr ⟨s,Finset.mem_range.mpr (by omega),e⟩)
  rw [Set.mem_union,not_or] at both
  exact ⟨fun i => lt_of_not_ge fun e => both.1 ⟨i,e⟩,fun i => not_not.mp fun e => both.2 (Set.mem_iUnion.mpr ⟨i,e⟩)⟩

def Reliable (ω : ℕ → Pair n) (D R B H : ℕ) := Friendly ω D B H ∧ ∀ a b : Fin n, a ≠ b →
  ∀ w : Fin R → Bool, ¬Matched D w a b (fun _ => seed) ω H

theorem risk (hn : 2 ≤ n) (D R B H : ℕ) :
    (sched n).real {ω | ¬Reliable ω D R B H} ≤ ((H+1:ℕ):ℝ) * danger n D B + (n:ℝ)^2 * (1/(2:ℝ)^R) := by
  have inst := probability hn
  let U (p : Pair n) := {ω | ∃ w : Fin R → Bool, Matched D w p.1.1 p.1.2 (fun _ => seed) ω H}
  have bound : (sched n).real (⋃ p, U p) ≤ (n:ℝ)^2 * (1/(2:ℝ)^R) := by
    apply (measureReal_iUnion_fintype_le U).trans
    apply (Finset.sum_le_sum (s := Finset.univ) (fun (p : Pair n) _ => collision hn D R H p.property)).trans
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,pairCard]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast (show n*(n-1) ≤ n^2 by rw [sq]; exact Nat.mul_le_mul_left n (Nat.sub_le _ _))
  apply le_trans _ ((measureReal_union_le _ _).trans (add_le_add (delays hn D B H) bound))
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω h; by_contra miss; apply h; rw [Set.mem_union,not_or] at miss
  exact ⟨not_not.mp miss.1,fun a b ne w e => miss.2 (Set.mem_iUnion.mpr ⟨⟨(a,b),ne⟩,w,e⟩)⟩

end PopRAM.Toss.Meter

set_option autoImplicit false
namespace PopRAM.Toss

structure Ballot where
  live : Bool
  head : Bool
  news : Bool
  deriving DecidableEq, Fintype

namespace Ballot
open Meter
variable {n D R : ℕ} {ω : ℕ → Pair n} {elig : Fin n → Bool}

def beginVote (x : Bool) : Ballot := ⟨x,false,false⟩

def openNext (R r : ℕ) (coin : Bool) (x : Ballot) : Ballot :=
  let yes := x.live && (!x.news || x.head)
  let h := yes && coin && decide (r ≤ R)
  ⟨yes,h,h⟩

def ballot (R r s : ℕ) (coin bring : Bool) (x : Ballot) : Ballot :=
  if r < s then openNext R s coin x else {x with news := x.news || bring}

def shown (c : Fin n → Meter) (x : Fin n → Ballot) (p : Pair n) (i : Fin n) :=
  decide (i = p.1.2) && decide ((c p.1.1).epoch = (c i).epoch) && (x p.1.1).news

def castVote (D R : ℕ) (c : Fin n → Meter) (x : Fin n → Ballot) (p : Pair n) (i : Fin n) :=
  ballot R (c i).epoch (go D c p i).epoch (decide (i = p.1.1)) (shown c x p i) (x i)

def votes (D R : ℕ) (elig : Fin n → Bool) (ω : ℕ → Pair n) : ℕ → Fin n → Ballot
  | 0 => beginVote ∘ elig
  | t+1 => castVote D R (atTime D ω t) (votes D R elig ω t) (ω t)

theorem stays {r s : ℕ} {x : Ballot} {coin bring : Bool}
    (h : (ballot R r s coin bring x).live = true) : x.live = true := by
  unfold ballot at h; split at h
  · exact (Bool.and_eq_true_iff.mp h).1
  exact h

theorem earlier {i : Fin n} {t u : ℕ} (le : t ≤ u) (alive : (votes D R elig ω u i).live = true) :
    (votes D R elig ω t i).live = true := by
  induction u,le using Nat.le_induction with
  | base => exact alive
  | succ l _ ih => exact ih (stays (R := R) (r := (atTime D ω l i).epoch) (s := (atTime D ω (l+1) i).epoch)
      (x := votes D R elig ω l i) (coin := decide (i = (ω l).1.1))
      (bring := shown (atTime D ω l) (votes D R elig ω l) (ω l) i) alive)

/-- News always has a surviving sponsor. At a fixed epoch the sponsor is a
head; if it has moved on, its successor must be strictly ahead. -/
structure Valid (c : Fin n → Meter) (x : Fin n → Ballot) : Prop where
  alive : ∃ i, (x i).live = true
  sponsor : ∀ i, (x i).news = true → ∃ j, (x j).live = true ∧
    ((c i).epoch < (c j).epoch ∨ ((c i).epoch = (c j).epoch ∧ (x j).head = true))

variable {c : Fin n → Meter} {x : Fin n → Ballot}

theorem Valid.top (h : Valid c x) : ∃ j, (x j).live = true ∧ (¬(x j).news = true ∨ (x j).head = true) ∧
    (∀ i, (x i).news = true → (c i).epoch < (c j).epoch ∨ ((c i).epoch = (c j).epoch ∧ (x j).head = true)) := by
  let A := Finset.univ.filter (fun i => (x i).live = true)
  have nonempty : A.Nonempty := by obtain ⟨i,e⟩ := h.alive; exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩
  obtain ⟨j,hj,big⟩ := Finset.exists_max_image A (fun i => 2*(c i).epoch + (x i).head.toNat) nonempty
  have adv (i) (news : (x i).news = true) : (c i).epoch < (c j).epoch ∨ ((c i).epoch = (c j).epoch ∧ (x j).head = true) := by
    obtain ⟨b,y,d⟩ := h.sponsor i news
    have m := big b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,y⟩)
    cases a : (x j).head <;> cases v : (x b).head <;> simp [a,v] at m d ⊢ <;> omega
  exact ⟨j,(Finset.mem_filter.mp hj).2,or_iff_not_imp_left.mpr (fun e => ((adv j (not_not.mp e)).resolve_left (lt_irrefl _)).2),adv⟩

theorem Valid.next (h : Valid c x) (D R : ℕ) (p : Pair n) : Valid (go D c p) (castVote D R c x p) := by
  obtain ⟨j,live,good,adv⟩ := h.top
  have keep : (castVote D R c x p j).live = true := by
    unfold castVote ballot; split <;> rcases good with e|e <;> simp [openNext,live,e]
  have preserve (i) (news : (x i).news = true) : (c i).epoch < (go D c p j).epoch ∨
      (c i).epoch = (go D c p j).epoch ∧ (castVote D R c x p j).head = true := by
    have m := Meter.monotone D c p j
    rcases adv i news with lt|⟨eq,y⟩
    · exact .inl (lt.trans_le m)
    rcases m.eq_or_lt with same|lt
    · exact .inr ⟨eq.trans same,by simp [castVote,ballot,same,y]⟩
    exact .inl (eq.trans_lt lt)
  refine ⟨⟨j,keep⟩,?_⟩
  intro i hi
  by_cases raised : (c i).epoch < (go D c p i).epoch
  · refine ⟨i,?_,.inr ⟨rfl,?_⟩⟩ <;> simp only [castVote,ballot,if_pos raised,openNext,Bool.and_eq_true] at hi ⊢
    · exact hi.1.1
    exact hi
  have eq := (Meter.monotone D c p i).eq_or_lt.resolve_right raised
  refine ⟨j,keep,?_⟩
  rw [←eq]; simp only [castVote,ballot,if_neg raised,Bool.or_eq_true,shown,Bool.and_eq_true,decide_eq_true_eq] at hi
  rcases hi with e|⟨⟨_,same⟩,e⟩
  · exact preserve i e
  rw [←same]; exact preserve _ e

theorem valid (has : ∃ i, elig i = true) (D R : ℕ) (ω : ℕ → Pair n) (t : ℕ) :
    Valid (atTime D ω t) (votes D R elig ω t) := by
  induction t with
  | zero => exact ⟨has,fun i h => by simp [votes,beginVote] at h⟩
  | succ t ih => exact ih.next D R (ω t)

end Ballot
end PopRAM.Toss

set_option autoImplicit false
namespace PopRAM.Toss.Ballot
open Meter
variable {n D R B H t s u r : ℕ} {ω : ℕ → Pair n} {elig : Fin n → Bool} {i : Fin n}

theorem steady (eq : (atTime D ω s i).epoch = (atTime D ω u i).epoch) (le : s ≤ u) :
    (votes D R elig ω s i).head = (votes D R elig ω u i).head ∧
      ((votes D R elig ω s i).news = true → (votes D R elig ω u i).news = true) := by
  induction u,le using Nat.le_induction with
  | base => exact ⟨rfl,id⟩
  | succ u le ih =>
    have prior := le_antisymm (older D ω i le) ((older D ω i (Nat.le_succ u)).trans_eq eq.symm)
    have no : ¬ (atTime D ω u i).epoch < (go D (atTime D ω u) (ω u) i).epoch := (prior.symm.trans eq).not_lt
    rw [votes]; simp only [castVote,ballot,if_neg no]; exact ⟨(ih prior).1,fun h => Bool.or_eq_true_iff.mpr (.inl ((ih prior).2 h))⟩

theorem exits (h : (atTime D ω s i).epoch < (atTime D ω H i).epoch)
    (le : s ≤ H) (live : (votes D R elig ω H i).live = true) (seen : (votes D R elig ω s i).news = true) :
    (votes D R elig ω s i).head = true := by
  induction H,le using Nat.le_induction with
  | base => exact False.elim ((lt_irrefl _) h)
  | succ u le ih =>
    rcases (older D ω i le).eq_or_lt with same|lt
    · have rise : (atTime D ω u i).epoch < (go D (atTime D ω u) (ω u) i).epoch := same.symm.trans_lt h
      obtain ⟨head,news⟩ := steady (R := R) (elig := elig) same le
      rw [votes] at live; simp [castVote,ballot,rise,openNext,news seen] at live
      exact head.trans live.2
    exact ih lt (earlier (Nat.le_succ u) live)

theorem informed (g : Friendly ω D B H) (cut : First D ω r s) (bound : s+2*B ≤ H)
    (start : (votes D R elig ω (s+B) i).news = true) : ∀ j, (votes D R elig ω (s+2*B) j).news = true := by
  have epoch (u) (lo : s+B ≤ u) (hi : u ≤ s+2*B) := cut.window g (by omega) lo hi
  rw [show s+2*B = s+B+B by omega]
  apply Meter.spread (P := fun t j => (votes D R elig ω t j).news = true) start _ _ ((g (s+B) (by omega)).2 i)
  · intro u lo hi j h; exact (steady ((epoch u lo (by omega) j).trans (epoch (u+1) (by omega) (by omega) j).symm) (Nat.le_succ _)).2 h
  intro u lo hi h
  have atU := epoch u lo (by omega)
  have atV := epoch (u+1) (by omega) (by omega)
  have no : ¬(atTime D ω u (ω u).1.2).epoch < (go D (atTime D ω u) (ω u) (ω u).1.2).epoch :=
    ((atU _).trans (atV _).symm).not_lt
  rw [votes]; simp only [castVote,ballot,if_neg no]; simp [shown,atU,h]

theorem coin (alive : (votes D R elig ω H i).live = true) (lt : t < H) {k : Fin R} {b : Bool}
    (safe : Safe D (atTime D ω t) (ω t)) (e : sample D R (atTime D ω t) (ω t) i = some (k,b)) :
    (atTime D ω t i).epoch = k.val ∧ (atTime D ω (t+1) i).epoch = k.val+1 ∧
      (votes D R elig ω (t+1) i).head = b ∧ (b = true → (votes D R elig ω (t+1) i).news = true) := by
  unfold sample at e; split at e
  · rename_i inc; simp only [Option.some.injEq,Prod.mk.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    have up : (atTime D ω t i).epoch < (go D (atTime D ω t) (ω t) i).epoch := by unfold rise number at inc; omega
    have lim : (go D (atTime D ω t) (ω t) i).epoch ≤ R := by have := safe i; unfold rise number at inc; omega
    have y := earlier (t := t+1) lt alive
    rw [votes] at y ⊢
    refine ⟨rfl,Nat.le_antisymm (safe i) up,?_⟩
    simp only [castVote,ballot,if_pos up,openNext] at y ⊢; simp [y,lim]
  contradiction

end PopRAM.Toss.Ballot

set_option autoImplicit false
namespace PopRAM.Toss.Ballot
open Meter
variable {n D R B H t s : ℕ} {ω : ℕ → Pair n} {elig : Fin n → Bool} {i : Fin n}

private theorem identical (g : Friendly ω D B H) (finish : ∀ j, R+1 ≤ (atTime D ω H j).epoch)
    (live : (votes D R elig ω H i).live = true) (lt : t < H) {k : Fin R} {b : Bool}
    (e : sample D R (atTime D ω t) (ω t) i = some (k,b)) (cut : First D ω (k.val+1) s) (bound : s+2*B < H) :
    b = true ↔ ∀ j, (votes D R elig ω (s+2*B) j).news = true := by
  obtain ⟨prev,curr,head,yes⟩ := coin live lt (g.safe lt) e
  have l : t < s+B := by
    by_contra! le; have := (cut.start g (by omega) i).trans (older D ω i le); exact (Nat.not_succ_le_self _) (this.trans_eq prev)
  have a := cut.window g (by omega) (t := s+B) le_rfl (by omega) i
  have z := cut.window g (by omega) (t := s+2*B) (by omega) le_rfl i
  constructor
  · intro h; apply informed g cut bound.le (i := i)
    exact (steady (curr.trans a.symm) l).2 (yes h)
  intro all
  have last := exits (s := s+2*B) (by have := finish i; omega) bound.le live (all i)
  exact head.symm.trans (((steady (elig := elig) (R := R) (curr.trans z.symm) (by omega)).1).trans last)

theorem unique (g : Reliable ω D R B H) (finish : ∀ j, R+1 ≤ (atTime D ω H j).epoch)
    (a b : Fin n) (x : (votes D R elig ω H a).live = true) (y : (votes D R elig ω H b).live = true) : a = b := by
  classical
  by_contra ne
  have cuts (k : Fin R) : ∃ s, First D ω (k.val+1) s ∧ s+2*B < H := by
    obtain ⟨s,f,le,_⟩ := g.1.cut (r := k.val+1) le_rfl a (by have := finish a; omega)
    exact ⟨s,f,le⟩
  choose s f le using cuts
  let w (k : Fin R) := decide (∀ j, (votes D R elig ω (s k+2*B) j).news = true)
  have agree (t) (l : t < H) (i) (h : (votes D R elig ω H i).live = true) : Agrees D w i (atTime D ω t) (ω t) := by
    intro k bit e; apply Bool.eq_iff_iff.mpr
    unfold w; rw [decide_eq_true_eq]; exact (identical g.1 finish h l e (f k) (le k)).symm
  exact g.2 a b ne w ⟨fun t l => ⟨g.1.safe l,agree t l a x,agree t l b y⟩,Nat.le_of_succ_le (finish a),Nat.le_of_succ_le (finish b)⟩

theorem winner (has : ∃ i, elig i = true) (g : Reliable ω D R B H) (hd : 0 < D) (hn : 2 ≤ n)
    (limit : n*(D*(R+1))+B ≤ H) :
    ∃ a, elig a = true ∧ ∀ b, (votes D R elig ω H b).live = true ↔ b = a := by
  obtain ⟨a,live⟩ := (valid has D R ω H).alive
  exact ⟨a,earlier (Nat.zero_le H) live,fun b => ⟨fun y => unique g (g.1.ends hd hn limit) b a y live,fun e => e.symm ▸ live⟩⟩

end PopRAM.Toss.Ballot

set_option autoImplicit false
namespace PopRAM.Toss.Ballot
open Meter
variable {n D R t : ℕ} {ω : ℕ → Pair n} {elig : Fin n → Bool}

/-- After the last toss there is no source of news. -/
theorem clear (D R : ℕ) (elig : Fin n → Bool) (ω : ℕ → Pair n) (t : ℕ) : ∀ i,
    R < (atTime D ω t i).epoch → (votes D R elig ω t i).news = false := by
  induction t with
  | zero => intro i _; rfl
  | succ t ih =>
    intro i hi
    let c := atTime D ω t; let p := ω t
    change R < (go D c p i).epoch at hi
    rw [votes,castVote,ballot]; split
    · simp [openNext,show ¬(go D c p i).epoch ≤ R from not_le.mpr hi,c,p]
    rename_i no
    have low : R < (c i).epoch := hi.trans_le (le_of_not_gt no)
    have zero : shown c (votes D R elig ω t) p i = false := by
      by_cases h : (c p.1.1).epoch = (c i).epoch
      · simp [shown,ih p.1.1 (low.trans_eq h.symm)]
      simp [shown,h]
    exact Bool.or_eq_false_iff.mpr ⟨ih i low,zero⟩

/-- A completed site need remember only its permanent leader bit. -/
abbrev Seat (D R : ℕ) := Bool ⊕ (Fin (R+1) × Fin D × Ballot)

def encode (D R : ℕ) (m : Meter) (x : Ballot) : Seat D R :=
  if h : m.epoch ≤ R ∧ m.ticks < D then .inr (⟨m.epoch,by omega⟩,⟨m.ticks,h.2⟩,x) else .inl x.live

def meter : Seat D R → Meter
  | .inl _ => ⟨R+1,0⟩
  | .inr (a,b,_) => ⟨a.val,b.val⟩

def info : Seat D R → Ballot
  | .inl x => beginVote x
  | .inr (_,_,x) => x

def goSeat (coin : Bool) (a b : Seat D R) : Seat D R :=
  match a with
  | .inl q => .inl q
  | .inr (r,l,x) =>
    let m : Meter := ⟨r.val,l.val⟩
    let z := advance m (target D m (meter b))
    let y := ballot R m.epoch z.epoch coin (!coin && decide ((meter b).epoch = m.epoch) && (info b).news) x
    encode D R z y

def play (a b : Seat D R) := (goSeat true a b,goSeat false b a)

theorem completed {m : Meter} {x : Ballot} (late : R < m.epoch) : encode D R m x = .inl x.live := by
  simp [encode,not_le.mpr late]

theorem simulate (m k : Meter) (x y : Ballot) (coin : Bool) (ok : m.ticks < D) (other : k.ticks < D)
    (quiet : R < m.epoch → x.news = false) :
    let z := advance m (target D m k)
    goSeat coin (encode D R m x) (encode D R k y) =
      encode D R z (ballot R m.epoch z.epoch coin (!coin && decide (k.epoch = m.epoch) && y.news) x) := by
  dsimp only
  by_cases h : R < m.epoch
  · have high : R < (advance m (target D m k)).epoch := by unfold advance; split <;> simp <;> omega
    rw [completed h,completed high]; simp [goSeat,ballot,openNext,quiet h]; split <;> simp [openNext,quiet h]
  have early : m.epoch ≤ R ∧ m.ticks < D := ⟨by omega,ok⟩
  rw [encode,dif_pos early,goSeat]
  by_cases l : R < k.epoch
  · rw [completed l]
    have jump (a : Meter) (large : R < a.epoch) : R < target D m a := by unfold target proposal; split_ifs <;> omega
    have big := jump k l
    have big' := jump ⟨R+1,0⟩ (by simp)
    have hi (a : Meter) (b : R < target D m a) : R < (advance m (target D m a)).epoch := by
      rw [advance,if_pos (by omega)]; exact b
    erw [completed (hi _ big'),completed (hi _ big)]
    have z := hi _ big; have t := hi _ big'
    simp [ballot,show m.epoch < (advance m (target D m k)).epoch by omega,
      show m.epoch < (advance m (target D m ⟨R+1,0⟩)).epoch by omega,openNext,meter,not_le.mpr z,not_le.mpr t]
  have ek : encode D R k y = Sum.inr (⟨k.epoch,by omega⟩,⟨k.ticks,other⟩,y) := by
    simp [encode,show k.epoch ≤ R by omega,other]
  rw [ek]; rfl

end PopRAM.Toss.Ballot

set_option autoImplicit false
namespace PopRAM.Toss.Ballot
open Meter
variable {n D R B H : ℕ} {ω : ℕ → Pair n} {elig : Fin n → Bool}

def seats (D R : ℕ) (elig : Fin n → Bool) := fun i => encode D R seed (beginVote (elig i))

theorem coupling (hd : 0 < D) (R : ℕ) (elig : Fin n → Bool) (ω : ℕ → Pair n) (t : ℕ) :
    run play (seats D R elig) ω t = fun i => encode D R (atTime D ω t i) (votes D R elig ω t i) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,ih]; funext i
    let c := atTime D ω t
    let x := votes D R elig ω t
    let p := ω t
    have pair (a b) (coin) := simulate (R := R) (c a) (c b) (x a) (x b) coin
      ((speed hd ω t).2 _) ((speed hd ω t).2 _) (clear D R elig ω t _)
    change step play (fun j => encode D R (c j) (x j)) p i = encode D R (go D c p i) (castVote D R c x p i)
    by_cases a : i = p.1.1
    · subst i; simpa [step,play,go,tick,castVote,shown,p.property] using pair p.1.1 p.1.2 true
    by_cases b : i = p.1.2
    · subst i
      have eq : target D (c p.1.2) (c p.1.1) = target D (c p.1.1) (c p.1.2) := max_comm _ _
      simpa [step,play,go,tick,castVote,shown,a,eq] using pair p.1.2 p.1.1 false
    simp [castVote,go,step,a,b,ballot,shown]

theorem always (hd : 0 < D) (R : ℕ) (has : ∃ i, elig i = true) (ω : ℕ → Pair n) (t : ℕ) :
    ∃ i, (info (run play (seats D R elig) ω t i)).live = true ∧ elig i = true := by
  obtain ⟨i,h⟩ := (valid has D R ω t).alive
  refine ⟨i,?_,earlier (Nat.zero_le t) h⟩
  rw [coupling hd]; simp only [encode]; split <;> exact h

theorem exactWinner (hd : 0 < D) (hn : 2 ≤ n) (has : ∃ i, elig i = true) (g : Reliable ω D R B H)
    (limit : n*(D*(R+1))+B ≤ H) : ∃ a, elig a = true ∧
    run play (seats D R elig) ω H = fun i => Sum.inl (decide (i=a)) := by
  obtain ⟨a,flag,win⟩ := winner has g hd hn limit
  refine ⟨a,flag,?_⟩; rw [coupling hd]; funext i
  rw [completed (g.1.ends hd hn limit i)]
  exact congrArg Sum.inl (Bool.eq_iff_iff.mpr ((win i).trans (by simp)))

end PopRAM.Toss.Ballot

set_option autoImplicit false
namespace PopRAM.Toss.Ballot
open Meter
variable {n D R : ℕ}

def todo (a : Seat D R) := D*(R+1) - score D (meter a)

theorem full (a : Seat D R) : todo a = 0 ↔ ∃ b, a = Sum.inl b := by
  rcases a with b|⟨r,l,x⟩
  · simp [todo,meter,score]
  have h := Nat.mul_le_mul_left D r.isLt
  rw [Nat.mul_succ] at h
  simp [todo,meter,score]; omega

theorem consume (a b : Seat D R) (coin : Bool) : todo (goSeat coin a b) ≤ todo a ∧
    (0 < todo a → todo (goSeat coin a b) < todo a) := by
  rcases a with x|⟨r,l,x⟩
  · simp [goSeat,todo,meter,score]
  let m : Meter := ⟨r,l⟩
  let z := advance m (target D m (meter b))
  have faster : score D m < score D z := (progress m (meter b) l.isLt).1
  have aux (y) : todo (encode D R z y) ≤ D*(R+1) - score D z := by
    unfold encode; split
    · exact le_rfl
    simp [todo,meter,score]
  rw [goSeat]
  have main (y) : todo (encode D R z y) ≤ D*(R+1) - score D m ∧
      (0 < D*(R+1) - score D m → todo (encode D R z y) < D*(R+1) - score D m) := by
    have := aux y; omega
  exact main _

/-- Residual work strictly decreases on every pair incident to a voter. -/
theorem pair (a b : Seat D R) : todo (play a b).1 + todo (play a b).2 ≤ todo a + todo b ∧
    (0 < todo a → todo (play a b).1 + todo (play a b).2 < todo a + todo b) := by
  exact ⟨Nat.add_le_add (consume a b true).1 (consume b a false).1,
    fun p => Nat.add_lt_add_of_lt_of_le ((consume a b true).2 p) (consume b a false).1⟩

theorem cost (D R u : ℕ) : Fintype.card (Option (Fin u) × Seat D R) =
    (u+1) * (2 + (R+1) * (D * Fintype.card Ballot)) := by simp [Seat]

end PopRAM.Toss.Ballot

set_option autoImplicit false
namespace PopRAM.Toss
open Ballot Meter

/-- The application must never create or destroy permanent leaders, even
on invalid histories. That lets an arbitrarily early start project exactly. -/
structure App (I A : Type) where
  start : I → Bool → A
  lead : A → Bool
  act : A → A → A × A
  marks : ∀ i b, lead (start i b) = b
  keeps : ∀ a b, lead (act a b).1 = lead a ∧ lead (act a b).2 = lead b

namespace App
variable {n D R : ℕ} {I A : Type} (m : App I A)

abbrev Desk (D R : ℕ) (I A : Type) := A ⊕ (I × Fin (R+1) × Fin D × Ballot)

def place (i : I) : Seat D R → Desk D R I A
  | .inl q => .inl (m.start i q)
  | .inr x => .inr (i,x)

def view : Desk D R I A → Seat D R
  | .inl a => .inl (m.lead a)
  | .inr (_,x) => .inr x

theorem view_place (i : I) (x : Seat D R) : m.view (m.place i x) = x := by
  cases x <;> simp [place,view,marks]

def update (coin : Bool) (a b : Desk D R I A) : Desk D R I A :=
  match a with
  | .inl x => .inl x
  | .inr (i,x) => m.place i (goSeat coin (.inr x) (m.view b))

def actPair (a b : Desk D R I A) : Desk D R I A × Desk D R I A :=
  match a,b with
  | .inl x,.inl y => (.inl (m.act x y).1,.inl (m.act x y).2)
  | _,_ => (m.update true a b,m.update false b a)

theorem update_view (a b : Desk D R I A) (coin : Bool) :
    m.view (m.update coin a b) = goSeat coin (m.view a) (m.view b) := by
  rcases a with x|⟨i,x⟩
  · rfl
  exact m.view_place _ _

theorem views (a b : Desk D R I A) :
    m.view (m.actPair a b).1 = (play (m.view a) (m.view b)).1 ∧
    m.view (m.actPair a b).2 = (play (m.view a) (m.view b)).2 := by
  cases a <;> cases b
  · simp [view,actPair,play,goSeat,m.keeps]
  all_goals simp only [actPair,play,m.update_view,eq_self_iff_true,and_self]

def setup (D R : ℕ) (lab : Fin n → I) (can : I → Bool) (i : Fin n) : Desk D R I A :=
  m.place (lab i) (seats D R (can ∘ lab) i)

theorem projection (D R : ℕ) (lab : Fin n → I) (can : I → Bool) (ω : ℕ → Pair n) (t : ℕ) :
    m.view ∘ run m.actPair (m.setup D R lab can) ω t = run play (seats D R (can ∘ lab)) ω t := by
  induction t with
  | zero => funext i; exact m.view_place _ _
  | succ t ih =>
    rw [run,run,←ih]; funext i; simp only [Function.comp_apply,step]; split_ifs
    · exact (m.views _ _).1
    · exact (m.views _ _).2
    rfl

theorem ready {a : Desk D R I A} {b : Bool} : m.view a = Sum.inl b ↔ ∃ x, a = .inl x ∧ m.lead x = b := by
  cases a <;> simp [view]

end App
end PopRAM.Toss

set_option autoImplicit false
namespace PopRAM.Toss.App
open Ballot Meter
variable {n D R B H : ℕ} {I A : Type} (m : App I A) {lab : Fin n → I} {can : I → Bool}
    {ω : ℕ → Pair n}

/-- The condition on the startup code is independent of the schedule.
During the grace period, each site can only tick its own local timer. -/
structure Grace (m : App I A) (D : ℕ) where
  wait : I → Bool → ℕ → A
  zero : ∀ i b, wait i b 0 = m.start i b
  go : ∀ i j b c u v, u < D → v < D → m.act (wait i b u) (wait j c v) =
    (wait i b (u+1),wait j c (v+1))

namespace Grace
variable {m : App I A} (g : Grace m D)

def Young (lab : Fin n → I) (i : Fin n) (t : ℕ) (x : Seat D R) (z : Desk D R I A) :=
  match x with
  | .inl b => ∃ k ≤ t, z = Sum.inl (g.wait (lab i) b k)
  | .inr y => z = Sum.inr (lab i,y)

/-- Inactive channels cannot accumulate a fictitious head start. -/
theorem updateYoung {a b : Desk D R I A} {x y : Seat D R} {i j : Fin n} {t u : ℕ}
    (va : m.view a = x) (vb : m.view b = y)
    (ha : g.Young lab i t x a) (hb : g.Young lab j u y b) (lt : t < D) (lu : u < D) :
    g.Young lab i (t+1) (play x y).1 (m.actPair a b).1 ∧
    g.Young lab j (u+1) (play x y).2 (m.actPair a b).2 := by
  have one (i : Fin n) (q : Seat D R) (d : ℕ) : g.Young lab i d q (m.place (lab i) q) := by
    cases q
    · exact ⟨0,Nat.zero_le _,by rw [g.zero]; rfl⟩
    rfl
  cases x <;> cases y
  · obtain ⟨k,hk,rfl⟩ := ha; obtain ⟨l,hl,rfl⟩ := hb
    simp only [actPair,g.go _ _ _ _ _ _ (hk.trans_lt lt) (hl.trans_lt lu),play,goSeat,Young]
    exact ⟨⟨_,Nat.succ_le_succ hk,rfl⟩,⟨_,Nat.succ_le_succ hl,rfl⟩⟩
  · obtain ⟨k,hk,rfl⟩ := ha; unfold Young at hb; subst b
    simp only [actPair,update,va]; exact ⟨⟨k,by omega,rfl⟩,one _ _ _⟩
  · unfold Young at ha; subst a; obtain ⟨l,hl,rfl⟩ := hb
    simp only [actPair,update,vb]; exact ⟨one _ _ _,⟨l,by omega,rfl⟩⟩
  · unfold Young at ha hb; subst a b; exact ⟨one _ _ _,one _ _ _⟩

end Grace
end PopRAM.Toss.App

set_option autoImplicit false
namespace PopRAM.Toss.App.Grace
open Ballot Meter Fine
variable {n D R B H s : ℕ} {I A : Type} {m : App I A} (g : Grace m D) {lab : Fin n → I} {can : I → Bool}
    {ω : ℕ → Pair n}

theorem progress {z : Fin n → Desk D R I A} {x : Fin n → Seat D R} {d : Fin n → ℕ}
    (p : Pair n) (v : m.view ∘ z = x) (h : ∀ i, g.Young lab i (d i) (x i) (z i)) (small : ∀ i, d i < D) :
    ∀ i, g.Young lab i (step bump d p i) (step play x p i) (step m.actPair z p i) := by
  have e := g.updateYoung (congrFun v p.1.1) (congrFun v p.1.2) (h _) (h _) (small _) (small _)
  intro i; unfold step; split_ifs <;> subst_vars
  · exact e.1
  · exact e.2
  exact h i

abbrev here (m : App I A) (D R : ℕ) (lab : Fin n → I) (can : I → Bool) (ω : ℕ → Pair n) :=
  run m.actPair (m.setup D R lab can) ω
abbrev poll (D R : ℕ) (lab : Fin n → I) (can : I → Bool) (ω : ℕ → Pair n) := run play (seats D R (can ∘ lab)) ω

theorem before (hd : 0 < D) (cut : First D ω (R+1) s) (lab : Fin n → I) (can : I → Bool) :
    ∀ t ≤ s, ∀ i, g.Young lab i 0 (poll D R lab can ω t i) (here m D R lab can ω t i) := by
  intro t le
  induction t with
  | zero =>
    intro i; simp [poll,here,run,setup,seats,encode,Meter.seed,hd,place,Young]
  | succ t ih =>
    have all := ih (by omega)
    have early (i) : ∃ y, poll D R lab can ω t i = Sum.inr y := by
      unfold poll; rw [coupling hd]; simp only [encode]
      rw [dif_pos (show (atTime D ω t i).epoch ≤ R ∧ (atTime D ω t i).ticks < D from
        ⟨Nat.le_of_lt_succ (cut.2 t le i),(speed hd ω t).2 i⟩)]; exact ⟨_,rfl⟩
    let p := ω t
    have lift (i) : here m D R lab can ω t i = m.place (lab i) (poll D R lab can ω t i) := by
      obtain ⟨y,e⟩ := early i; have hi := all i; rw [e] at hi ⊢; exact hi
    intro i
    have one (q : Seat D R) : g.Young lab i 0 q (m.place (lab i) q) := by
      cases q
      · exact ⟨0,le_rfl,by rw [g.zero]; rfl⟩
      rfl
    suffices e : here m D R lab can ω (t+1) i = m.place (lab i) (poll D R lab can ω (t+1) i) by rw [e]; exact one _
    change step m.actPair (here m D R lab can ω t) p i = m.place (lab i) (step play (poll D R lab can ω t) p i)
    obtain ⟨a,ha⟩ := early p.1.1; obtain ⟨b,hb⟩ := early p.1.2
    unfold step; simp only [lift,ha,hb]; split_ifs <;> subst_vars <;> rfl

end PopRAM.Toss.App.Grace

set_option autoImplicit false
namespace PopRAM.Toss.App.Grace
open Ballot Meter Fine
variable {n D R B H s : ℕ} {I A : Type} {m : App I A} (g : Grace m D) {lab : Fin n → I} {can : I → Bool}
    {ω : ℕ → Pair n}

theorem window (hd : 0 < D) (cut : First D ω (R+1) s) (lab : Fin n → I) (can : I → Bool)
    (friendly : Friendly ω D B H) (le : s+B ≤ H) :
    ∀ t ≤ s+B, ∀ i, ∃ k < D, g.Young lab i k (poll D R lab can ω t i) (here m D R lab can ω t i) := by
  let d := shiftBy s ω
  have small (t) (lt : t ≤ B) (i) : visits d t i < D := by
    have mono : Monotone fun j => visits d j i := monotone_nat_of_le_succ fun j => by rw [visit]; omega
    exact (mono (show t ≤ 2*B by omega)).trans_lt ((friendly s (by omega)).1 i)
  have track (t) (ht : t ≤ B) : ∀ i, g.Young lab i (visits d t i) (poll D R lab can ω (s+t) i) (here m D R lab can ω (s+t) i) := by
    induction t with
    | zero => exact g.before hd cut lab can s le_rfl
    | succ t ih =>
      rw [←Nat.add_assoc]
      exact g.progress (d := visits d t) (ω (s+t)) (m.projection D R lab can ω (s+t)) (ih (by omega)) (small t (by omega))
  intro t ht i
  rcases le_total t s with lo|hi
  · exact ⟨0,hd,g.before hd cut lab can t lo i⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
  exact ⟨_,small j (by omega) i,track j (by omega) i⟩

theorem launch (hd : 0 < D) (hn : 2 ≤ n) (has : ∃ i, can (lab i) = true) (rel : Reliable ω D R B H)
    (limit : n*(D*(R+1))+B ≤ H) :
    ∃ u ≤ n*(D*(R+1))+B, (∀ t ≤ u, ∀ i, ∃ k < D, g.Young lab i k (poll D R lab can ω t i) (here m D R lab can ω t i)) ∧
      ∃ a, can (lab a) = true ∧ ∀ i, ∃ k < D, here m D R lab can ω u i = Sum.inl (g.wait (lab i) (decide (i=a)) k) := by
  obtain ⟨s,le,cut⟩ := firstBy (reaches hd hn ω (R+1))
  have lim : s+B ≤ H := by omega
  have young := g.window hd cut lab can rel.1 lim
  obtain ⟨a,yes,endp⟩ := exactWinner hd hn (elig := can ∘ lab) has rel limit
  refine ⟨s+B,by omega,young,a,yes,?_⟩
  intro i
  have freeze (t) (ht : s+B ≤ t) : poll D R lab can ω t i = poll D R lab can ω (s+B) i := by
    induction t,ht using Nat.le_induction with
    | base => rfl
    | succ t ht ih =>
      have done : ∃ b, poll D R lab can ω t i = Sum.inl b := by
        rw [ih]; unfold poll; rw [coupling hd]; exact ⟨_,completed (cut.start rel.1 (by omega) i)⟩
      obtain ⟨b,eq⟩ := done
      apply Eq.trans _ ih
      change step play (poll D R lab can ω t) (ω t) i = _
      unfold step; split_ifs <;> subst_vars <;> simp [eq,play,goSeat]
  obtain ⟨k,hk,y⟩ := young (s+B) le_rfl i
  rw [←freeze H lim,show poll D R lab can ω H = _ from endp] at y
  obtain ⟨l,ll,e⟩ := y
  exact ⟨l,ll.trans_lt hk,e⟩

end PopRAM.Toss.App.Grace

set_option autoImplicit false
namespace PopRAM.Toss.App
open Ballot Drift Recovery
variable {n D R : ℕ} {I A : Type} (m : App I A) {lab : Fin n → I} {can : I → Bool}

def remaining (z : Fin n → Desk D R I A) := ∑ i, todo (m.view (z i))

theorem decrease (z : Fin n → Desk D R I A) (p : Pair n) :
    m.remaining (step m.actPair z p) ≤ m.remaining z ∧
    (0 < todo (m.view (z p.1.1)) → m.remaining (step m.actPair z p) < m.remaining z) := by
  have sum := effects m.actPair z p (fun a => todo (m.view a))
  have e := m.views (z p.1.1) (z p.1.2)
  rw [e.1,e.2] at sum
  have comp := Ballot.pair (m.view (z p.1.1)) (m.view (z p.1.2))
  unfold remaining; omega

theorem allIn (z : Fin n → Desk D R I A) : m.remaining z = 0 ↔ ∃ x : Fin n → A, z = Sum.inl ∘ x := by
  unfold remaining; rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  constructor
  · intro h
    have site (i) : ∃ a : A, z i = .inl a := by
      obtain ⟨b,hb⟩ := (full _).mp (h i (Finset.mem_univ i))
      obtain ⟨x,e,_⟩ := m.ready.mp hb; exact ⟨x,e⟩
    choose x hx using site; exact ⟨x,funext hx⟩
  rintro ⟨x,rfl⟩ i _; exact (full _).mpr ⟨m.lead (x i),rfl⟩

theorem drive (x : Fin n → A) (p : Pair n) :
    step (m.actPair (D := D) (R := R)) (Sum.inl ∘ x) p = Sum.inl ∘ step m.act x p := by
  funext i; simp only [Function.comp_apply,step,actPair]; split_ifs <;> rfl

def post (a₀ : A) : Desk D R I A → A := Sum.elim id (fun _ => a₀)

def fuel (K : ℕ) (a₀ : A) (f : (Fin n → A) → ℕ) (z : Fin n → Desk D R I A) :=
  if m.remaining z = 0 then min K (f (post a₀ ∘ z)) else K + m.remaining z

theorem atPost (K : ℕ) (a₀ : A) (f : (Fin n → A) → ℕ) (x : Fin n → A) :
    m.fuel (D := D) (R := R) K a₀ f (Sum.inl ∘ x) = min K (f x) := by
  rw [fuel,if_pos ((m.allIn _).mpr ⟨x,rfl⟩)]; rfl

theorem gauge (hn : 2 ≤ n) (z₀ : Fin n → Desk D R I A) (K : ℕ) (a₀ : A)
    (f : (Fin n → A) → ℕ) (S : Set (Fin n → Desk D R I A))
    (runPost : ∀ x, Reachable m.actPair z₀ (Sum.inl ∘ x) → f x ≤ K ∧
      (∀ p, f (step m.act x p) ≤ f x) ∧ (Sum.inl ∘ x ∉ S → ∃ p, f (step m.act x p) < f x)) :
    Gauge m.actPair S (Reachable m.actPair z₀) (m.fuel K a₀ f) := by
  constructor
  · intro z hz p
    refine ⟨Relation.ReflTransGen.tail hz ⟨p,rfl⟩,?_⟩
    by_cases done : m.remaining z = 0
    · obtain ⟨x,rfl⟩ := (m.allIn _).mp done
      rw [m.drive,m.atPost,m.atPost]; exact min_le_min_left _ ((runPost x hz).2.1 p)
    have := (m.decrease z p).1; unfold fuel; split_ifs <;> omega
  intro z hz bad
  by_cases done : m.remaining z = 0
  · obtain ⟨x,rfl⟩ := (m.allIn _).mp done
    obtain ⟨cap,_,drop⟩ := runPost x hz
    obtain ⟨p,hp⟩ := drop bad
    exact ⟨p,by rw [m.drive,m.atPost,m.atPost,min_eq_right cap]; exact lt_of_le_of_lt (min_le_right ..) hp⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero done
  let j : Fin n := if i.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
  have ne : i ≠ j := by unfold j; split <;> simp [Fin.ext_iff] <;> omega
  let p : Pair n := ⟨(i,j),ne⟩
  have := (m.decrease z p).2 (Nat.pos_of_ne_zero hi)
  exact ⟨p,by unfold fuel; split_ifs <;> omega⟩

end PopRAM.Toss.App

set_option autoImplicit false
namespace PopRAM.Backbone
open Finset Drift
variable {n : ℕ}

abbrev Mark := Option Bool

def pass : Mark → Mark → Mark × Mark
  | some true,some false => (some true,some true)
  | x,y => (x,y)

abbrev yes (c : Fin n → Mark) := univ.filter fun i => c i = some true
abbrev no (c : Fin n → Mark) := univ.filter fun i => c i = some false

theorem update (c : Fin n → Mark) (p : Pair n) :
    (yes (step pass c p)).card = (yes c).card + (if p.1.1 ∈ yes c ∧ p.1.2 ∈ no c then 1 else 0) ∧
    (yes (step pass c p)).card + (no (step pass c p)).card = (yes c).card + (no c).card := by
  have a := changeCount pass c p (· = some true); have b := changeCount pass c p (· = some false)
  simp only [yes,no,mem_filter,mem_univ,true_and,countIn] at a b ⊢
  rcases h : c p.1.1 with _|(_|_) <;> rcases k : c p.1.2 with _|(_|_) <;> simp [h,k,pass] at a b ⊢ <;> omega

theorem average (c : Fin n → Mark) (f : ℝ → ℝ) :
    (∑ p : Pair n, f (yes (step pass c p)).card) = denom n * f (yes c).card +
      (yes c).card * ((no c).card : ℝ) * (f ((yes c).card+1) - f (yes c).card) := by
  have dis : ∀ i ∈ yes c, i ∉ no c := by simp [yes,no]; intro i h; simp [h]
  rw [←pairs _ _ dis,show denom n * f (yes c).card = ∑ _ : Pair n, f (yes c).card by simp [denom],←sum_add_distrib]
  apply sum_congr rfl; intro p _; rw [(update c p).1]; split_ifs <;> push_cast <;> ring

noncomputable def potential (m : ℕ) (x : ℝ) := m*((m:ℝ)-x)/x

theorem late (hn : 2 ≤ n) (c : Fin n → Mark) (seeded : (yes c).card = 1) (t : ℕ)
    (dense : n ≤ 2*((yes c).card + (no c).card)) :
    prob pass c {z | 0 < (no z).card} t ≤ Real.exp (t*(-1/(4*(n:ℝ)))) * ((n:ℝ)^2) := by
  let m := (yes c).card + (no c).card
  have le : m ≤ n := by
    have dis : Disjoint (yes c) (no c) := disjoint_left.mpr fun i hi h => by
      have := (mem_filter.mp hi).2; have := (mem_filter.mp h).2; simp_all
    unfold m; rw [←card_union_of_disjoint dis]; simpa using card_le_univ (yes c ∪ no c)
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let I := fun z : Fin n → Mark => 1 ≤ (yes z).card ∧ (yes z).card + (no z).card = m
  let V := fun z : Fin n → Mark => potential m (yes z).card
  have start : V c ≤ (n:ℝ)^2 := by
    have ml : (m:ℝ) ≤ n := by exact_mod_cast le
    simp [V,potential,seeded]; nlinarith
  apply le_trans _ (mul_le_mul_of_nonneg_left start (Real.exp_pos _).le)
  refine fixedTime (I := I) hn ?_ ⟨seeded.ge,rfl⟩ ?_ ?_ _ ?_ t
  · intro z hz p; exact ⟨(update z p).1.symm ▸ (hz.1.trans (Nat.le_add_right _ _)),(update z p).2.trans hz.2⟩
  · intro z hz; have e := hz.2; have lo : (yes z).card ≤ m := by omega
    have h : (0:ℝ) ≤ m - ((yes z).card : ℝ) := sub_nonneg.mpr (by exact_mod_cast lo)
    unfold V potential; positivity
  · intro z hz bad
    have lt : (yes z).card < m := by have := hz.2; change 0 < (no z).card at bad; omega
    have hi : ((yes z).card:ℝ)+1 ≤ m := by exact_mod_cast lt
    have lo : (1:ℝ) ≤ (yes z).card := by exact_mod_cast hz.1
    unfold V potential; rw [le_div_iff₀ (by linarith : (0:ℝ) < (yes z).card)]; nlinarith
  intro z hz
  have lo : (1:ℝ) ≤ (yes z).card := by exact_mod_cast hz.1
  have eq : ((yes z).card:ℝ) + (no z).card = m := by exact_mod_cast hz.2
  have size : (n:ℝ) ≤ 2*m := by exact_mod_cast dense
  unfold V; rw [average,capacity hn]; unfold potential
  have aux : ((n:ℝ)-1)*(((yes z).card:ℝ)+1) ≤ 4*m*((yes z).card:ℝ) := by nlinarith
  have kp : (0:ℝ) < (yes z).card := by linarith
  rw [show ((no z).card:ℝ) = m - ((yes z).card:ℝ) by linarith]
  have non : (0:ℝ) ≤ m - ((yes z).card:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (no z).card]
  field_simp; nlinarith [mul_le_mul_of_nonneg_left aux non]

end PopRAM.Backbone

set_option autoImplicit false
namespace PopRAM.Recruit
open Drift Finset

inductive Tag where
  | need
  | free
  | busy
  deriving DecidableEq
open Tag
variable {n : ℕ} {c : Fin n → Tag}

def take : Tag → Tag → Tag × Tag
  | need,free => (busy,busy)
  | a,b => (a,b)

abbrev pool (c : Fin n → Tag) := univ.filter fun i => c i = free
abbrev asking (c : Fin n → Tag) := univ.filter fun i => c i = need
abbrev Plenty (c : Fin n → Tag) := n + 4*(asking c).card ≤ 4*(pool c).card

theorem charge (c : Fin n → Tag) (p : Pair n) :
    let k := if p.1.1 ∈ asking c ∧ p.1.2 ∈ pool c then 1 else 0
    (asking (step take c p)).card + k = (asking c).card ∧
    (pool (step take c p)).card + k = (pool c).card := by
  have a := changeCount take c p (· = need); have b := changeCount take c p (· = free)
  simp only [countIn,asking,pool,mem_filter,mem_univ,true_and] at a b ⊢
  cases h : c p.1.1 <;> cases k : c p.1.2 <;> simp [h,k,take] at a b ⊢ <;> omega

theorem closed (c : Fin n → Tag) (ok : Plenty c) (p) : Plenty (step take c p) := by
  have h := charge c p; unfold Plenty at *; dsimp only at h; omega

theorem late (hn : 2 ≤ n) (ok : Plenty c) (t : ℕ) :
    prob take c {z | ∃ i, z i = need} t ≤ Real.exp (t*(-1/(4*(n:ℝ)))) * n := by
  let V := fun z : Fin n → Tag => ((asking z).card:ℝ)
  have start : V c ≤ n := by unfold V; exact_mod_cast (show (asking c).card ≤ n by simpa using card_le_univ (asking c))
  apply le_trans _ (mul_le_mul_of_nonneg_left start (Real.exp_pos _).le)
  refine fixedTime hn closed ok (fun _ _ => by unfold V; positivity) ?_ _ ?_ t
  · rintro z _ ⟨i,e⟩; unfold V; exact_mod_cast (show 1 ≤ (asking z).card from card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩⟩)
  intro z hz
  have dis : ∀ i ∈ asking z, i ∉ pool z := by intro i hi; simp [pool,(mem_filter.mp hi).2]
  have eq : (∑ p, V (step take z p)) + (asking z).card * ((pool z).card:ℝ) = denom n * V z := by
    rw [←mul_one ((asking z).card * ((pool z).card:ℝ)),←pairs _ _ dis,←sum_add_distrib,
      show denom n * V z = ∑ _ : Pair n, V z by simp [denom]]
    apply sum_congr rfl; intro p _; unfold V; exact_mod_cast (charge z p).1
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ample : (n:ℝ) ≤ 4*(pool z).card := by exact_mod_cast (show n ≤ 4*(pool z).card by unfold Plenty at hz; omega)
  rw [eq_sub_of_add_eq eq,capacity hn]
  unfold V; field_simp; nlinarith [mul_le_mul_of_nonneg_left ample (Nat.cast_nonneg (α := ℝ) (asking z).card)]

end PopRAM.Recruit

set_option autoImplicit false
open MeasureTheory
namespace PopRAM.Drift

/-- Tests are on an ideal suffix process. Its initial state may depend on the
real system at the cut. The bound is uniform even when the cut is chosen later. -/
structure Test (n : ℕ) (Q : Type) where
  valid : (Fin n → Q) → Prop
  bad : (Fin n → Q) → Set (ℕ → Pair n)
  rate : ℝ
  nonneg : 0 ≤ rate
  meas : ∀ c, MeasurableSet (bad c)
  bound : ∀ c, valid c → (sched n).real (bad c) ≤ rate

namespace Test
variable {n : ℕ} {Q X : Type} (T : Test n Q)

def Pass (T : Test n Q) (δ : X → X → X × X) (c : Fin n → X) (pick : (Fin n → X) → (Fin n → Q))
    (ω : ℕ → Pair n) (H : ℕ) := ∀ s ≤ H,
  let z := pick (run δ c ω s)
  T.valid z → suffix s ω ∉ T.bad z

theorem risk (hn : 2 ≤ n) (δ : X → X → X × X) (c : Fin n → X)
    (pick : (Fin n → X) → (Fin n → Q)) (H : ℕ) :
    (sched n).real {ω | ¬T.Pass δ c pick ω H} ≤ ((H+1:ℕ):ℝ) * T.rate := by
  classical
  have inst := probability hn
  let E (a) := if T.valid (pick a) then T.bad (pick a) else ∅
  let bad (s) := {ω | suffix s ω ∈ E (run δ c ω s)}
  have one (s) : (sched n).real (bad s) ≤ T.rate := by
    apply fresh hn δ c s E
    · intro a; unfold E; split; exact T.meas _; exact MeasurableSet.empty
    intro a; unfold E; split
    · exact T.bound _ (by assumption)
    rw [measureReal_empty]; exact T.nonneg
  apply le_trans (measureReal_mono (μ := sched n) (s₂ := ⋃ j ∈ Finset.range (H+1), bad j) ?_ (measure_ne_top _ _))
  · apply (measureReal_biUnion_finset_le _ bad).trans
    simpa using Finset.sum_le_sum (s := Finset.range (H+1)) (fun j _ => one j)
  intro ω fail; by_contra miss; apply fail
  intro s le; dsimp only; intro h nope; apply miss; refine Set.mem_iUnion₂.mpr ⟨s,Finset.mem_range.mpr (by omega),?_⟩
  change suffix s ω ∈ E (run δ c ω s); unfold E; rw [if_pos h]; exact nope

noncomputable def hires (hn : 2 ≤ n) (B : ℕ) : Test n Recruit.Tag where
  valid := Recruit.Plenty
  bad := fun z => event Recruit.take z {a | ∃ i, a i = .need} B
  rate := Real.exp (B*(-1/(4*(n:ℝ)))) * n
  nonneg := by positivity
  meas := fun _ => measurableEvent ..
  bound := fun _ h => Recruit.late hn h B

noncomputable def relay (hn : 2 ≤ n) (B : ℕ) : Test n Backbone.Mark where
  valid := fun c => (Backbone.yes c).card = 1 ∧ n ≤ 2*((Backbone.yes c).card + (Backbone.no c).card)
  bad := fun z => event Backbone.pass z {a | 0 < (Backbone.no a).card} B
  rate := Real.exp (B*(-1/(4*(n:ℝ)))) * (n:ℝ)^2
  nonneg := by positivity
  meas := fun _ => measurableEvent ..
  bound := fun _ h => Backbone.late hn _ h.1 B h.2

end Test
end PopRAM.Drift

open MeasureTheory
set_option autoImplicit false
namespace PopRAM.Leveling
open Drift
variable {n : ℕ} {c : Fin n → Load}

noncomputable def risk (n t : ℕ) := 2 * (Real.exp (t * (-1 / (8712 * (n:ℝ)))) * (n * (66:ℝ)))

theorem concentration (hn : 2 ≤ n) (ok : Fit c) (t : ℕ) : prob mix c {z | ¬Close z} t ≤ risk n t := by
  have inst := probability hn
  obtain ⟨q,u,v⟩ := ok.bounds hn
  have cap := add_le_add (tail hn u t) (tail hn v t)
  rw [risk,two_mul]; unfold prob at cap ⊢
  apply le_trans _ ((measureReal_union_le _ _).trans cap)
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω h; by_contra bad; apply h
  simp only [Set.mem_union,event,Set.mem_setOf_eq,reflectRun,not_or,not_lt,Nat.le_zero] at bad
  exact tight bad.1 bad.2

noncomputable def test (hn : 2 ≤ n) (t : ℕ) : Test n Load where
  valid := Fit
  bad := fun c => event mix c {z | ¬Close z} t
  rate := risk n t
  nonneg := by unfold risk; positivity
  meas := fun _ => measurableEvent ..
  bound := fun _ h => concentration hn h t

theorem cannotWiden {l r : ℤ} (a b : Load) (ha : ∀ x, a = some x → l ≤ x ∧ x ≤ r)
    (hb : ∀ x, b = some x → l ≤ x ∧ x ≤ r) :
    (∀ x, (mix a b).1 = some x → l ≤ x ∧ x ≤ r) ∧ (∀ x, (mix a b).2 = some x → l ≤ x ∧ x ≤ r) := by
  cases a <;> cases b <;> simp [mix,unit] at * <;> (try split_ifs) <;> simp_all <;> omega

theorem Close.next (ok : Close c) (p : Pair n) : Close (step mix c p) := by
  have keep (l r : ℤ) (all : ∀ i x, c i = some x → l ≤ x ∧ x ≤ r) (i x) (hx : step mix c p i = some x) : l ≤ x ∧ x ≤ r := by
    have pair := cannotWiden _ _ (all p.1.1) (all p.1.2)
    unfold step at hx; split_ifs at hx
    · exact pair.1 _ hx
    · exact pair.2 _ hx
    exact all i _ hx
  intro i j x y a b
  have near (k z) (hz : c k = some z) : x ≤ z+3 ∧ z ≤ x+3 := by
    have u := keep (z-3) (z+3) (fun t w hw => ⟨by have := ok k t _ _ hz hw; omega,ok t k _ _ hw hz⟩) i x a
    omega
  have h := keep (x-3) (x+3) (fun k z hz => by have := near k z hz; omega) j y b
  omega

end PopRAM.Leveling

set_option autoImplicit false
open MeasureTheory
namespace PopRAM.Backbone
open Finset Drift
variable {n B H s : ℕ} {ω : ℕ → Pair n} {A : Finset (Fin n)} {a : Fin n}

def light (A : Finset (Fin n)) (a i : Fin n) : Mark :=
  if i = a then some true else if i ∈ A then some false else none

theorem start (hn : 2 ≤ n) (B) (size : n ≤ 2*A.card) (a : Fin n) : (Test.relay hn B).valid (light A a) := by
  have yesEq : yes (light A a) = {a} := by ext i; by_cases eq : i = a <;> simp [yes,light,eq]
  have noEq : no (light A a) = A.erase a := by
    apply Finset.ext; intro i; rw [no,Finset.mem_filter,Finset.mem_erase]
    by_cases x : i = a <;> by_cases y : i ∈ A <;> simp [light,x,y]
  have le : A.card ≤ (A.erase a).card + 1 := by rw [card_erase_eq_ite]; split <;> omega
  change (yes (light A a)).card = 1 ∧ n ≤ 2*((yes (light A a)).card + (no (light A a)).card)
  rw [yesEq,noEq,card_singleton]; exact ⟨rfl,by omega⟩

def Clear (A : Finset (Fin n)) (a : Fin n) (ω : ℕ → Pair n) (B : ℕ) :=
  ¬0 < (no (run pass (light A a) ω B)).card

theorem Clear.transfer (h : Clear A a ω B) (P : ℕ → Fin n → Prop) (seed : P 0 a)
    (stay : ∀ t < B, ∀ i, P t i → P (t+1) i)
    (send : ∀ t < B, (ω t).1.1 ∈ insert a A → (ω t).1.2 ∈ insert a A → P t (ω t).1.1 → P (t+1) (ω t).1.2) :
    ∀ i ∈ A, P B i := by
  let z := run pass (light A a) ω
  have roles (t) (i) : (z t i).isSome = true ↔ i ∈ insert a A := by
    induction t with
    | zero => by_cases eq : i = a <;> simp [z,run,light,eq]
    | succ t ih =>
      rw [←ih]; change (step pass (z t) (ω t) i).isSome = true ↔ _
      unfold step; split_ifs <;> subst_vars <;> try rfl
      all_goals rcases z t (ω t).1.1 with _|(_|_) <;> rcases z t (ω t).1.2 with _|(_|_) <;> rfl
  have loop (t) (le : t ≤ B) (i) (e : z t i = some true) : P t i := by
    induction t generalizing i with
    | zero => by_cases eq : i = a; exact eq.symm ▸ seed; simp [z,run,light,eq] at e
    | succ t ih =>
      have keep (hi : z t i = some true) := stay t le i (ih (by omega) i hi)
      change step pass (z t) (ω t) i = some true at e
      unfold step at e; split at e
      · rename_i eq; subst i; apply keep
        rcases p : z t (ω t).1.1 with _|(_|_) <;> rcases q : z t (ω t).1.2 with _|(_|_) <;> simp [p,q,pass] at e ⊢
      split at e
      · rename_i eq; subst i
        by_cases old : z t (ω t).1.2 = some true
        · exact keep old
        have hop : z t (ω t).1.1 = some true ∧ z t (ω t).1.2 = some false := by
          rcases p : z t (ω t).1.1 with _|(_|_) <;> rcases q : z t (ω t).1.2 with _|(_|_) <;> simp [p,q,pass] at old e ⊢
        exact send t le ((roles t _).mp (by rw [hop.1]; rfl)) ((roles t _).mp (by rw [hop.2]; rfl)) (ih (by omega) _ hop.1)
      exact keep e
  intro i hi; apply loop B le_rfl
  have present := (roles B i).mpr (mem_insert_of_mem hi)
  have notFalse : z B i ≠ some false := fun e => h (card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩⟩)
  rcases eq : z B i with _|(_|_) <;> simp [eq] at present notFalse ⊢

end PopRAM.Backbone

set_option autoImplicit false
open MeasureTheory
namespace PopRAM.Backbone
open Finset Drift
variable {n B H : ℕ} {ω : ℕ → Pair n} {A : Finset (Fin n)} {a : Fin n}

/-- Besides diffusion in the backbone, each site must initiate a contact with
some *other* member, including sites outside the backbone. -/
def contact (A : Finset (Fin n)) (a i : Fin n) :=
  if i = a then Recruit.Tag.need else if i ∈ A then .free else .busy

theorem enough (hn : 8 ≤ n) (size : n ≤ 2*A.card) (a) : Recruit.Plenty (contact A a) := by
  have asks : Recruit.asking (contact A a) = {a} := by ext i; by_cases eq : i = a <;> simp [Recruit.asking,contact,eq] <;> split <;> simp
  have free : Recruit.pool (contact A a) = A.erase a := by
    apply Finset.ext; intro i; rw [Recruit.pool,Finset.mem_filter,Finset.mem_erase]
    by_cases x : i = a <;> by_cases y : i ∈ A <;> simp [contact,x,y]
  have le : A.card ≤ (A.erase a).card + 1 := by rw [card_erase_eq_ite]; split <;> omega
  unfold Recruit.Plenty; rw [asks,free,card_singleton]; omega

theorem meets (noMiss : ¬∃ i, run Recruit.take (contact A a) ω B i = .need) :
    ∃ t < B, (ω t).1.1 = a ∧ (ω t).1.2 ∈ A := by
  by_contra! miss
  have same (t) (le : t ≤ B) : run Recruit.take (contact A a) ω t = contact A a := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [run,ih (by omega)]
      have inert : Recruit.take (contact A a (ω t).1.1) (contact A a (ω t).1.2) =
          (contact A a (ω t).1.1,contact A a (ω t).1.2) := by
        have off := miss t le; unfold contact; split_ifs <;> first | rfl | contradiction | exact False.elim (off (by assumption) (by assumption))
      funext i; rw [step,inert]; split_ifs <;> subst_vars <;> rfl
  apply noMiss; rw [same B le_rfl]; exact ⟨a,by simp [contact]⟩

def Links (A : Finset (Fin n)) (a : Fin n) (ω : ℕ → Pair n) (B : ℕ) :=
  Clear A a ω B ∧ ∃ t < B, (ω t).1.1 = a ∧ (ω t).1.2 ∈ A

variable {Q : Type}

def Network (δ : Q → Q → Q × Q) (init : Fin n → Q) (mask : (Fin n → Q) → Finset (Fin n))
    (ω : ℕ → Pair n) (B H : ℕ) := ∀ s ≤ H,
    let A := mask (run δ init ω s)
    n ≤ 2*A.card → ∀ a, Links A a (suffix s ω) B

theorem networkRisk (δ : Q → Q → Q × Q) (init : Fin n → Q) (mask : (Fin n → Q) → Finset (Fin n))
    (hn : 8 ≤ n) (B H : ℕ) :
    (sched n).real {ω | ¬Network δ init mask ω B H} ≤ n *
      (((H+1:ℕ):ℝ) * (Test.relay (n := n) (by omega) B).rate + ((H+1:ℕ):ℝ) * (Test.hires (n := n) (by omega) B).rate) := by
  have h : 2 ≤ n := by omega
  have inst := probability h
  let E (a : Fin n) := {ω | ¬(Test.relay h B).Pass δ init (fun c => light (mask c) a) ω H}
  let F (a : Fin n) := {ω | ¬(Test.hires h B).Pass δ init (fun c => contact (mask c) a) ω H}
  apply le_trans (measureReal_mono (μ := sched n) (s₂ := ⋃ a, E a ∪ F a) ?_ (measure_ne_top _ _))
  · apply (measureReal_iUnion_fintype_le _).trans
    have one (a) := (measureReal_union_le (μ := sched n) (E a) (F a)).trans
      (add_le_add ((Test.relay h B).risk h δ init _ H) ((Test.hires h B).risk h δ init _ H))
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_sum (s := univ) (fun a _ => one a)
  intro ω bad; by_contra miss; apply bad
  intro s le; dsimp only; intro size a
  have safe : ω ∉ E a ∪ F a := fun e => miss (Set.mem_iUnion.mpr ⟨a,e⟩)
  simp only [E,F,Set.mem_union,Set.mem_setOf_eq,not_or,not_not] at safe
  exact ⟨safe.1 s le (start h B size a),meets (safe.2 s le (enough (by omega) size a))⟩

end PopRAM.Backbone

set_option autoImplicit false
namespace PopRAM.Calendar
open Toss.Meter Drift

structure Scale (δ : ℝ) where
  K : ℕ
  L : ℕ
  r : ℕ
  density : 0 < δ
  long : 8712 * (3*δ*Real.log 2) < K
  ticks : 8*K + 3*δ*Real.log 2 < L*Real.log 2
  levels : 4*K < ((r:ℝ)-δ)*Real.log 2

theorem choose (δ : ℝ) (p : 0 < δ) : Nonempty (Scale δ) := by
  have h := Real.log_pos (by norm_num : (1:ℝ) < 2)
  obtain ⟨K,q⟩ := exists_nat_gt (8712 * (3*δ*Real.log 2))
  obtain ⟨L,z⟩ := exists_nat_gt ((8*K + 3*δ*Real.log 2)/Real.log 2)
  obtain ⟨r,a⟩ := exists_nat_gt (δ+4*K/Real.log 2)
  exact ⟨⟨K,L,r,p,q,(div_lt_iff₀ h).mp z,(div_lt_iff₀ h).mp (by linarith)⟩⟩

namespace Scale
variable {δ : ℝ} (c : Scale δ) {n w : ℕ}

def width (w : ℕ) := c.L*w
def block (n w : ℕ) := n*(c.K*w)

theorem positive : 0 < c.K ∧ 0 < c.L ∧ 0 < c.r := by
  have h := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have p := c.density
  have kp : 0 < (c.K:ℝ) := lt_trans (by positivity) c.long
  have lp : 0 < (c.L:ℝ)*Real.log 2 := lt_trans (by positivity) c.ticks
  have rp : 0 < ((c.r:ℝ)-δ)*Real.log 2 := lt_trans (by positivity) c.levels
  have a := pos_of_mul_pos_left lp h.le
  have b := pos_of_mul_pos_left rp h.le
  exact ⟨by exact_mod_cast kp,by exact_mod_cast a,by exact_mod_cast (show (0:ℝ) < c.r by linarith)⟩

structure Sized (n w : ℕ) : Prop where
  large : 8 ≤ n
  low : 2^w ≤ n
  high : n < 2^(3*w)

theorem Sized.logs (z : Sized n w) : w*Real.log 2 ≤ Real.log n ∧ Real.log n ≤ 3*w*Real.log 2 := by
  have n8 : (8:ℝ) ≤ n := by exact_mod_cast z.large
  have low := Real.log_le_log (by positivity : 0 < (2:ℝ)^w) (show (2:ℝ)^w ≤ n by exact_mod_cast z.low)
  have high := Real.log_le_log (by linarith : (0:ℝ)<n) (show (n:ℝ) ≤ 2^(3*w) by exact_mod_cast z.high.le)
  rw [Real.log_pow] at low high; push_cast at high; exact ⟨low,high⟩

theorem exponents (z : Sized n w) :
    Real.exp ((c.block n w : ℝ)*(-1/(8712*n))) ≤ (n:ℝ)^(-δ) ∧
    Real.exp ((c.block n w : ℝ)*(-1/(4*n))) ≤ (n:ℝ)^(-δ) ∧
    Real.exp ((c.block n w : ℝ)*(-1/(2*n))) ≤ (n:ℝ)^(-δ) ∧
    Real.exp (((2*c.block n w:ℕ):ℝ)*(4/(n:ℝ))) / 2^(c.width w) ≤ (n:ℝ)^(-δ) ∧
    1/(2:ℝ)^(c.width w) ≤ (n:ℝ)^(-δ) ∧
    Real.exp ((c.block n w:ℝ)*(4/(n:ℝ))) / (n:ℝ)^c.r ≤ (n:ℝ)^(-δ) := by
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by have := z.large; omega)
  have wp := Nat.cast_nonneg (α := ℝ) w
  have dp := c.density
  have slow := mul_le_mul_of_nonneg_right c.long.le wp
  have fast := mul_le_mul_of_nonneg_right c.ticks.le wp
  have height := mul_le_mul_of_nonneg_right c.levels.le wp
  have low := mul_le_mul_of_nonneg_left z.logs.1 (show 0 ≤ (c.r:ℝ)-δ from
    (pos_of_mul_pos_left (lt_of_le_of_lt (by positivity) c.levels) (Real.log_pos (by norm_num : (1:ℝ) < 2)).le).le)
  have high := mul_le_mul_of_nonneg_left z.logs.2 dp.le
  have e : (2:ℝ)^(c.width w) = Real.exp ((c.width w:ℝ)*Real.log 2) := by rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
  have f : (n:ℝ)^c.r = Real.exp (c.r*Real.log n) := by rw [Real.exp_nat_mul,Real.exp_log np]
  rw [e,f,Real.rpow_def_of_pos np,←Real.exp_sub,one_div,←Real.exp_neg,←Real.exp_sub]
  simp only [Real.exp_le_exp,block,width,Nat.cast_mul,Nat.cast_ofNat]
  have k := mul_nonneg (Nat.cast_nonneg (α := ℝ) c.K) wp
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> field_simp <;> linarith

end Scale
end PopRAM.Calendar

set_option autoImplicit false
open MeasureTheory
namespace PopRAM.Calendar
open Fine Drift
variable {n : ℕ}

def Limit (ω : ℕ → Pair n) (r B H : ℕ) := ∀ s ≤ H, ∀ a,
  (run update (seed a) (shiftBy s ω) B a).2 < r

theorem limitRisk (hn : 2 ≤ n) (r B H : ℕ) :
    (sched n).real {ω | ¬Limit ω r B H} ≤
      ((H+1:ℕ):ℝ) * (n * (Real.exp (B * (4/(n:ℝ))) * (n/(n:ℝ)^r))) := by
  have inst := probability hn
  let E := fun a : Fin n => event update (seed a) {z | r ≤ (z a).2} B
  let bad (j) := shiftBy j ⁻¹' ⋃ a : Fin n, E a
  have one (j) : (sched n).real (bad j) ≤ n*(Real.exp (B * (4/(n:ℝ))) * (n/(n:ℝ)^r)) := by
    unfold bad; rw [shiftProb hn _ (MeasurableSet.iUnion fun _ => measurableEvent ..)]
    apply (measureReal_iUnion_fintype_le E).trans
    simpa only [prob,E,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun a _ => fast hn a r B)
  apply le_trans (measureReal_mono (μ := sched n) (s₂ := ⋃ j ∈ Finset.range (H+1), bad j) ?_ (measure_ne_top _ _))
  · apply (measureReal_biUnion_finset_le _ bad).trans
    simpa using Finset.sum_le_sum (s := Finset.range (H+1)) (fun j _ => one j)
  intro ω fail; by_contra miss; apply fail
  intro s le a; by_contra! high
  exact miss (Set.mem_iUnion₂.mpr ⟨s,Finset.mem_range.mpr (by omega),Set.mem_iUnion.mpr ⟨a,high⟩⟩)

/-- A clock that only advances against eligible responders is dominated by an
unrestricted epidemic clock, even if eligibility itself changes with time. -/
structure Paced (ω : ℕ → Pair n) (a : Fin n) (x : ℕ → Fin n → ℕ) (s u : ℕ) : Prop where
  top : ∀ i, x s i ≤ x s a
  cap : ∀ t, s ≤ t → t < u → ∀ i, x (t+1) i ≤ x t i ∨
    (i = (ω t).1.2 ∧ x (t+1) i ≤ x t (ω t).1.1) ∨
    (i = (ω t).1.1 ∧ i = a ∧ x (t+1) i ≤ x t (ω t).1.2 + 1)

variable {ω : ℕ → Pair n} {a : Fin n} {x : ℕ → Fin n → ℕ} {s u r B H : ℕ}

theorem Paced.upper (p : Paced ω a x s u) (limit : Limit ω r B H) (le : s ≤ H) (len : u ≤ s+B)
    (lo : s ≤ u) : x u a < x s a + r := by
  let z := run update (seed a) (shiftBy s ω)
  have track (j) (bound : s+j ≤ u) : ∀ i, x (s+j) i ≤ x s a + (z j i).2 := by
    induction j with
    | zero => intro i; exact p.top i
    | succ j ih =>
      have old := ih (by omega)
      intro i; rw [←Nat.add_assoc]
      let q := ω (s+j)
      change x (s+j+1) i ≤ x s a + (tick (z j) q i).2
      rcases p.cap (s+j) (by omega) (by omega) i with slow|⟨e,b⟩|⟨e,rfl,b⟩
      · exact slow.trans ((old i).trans (Nat.add_le_add_left (grow (z j) q i) _))
      · rw [e] at b ⊢; exact b.trans ((old _).trans (Nat.add_le_add_left (transmit q) _))
      have role : (z j q.1.1).1 = true := ((runInvariant closed (start i) (shiftBy s ω) j).role _).mpr e.symm
      have val : (z j q.1.2).2 + 1 ≤ (tick (z j) q i).2 := by
        rw [show i = q.1.1 from e]; simp [tick,step,update,role]
      exact b.trans ((Nat.succ_le_succ (old q.1.2)).trans (by omega))
  have mono : Monotone fun j => (z j a).2 := monotone_nat_of_le_succ fun _ => grow _ _ _
  have bound := track (u-s) (by omega) a
  rw [Nat.add_sub_of_le lo] at bound
  exact bound.trans_lt (Nat.add_lt_add_left ((mono (show u-s ≤ B by omega)).trans_lt (limit s le a)) _)

end PopRAM.Calendar

set_option autoImplicit false
open MeasureTheory
namespace PopRAM.Calendar
open Drift Backbone Finset
variable {n H B s : ℕ} {ω : ℕ → Pair n} {A : Finset (Fin n)} {a : Fin n}

/-- A window pinned to a particular set of relays. Membership is a proof
parameter, not information given to any protocol agent. -/
def Strong (A : Finset (Fin n)) (ω : ℕ → Pair n) (B H : ℕ) :=
  ∀ s ≤ H, ∀ a, Links A a (suffix s ω) B

theorem Strong.push (h : Strong A ω B H) (le : s ≤ H) {P : ℕ → Fin n → Prop} (start : P s a)
    (keep : ∀ t, s ≤ t → t < s+B → ∀ i, P t i → P (t+1) i)
    (send : ∀ t, s ≤ t → t < s+B → (ω t).1.1 ∈ insert a A → (ω t).1.2 ∈ insert a A →
      P t (ω t).1.1 → P (t+1) (ω t).1.2) : ∀ i ∈ A, P (s+B) i := by
  apply (h s le a).1.transfer (fun j => P (s+j)) start
  · intro t lt i e; rw [←Nat.add_assoc]; exact keep _ (by omega) (by omega) i e
  intro t lt x y e; rw [←Nat.add_assoc]; exact send (s+t) (by omega) (by omega) x y e

theorem Strong.touch (h : Strong A ω B H) (le : s ≤ H) (i : Fin n) :
    ∃ t, s ≤ t ∧ t < s+B ∧ (ω t).1.1 = i ∧ (ω t).1.2 ∈ A := by
  obtain ⟨t,lt,e,d⟩ := (h s le i).2
  exact ⟨s+t,by omega,by omega,e,d⟩

theorem Strong.fan (h : Strong A ω B H) (le : s+B ≤ H) {P : ℕ → Fin n → Prop} (start : P s a)
    (keep : ∀ t, s ≤ t → t < s+2*B → ∀ i, P t i → P (t+1) i)
    (send : ∀ t, s ≤ t → t < s+B → (ω t).1.1 ∈ insert a A → (ω t).1.2 ∈ insert a A →
      P t (ω t).1.1 → P (t+1) (ω t).1.2)
    (get : ∀ t, s+B ≤ t → t < s+2*B → (ω t).1.2 ∈ A → P t (ω t).1.2 → P (t+1) (ω t).1.1) :
    ∀ i, P (s+2*B) i := by
  have relay := h.push (by omega : s ≤ H) start (fun t lo hi => keep t lo (by omega)) send
  have stable {u v : ℕ} (hu : s ≤ u) (le : u ≤ v) (hv : v ≤ s+2*B) {i} (p : P u i) : P v i := by
    induction v,le using Nat.le_induction with
    | base => exact p
    | succ v lo ih => exact keep v (by omega) (by omega) i (ih (by omega))
  intro i
  obtain ⟨t,lo,hi,eq,active⟩ := h.touch le i
  rw [←eq]; apply stable (u := t+1) (by omega) (by omega) le_rfl
  apply get t lo (by omega) active
  exact stable (by omega) lo (by omega) (relay _ active)

/-- Every interval in which the active set is constant inherits the network
tests, without ever taking a union over all possible active sets. -/
theorem stable {Q : Type} {δ : Q → Q → Q × Q} {init : Fin n → Q}
    {mask : (Fin n → Q) → Finset (Fin n)} (g : Network δ init mask ω B H)
    (size : n ≤ 2*A.card) {k : ℕ} (hold : ∀ t ≤ k, mask (run δ init ω (s+t)) = A) (le : s+k ≤ H) :
    Strong A (suffix s ω) B k := by
  intro t ht a
  have eq : suffix t (suffix s ω) = suffix (s+t) ω := by funext i; simp [suffix,Nat.add_assoc]
  rw [eq]; have h := g (s+t) (by omega); dsimp only at h; rw [hold t ht] at h; exact h size a

end PopRAM.Calendar

set_option autoImplicit false
namespace PopRAM.Calendar
open Finset
variable {n B H s u r : ℕ} {A : Finset (Fin n)} {ω : ℕ → Pair n} {a : Fin n} {x : ℕ → Fin n → ℕ}

/-- Local conditions required of an eligible-clock segment. `endAt` can be
the first failed release, so this statement never assumes future progress. -/
structure Segment (ω : ℕ → Pair n) (A : Finset (Fin n)) (a : Fin n) (x : ℕ → Fin n → ℕ) (endAt : ℕ) : Prop where
  leader : a ∈ A
  top : ∀ t ≤ endAt, ∀ i, x t i ≤ x t a
  stay : ∀ t < endAt, ∀ i, x t i ≤ x (t+1) i
  slow : ∀ t < endAt, ∀ i, x (t+1) i ≤ x t i ∨
    (i = (ω t).1.2 ∧ x (t+1) i ≤ x t (ω t).1.1) ∨
    (i = (ω t).1.1 ∧ i = a ∧ x (t+1) i ≤ x t (ω t).1.2 + 1)
  spread : ∀ t < endAt, (ω t).1.1 ∈ A → (ω t).1.2 ∈ A → x t (ω t).1.1 ≤ x (t+1) (ω t).1.2
  increment : ∀ t < endAt, (ω t).1.1 = a → (ω t).1.2 ∈ A → x t (ω t).1.2 < x (t+1) a

namespace Segment
variable {T : ℕ} (c : Segment ω A a x T)
include c

theorem grows (le : s ≤ u) (cap : u ≤ T) (i) : x s i ≤ x u i := by
  induction u,le using Nat.le_induction with
  | base => exact le_rfl
  | succ u _ ih => exact (ih (by omega)).trans (c.stay u cap i)

theorem upper (limit : Limit ω r B H) (le : s ≤ u) (cap : u ≤ T) (len : u ≤ s+B) (hs : s ≤ H) :
    x u a < x s a + r := by
  have e : Paced ω a x s u := ⟨c.top _ (le.trans cap),fun t _ lt => c.slow t (lt.trans_le cap)⟩
  exact e.upper limit hs len le

theorem hold (limit : Limit ω r B H) (k : ℕ) (le : s ≤ u) (cap : u ≤ T) (len : u ≤ s+k*B) (hs : u ≤ H) :
    x u a ≤ x s a + k*r := by
  induction k generalizing u with
  | zero => simp only [zero_mul,add_zero] at len ⊢; rw [le.antisymm len]
  | succ k ih =>
    let v := min u (s+k*B)
    have lo : s ≤ v := le_min le (by omega)
    have hi : v ≤ u := min_le_left ..
    have prev := ih lo (hi.trans cap) (min_le_right ..) (hi.trans hs)
    rw [Nat.succ_mul] at len ⊢
    have bound := c.upper limit hi cap (by unfold v; omega) (hi.trans hs)
    omega

theorem pulse (g : Strong A ω B H) (hs : s+B ≤ H) (cap : s+2*B ≤ T) : x s a < x (s+2*B) a := by
  have got : ∀ i ∈ A, x s a ≤ x (s+B) i := by
    apply g.push (P := fun t i => x s a ≤ x t i) (a := a) (by omega) le_rfl
    · intro t lo hi i h; exact h.trans (c.stay t (by omega) i)
    intro t lo hi p q h; rw [insert_eq_of_mem c.leader] at p q
    exact h.trans (c.spread t (by omega) p q)
  obtain ⟨t,lo,hi,e,p⟩ := g.touch hs a
  have h := (got _ p).trans (c.grows lo (by omega) _)
  exact (h.trans_lt (c.increment t (by omega) e p)).trans_le (c.grows (by omega) cap a)

theorem due (g : Strong A ω B H) (k : ℕ) (hs : s+k*(2*B) ≤ H) (cap : s+k*(2*B) ≤ T) :
    x s a + k ≤ x (s+k*(2*B)) a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,←Nat.add_assoc] at hs cap ⊢
    rw [←Nat.add_assoc s (k*(2*B))]
    exact (ih (by omega) (by omega)).trans_lt (c.pulse g (by omega) cap)

end Segment
end PopRAM.Calendar

set_option autoImplicit false
open MeasureTheory
namespace PopRAM.Calendar.Scale
open Drift Toss.Meter Backbone
variable {n w H : ℕ} {δ : ℝ} (c : Scale δ)

/-- Five deterministic tests suffice. In particular the masks and reaction
loads are read from the configuration, not fixed by the construction. -/
structure Tests {Q : Type} (hn : 8 ≤ n) (w H : ℕ) (δ' : Q → Q → Q × Q) (init : Fin n → Q)
    (mask : (Fin n → Q) → Finset (Fin n)) (hire : (Fin n → Q) → Fin n → Recruit.Tag)
    (load : (Fin n → Q) → Fin n → Leveling.Load) (ω : ℕ → Pair n) : Prop where
  vote : Reliable ω (c.width w) (c.width w) (c.block n w) H
  pace : Limit ω c.r (c.block n w) H
  links : Network δ' init mask ω (c.block n w) H
  copies : (Test.hires (n := n) (by omega) (c.block n w)).Pass δ' init hire ω H
  mix : (Leveling.test (n := n) (by omega) (c.block n w)).Pass δ' init load ω H

private theorem also (hn : 2 ≤ n) (a b : (ℕ → Pair n) → Prop) (x y : ℝ)
    (u : (sched n).real {ω | ¬a ω} ≤ x) (v : (sched n).real {ω | ¬b ω} ≤ y) :
    (sched n).real {ω | ¬(a ω ∧ b ω)} ≤ x+y := by
  have inst := probability hn
  apply le_trans _ ((measureReal_union_le _ _).trans (add_le_add u v))
  apply measureReal_mono _ (measure_ne_top _ _); intro ω h
  by_cases e : a ω
  · exact .inr (fun p => h ⟨e,p⟩)
  exact .inl e

noncomputable def bill (n H : ℕ) (d : ℝ) :=
  let J := ((H+1:ℕ):ℝ)
  let N := (n:ℝ)
  J*(d*N + N*(d*N^2)) + N^2*d +
    (J*(N*(d*N)) + (N*(J*(d*N^2)+J*(d*N)) + (J*(d*N) + J*(2*(d*(N*66))))))

theorem price {Q : Type} (ok : Sized n w) (H : ℕ) (δ' : Q → Q → Q × Q) (init : Fin n → Q)
    (mask : (Fin n → Q) → Finset (Fin n)) (hire : (Fin n → Q) → Fin n → Recruit.Tag)
    (load : (Fin n → Q) → Fin n → Leveling.Load) :
    (sched n).real {ω | ¬c.Tests ok.large w H δ' init mask hire load ω} ≤ bill n H ((n:ℝ)^(-δ)) := by
  have hn : 2 ≤ n := by have := ok.large; omega
  have inst := probability hn
  let B := c.block n w; let D := c.width w
  have joint := also hn _ _ _ _ (risk hn D D B H) (also hn _ _ _ _ (limitRisk hn c.r B H)
    (also hn _ _ _ _ (networkRisk δ' init mask ok.large B H) (also hn _ _ _ _
      ((Test.hires hn B).risk hn δ' init hire H) ((Leveling.test hn B).risk hn δ' init load H))))
  apply le_trans _ (joint.trans ?_)
  · apply measureReal_mono _ (measure_ne_top _ _); rintro ω bad ⟨a,b,d,e,f⟩; exact bad ⟨a,b,d,e,f⟩
  obtain ⟨p,q,a,b,d,e⟩ := c.exponents ok
  simp only [Test.hires,Test.relay,Leveling.test,Leveling.risk,danger,bill,B,D]
  rw [show Real.exp (((2*c.block n w:ℕ):ℝ)*(4/(n:ℝ))) * (n/(2:ℝ)^c.width w) =
    (Real.exp (((2*c.block n w:ℕ):ℝ)*(4/(n:ℝ))) / 2^c.width w)*n by ring,
    show Real.exp ((c.block n w:ℝ) * (4/(n:ℝ))) * (n/(n:ℝ)^c.r) = (Real.exp ((c.block n w:ℝ) * (4/(n:ℝ))) / n^c.r)*n by ring]
  gcongr

theorem paid (large : 144 ≤ n) (cap : H+1 ≤ n^7) (η : ℝ) :
    bill n H ((n:ℝ)^(-(η+11))) ≤ (n:ℝ)^(-η) := by
  have np : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hn : (144:ℝ) ≤ n := by exact_mod_cast large
  have top : ((H+1:ℕ):ℝ) ≤ (n:ℝ)^7 := by exact_mod_cast cap
  let d := (n:ℝ)^(-(η+11))
  have dp : 0 < d := by unfold d; positivity
  have eq : (n:ℝ)^(-η) = (n:ℝ)^11*d := by
    unfold d; rw [←Real.rpow_natCast,←Real.rpow_add np]; congr 1; push_cast; ring
  rw [eq]; unfold bill; dsimp only
  calc
    _ = ((((H+1:ℕ):ℝ) * (2*(n:ℝ)^3 + 2*n^2 + 134*n) + n^2)*d) := by ring
    _ ≤ ((n:ℝ)^7 * (2*(n:ℝ)^3 + 2*n^2 + 134*n) + n^2)*d := by gcongr
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ dp.le
      have h : (1:ℝ) ≤ n := by linarith
      linarith [show 0 ≤ (n:ℝ)^10 by positivity,pow_le_pow_right₀ h (show 2 ≤ 10 by decide),pow_le_pow_right₀ h (show 8 ≤ 10 by decide),
        pow_le_pow_right₀ h (show 9 ≤ 10 by decide),mul_le_mul_of_nonneg_right hn (show 0 ≤ (n:ℝ)^10 by positivity)]

end PopRAM.Calendar.Scale

set_option autoImplicit false
namespace PopRAM.Release

/-- The controller's choice at a release may be speculative. A site checks the
choice exactly once, at its own departure from that epoch. -/
structure Script (Q C : Type) where
  react : ℕ → C → Q → Q → Q × Q
  leave : ℕ → C → C → Q → Option Q

structure Node (Q : Type) where
  epoch : ℕ
  body : Q
  deriving DecidableEq

namespace Script
variable {n : ℕ} {Q C : Type} (M : Script Q C) (w : ℕ → C)

/-- Interleaving after erasing packet traffic, timers and other silent actions.
A pair interaction across epochs has no effect on application data. -/
inductive Act : (Fin n → Node Q) → (Fin n → Node Q) → Prop where
  | react (z : Fin n → Node Q) (p : Pair n) (r : ℕ) (x y : Q)
      (a : z p.1.1 = ⟨r,x⟩) (b : z p.1.2 = ⟨r,y⟩) :
      Act z (fun i => if i = p.1.1 then ⟨r,(M.react r (w r) x y).1⟩ else
        if i = p.1.2 then ⟨r,(M.react r (w r) x y).2⟩ else z i)
  | leave (z : Fin n → Node Q) (i : Fin n) (y : Q)
      (pass : M.leave (z i).epoch (w (z i).epoch) (w ((z i).epoch+1)) (z i).body = some y) :
      Act z (Function.update z i ⟨(z i).epoch+1,y⟩)

abbrev Trace := Relation.ReflTransGen (M.Act (n := n) w)

def Round (r : ℕ) (u v : Fin n → Q) : Prop := ∃ z, Reachable (M.react r (w r)) u z ∧
    ∀ i, M.leave r (w r) (w (r+1)) (z i) = some (v i)

def Replay : ℕ → ℕ → (Fin n → Q) → (Fin n → Q) → Prop
  | _,0,u,v => u = v
  | r,k+1,u,v => ∃ z, M.Round w r u z ∧ Replay (r+1) k z v

/-- One distinguished epoch. Project all earlier steps up to this layer, all
later steps away. `front` is the vector just before releases; it still records
an early leaver's value even if that site has already advanced much further. -/
structure Slice (r : ℕ) (u : Fin n → Q) (z : Fin n → Node Q) where
  floor : ∀ i, r ≤ (z i).epoch
  front : Fin n → Q
  path : Reachable (M.react r (w r)) u front
  current : ∀ i, (z i).epoch = r → (z i).body = front i
  prior : ∀ i, r < (z i).epoch → ∃ y, M.leave r (w r) (w (r+1)) (front i) = some y
  future : ∀ after : Fin n → Q, (∀ i, r < (z i).epoch → M.leave r (w r) (w (r+1)) (front i) = some (after i)) →
    M.Trace w (fun i => ⟨r+1,after i⟩) (fun i => if r < (z i).epoch then z i else ⟨r+1,after i⟩)

end Script
end PopRAM.Release

set_option autoImplicit false
namespace PopRAM.Release.Script
variable {n r : ℕ} {Q C : Type} {M : Script Q C} {w : ℕ → C}
    {u : Fin n → Q} {z : Fin n → Node Q}

def frozen (r : ℕ) (u : Fin n → Q) := fun i => Node.mk r (u i)
def clip (r : ℕ) (z : Fin n → Node Q) (after : Fin n → Q) :=
  fun j => if r < (z j).epoch then z j else ⟨r+1,after j⟩

theorem Slice.initial (M : Script Q C) (w : ℕ → C) (r : ℕ) (u : Fin n → Q) :
    Nonempty (M.Slice w r u (frozen r u)) := by
  refine ⟨⟨fun _ => le_rfl,u,Relation.ReflTransGen.refl,fun _ _ => rfl,fun _ e => False.elim ((lt_irrefl _) e),?_⟩⟩
  intro v _; simp [frozen]; exact Relation.ReflTransGen.refl

theorem Slice.advance (s : M.Slice w r u z) (i : Fin n) (y : Q)
    (pass : M.leave (z i).epoch (w (z i).epoch) (w ((z i).epoch+1)) (z i).body = some y) :
    Nonempty (M.Slice w r u (Function.update z i ⟨(z i).epoch+1,y⟩)) := by
  have old := s.floor i
  refine ⟨⟨?_,s.front,s.path,?_,?_,?_⟩⟩
  · intro j; by_cases e : j = i
    · subst j; simp; omega
    rw [Function.update_of_ne e]; exact s.floor j
  · intro j; by_cases e : j = i
    · subst j; simp; omega
    rw [Function.update_of_ne e]; exact s.current j
  · intro j; by_cases e : j = i
    · subst j; intro _; rcases old.eq_or_lt with same|hi
      · rw [s.current i same.symm,←same] at pass; exact ⟨_,pass⟩
      exact s.prior i hi
    rw [Function.update_of_ne e]; exact s.prior j
  intro v hv
  have before : M.Trace w (frozen (r+1) v) (clip r z v) := by
    apply s.future; intro j h; apply hv
    by_cases e : j = i
    · subst j; simp; omega
    rw [Function.update_of_ne e]; exact h
  have top : r < (z i).epoch+1 := by omega
  have eq : clip r (Function.update z i ⟨(z i).epoch+1,y⟩) v = Function.update (clip r z v) i ⟨(z i).epoch+1,y⟩ := by
    funext j; by_cases e : j = i <;> simp [clip,e,top]
  change M.Trace w (frozen (r+1) v) (clip r (Function.update z i ⟨(z i).epoch+1,y⟩) v)
  rw [eq]
  rcases old.eq_or_lt with same|hi
  · have now := hv i (by simp [top])
    rw [s.current i same.symm,←same] at pass; rw [pass] at now
    have e : clip r z v i = ⟨(z i).epoch+1,y⟩ := by simp [clip,←same,Option.some.inj now]
    rw [←e,Function.update_eq_self]; exact before
  have e : clip r z v i = z i := if_pos hi
  have a := Act.leave (M := M) (w := w) (clip r z v) i y (by rw [e]; exact pass)
  rw [e] at a; exact Relation.ReflTransGen.tail before a

end PopRAM.Release.Script

set_option autoImplicit false
namespace PopRAM.Release.Script
variable {n r : ℕ} {Q C : Type} {M : Script Q C} {w : ℕ → C}
    {u : Fin n → Q} {z : Fin n → Node Q}

def paint (z : Fin n → Node Q) (p : Pair n) (k : ℕ) (res : Q × Q) :=
  fun i => if i = p.1.1 then Node.mk k res.1 else if i = p.1.2 then Node.mk k res.2 else z i

theorem Slice.react (s : M.Slice w r u z) (p : Pair n) (k : ℕ) (x y : Q)
    (a : z p.1.1 = ⟨k,x⟩) (b : z p.1.2 = ⟨k,y⟩) :
    Nonempty (M.Slice w r u (paint z p k (M.react k (w k) x y))) := by
  let d := M.react k (w k) x y
  have epoch (i) : (paint z p k d i).epoch = (z i).epoch := by
    unfold paint; split_ifs <;> subst_vars <;> simp [a,b]
  have floor (i) : r ≤ (paint z p k d i).epoch := by rw [epoch]; exact s.floor i
  have early : r ≤ k := by have h := s.floor p.1.1; rwa [a] at h
  rcases early.eq_or_lt with same|late
  · subst k
    let f := step (M.react r (w r)) s.front p
    have ax : s.front p.1.1 = x := (s.current p.1.1 (by rw [a])).symm.trans (by rw [a])
    have by' : s.front p.1.2 = y := (s.current p.1.2 (by rw [b])).symm.trans (by rw [b])
    have off (i) (h : r < (z i).epoch) : f i = s.front i := by
      unfold f step; split_ifs <;> subst_vars <;> simp [a,b] at h ⊢
    refine ⟨⟨floor,f,Relation.ReflTransGen.tail s.path ⟨p,rfl⟩,?_,?_,?_⟩⟩
    · intro i hi; rw [epoch] at hi
      simp only [paint,f,step,ax,by']; split_ifs <;> try rfl
      exact s.current i hi
    · intro i hi; rw [epoch] at hi; rw [off i hi]; exact s.prior i hi
    intro v hv
    have pre := s.future v (by intro i hi; have e := hv i ((epoch i).symm ▸ hi); rwa [off i hi] at e)
    have eq : clip r (paint z p r d) v = clip r z v := by
      funext i; unfold clip; rw [epoch]; unfold paint; split_ifs <;> subst_vars <;> simp_all [d]
    change M.Trace w (frozen (r+1) v) (clip r (paint z p r d) v)
    rw [eq]; exact pre
  refine ⟨⟨floor,s.front,s.path,?_,?_,?_⟩⟩
  · intro i hi; rw [epoch] at hi
    have ax : i ≠ p.1.1 := by rintro rfl; simp [a] at hi; omega
    have by' : i ≠ p.1.2 := by rintro rfl; simp [b] at hi; omega
    simp only [paint,if_neg ax,if_neg by']; exact s.current i hi
  · intro i hi; rw [epoch] at hi; exact s.prior i hi
  intro v hv
  have pre := s.future v (by intro i hi; exact hv i (by rw [epoch]; exact hi))
  have eq : clip r (paint z p k d) v = paint (clip r z v) p k d := by
    funext i; unfold clip paint; split_ifs <;> subst_vars <;> simp_all
  change M.Trace w (frozen (r+1) v) (clip r (paint z p k d) v)
  rw [eq]; apply Relation.ReflTransGen.tail pre
  exact Act.react (clip r z v) p k x y (by simp [clip,a,late]) (by simp [clip,b,late])

end PopRAM.Release.Script

set_option autoImplicit false
namespace PopRAM.Release.Script
variable {n r k : ℕ} {Q C : Type} {M : Script Q C} {w : ℕ → C}
    {u v : Fin n → Q} {z : Fin n → Node Q}

theorem slice (path : M.Trace w (frozen r u) z) : Nonempty (M.Slice w r u z) := by
  induction path with
  | refl => exact Slice.initial ..
  | tail _ act ih =>
    obtain ⟨s⟩ := ih
    cases act with
    | react p l x y a b => exact s.react p l x y a b
    | leave i y pass => exact s.advance i y pass

theorem peel (path : M.Trace w (frozen r u) z) (past : ∀ i, r < (z i).epoch) :
    ∃ y, M.Round w r u y ∧ M.Trace w (frozen (r+1) y) z := by
  obtain ⟨s⟩ := slice path
  choose y eq using (fun i => s.prior i (past i))
  refine ⟨y,⟨s.front,s.path,eq⟩,?_⟩
  have trace := s.future y (fun i _ => eq i)
  simp only [if_pos (past _)] at trace; exact trace

theorem replay (path : M.Trace w (frozen r u) (frozen (r+k) v))
    (done : ∀ x y, M.react (r+k) (w (r+k)) x y = (x,y)) : M.Replay w r k u v := by
  induction k generalizing u r with
  | zero =>
    rw [Nat.add_zero] at done path
    obtain ⟨s⟩ := slice path
    have same (x : Fin n → Q) (p : Pair n) : step (M.react r (w r)) x p = x := by
      funext i; rw [step,done]; split_ifs <;> subst_vars <;> rfl
    have stable {b : Fin n → Q} (h : Reachable (M.react r (w r)) u b) : u = b := by
      induction h with
      | refl => rfl
      | tail _ e ih => obtain ⟨p,rfl⟩ := e; rw [same]; exact ih
    rw [Replay]; exact (stable s.path).trans (funext fun i => (s.current i rfl).symm)
  | succ k ih =>
    obtain ⟨y,first,tail⟩ := peel path (by intro i; simp [frozen])
    rw [Replay]; refine ⟨y,first,?_⟩
    have eq : r+(k+1) = r+1+k := by omega
    rw [eq] at tail done; exact ih tail done

end PopRAM.Release.Script

set_option autoImplicit false
namespace PopRAM.Release.Script
variable {n r : ℕ} {Q C : Type} {M : Script Q C} {w w' : ℕ → C}
    {u v z : Fin n → Node Q}

theorem Act.forward (one : M.Act w u v) (i) : (u i).epoch ≤ (v i).epoch := by
  cases one with
  | react p k x y a b => dsimp only; split_ifs <;> subst_vars <;> simp [a,b]
  | leave j y check => by_cases e : i = j <;> simp [e]

theorem forward (path : M.Trace w u v) (i) : (u i).epoch ≤ (v i).epoch := by
  induction path with
  | refl => exact le_rfl
  | tail _ e ih => exact ih.trans (e.forward i)

/-- Extending the packet log cannot invalidate earlier steps. -/
theorem extend (path : M.Trace w u v) (cap : ∀ i, (v i).epoch ≤ r) (same : ∀ j ≤ r, w j = w' j) : M.Trace w' u v := by
  induction path with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ e ih =>
    have low (i) := (e.forward i).trans (cap i)
    apply Relation.ReflTransGen.tail (ih low)
    cases e with
    | react p k x y a b =>
      have le : k ≤ r := by have h := low p.1.1; rwa [a] at h
      rw [same k le]; exact Act.react _ p k x y a b
    | leave i y ok =>
      have le := cap i; rw [Function.update_self] at le
      rw [same _ (low i),same _ le] at ok; exact Act.leave _ i y ok

theorem arrive (path : M.Trace w u z) (i) (y : Q)
    (check : M.leave (z i).epoch (w (z i).epoch) (w ((z i).epoch+1)) (z i).body = some y) :
    M.Trace w u (Function.update z i ⟨(z i).epoch+1,y⟩) := Relation.ReflTransGen.tail path (.leave z i y check)

/-- A sleeping bit may logically consume several identity commands in one
physical interaction. Only the next due index needs to be stored. -/
theorem skip (path : M.Trace w u z) (i) (le : (z i).epoch ≤ r)
    (idle : ∀ j, (z i).epoch ≤ j → j < r → M.leave j (w j) (w (j+1)) (z i).body = some (z i).body) :
    M.Trace w u (Function.update z i ⟨r,(z i).body⟩) := by
  induction r,le using Nat.le_induction with
  | base => simpa using path
  | succ j lo ih =>
    have h := ih (fun t ht lt => idle t ht (by omega))
    have e := arrive h i (z i).body (by simp only [Function.update_self]; exact idle j lo (by omega))
    simpa only [Function.update_self,Function.update_idem] using e

theorem double (path : M.Trace w u z) (i j : Fin n) (ne : i ≠ j) (x y : Q)
    (a : M.leave (z i).epoch (w (z i).epoch) (w ((z i).epoch+1)) (z i).body = some x)
    (b : M.leave (z j).epoch (w (z j).epoch) (w ((z j).epoch+1)) (z j).body = some y) :
    M.Trace w u (Function.update (Function.update z i ⟨(z i).epoch+1,x⟩) j ⟨(z j).epoch+1,y⟩) := by
  have e := arrive (arrive path i x a) j y (by rw [Function.update_of_ne ne.symm]; exact b)
  rwa [Function.update_of_ne ne.symm] at e

end PopRAM.Release.Script

set_option autoImplicit false
namespace PopRAM.Coding
open Recovery

/-- Prove the algorithms on unbounded clocks and ordinary records. Only the
subset actually required on the timely branch needs a finite encoding. -/
structure Design (u v : ℕ) (Q : Type) where
  start : Option (Fin u) → Q
  label : Q → Option (Fin u)
  out : Q → Option (Fin v)
  act : Q → Q → Q × Q
  init : ∀ i, label (start i) = i
  carry : ∀ x y, label (act x y).1 = label x ∧ label (act x y).2 = label y

namespace Design
variable {u v n : ℕ} {Q : Type} (d : Design u v Q)

def correct (goal : Fin v → ℕ) : Set (Fin n → Q) := {c | Silent d.act c ∧
    ∀ j, (Finset.univ.filter fun i => d.out (c i) = some j).card = goal j}

structure Book (d : Design u v Q) where
  words : Finset Q
  contains : ∀ i, d.start i ∈ words

namespace Book
variable (b : Book d)

abbrev State {d : Design u v Q} (b : Book d) := Option (Fin u) ⊕ ↥b.words

variable {d}

def read : b.State → Q := Sum.elim d.start Subtype.val

def alarm (x : b.State) := x.isLeft

noncomputable def put (x : Q) : b.State := by
  classical
  exact if h : x ∈ b.words then .inr ⟨x,h⟩ else .inl (d.label x)

def clean (c : Fin n → b.State) := ∀ i, b.alarm (c i) ≠ true

noncomputable def update (x y : b.State) : b.State × b.State :=
  if b.alarm x || b.alarm y then (x,y) else
    (b.put (d.act (b.read x) (b.read y)).1,b.put (d.act (b.read x) (b.read y)).2)

noncomputable def protocol : SimProtocol u v := by
  classical
  exact { Q := b.State, δ := b.update, ι := fun i => b.put (d.start (some i)), q₀ := b.put (d.start none), out := d.out ∘ b.read }

theorem card : Fintype.card b.protocol.Q = u+1+b.words.card := by
  change Fintype.card b.State = _; simp [State]

theorem init (lab : Fin n → Option (Fin u)) : b.protocol.init lab = b.put ∘ d.start ∘ lab := by
  funext i; simp only [SimProtocol.init,Function.comp_apply]; cases lab i <;> rfl

theorem proper {x : Q} (ok : x ∈ b.words) : b.read (b.put x) = x ∧ b.alarm (b.put x) ≠ true := by
  classical
  simp [read,put,ok,alarm]

theorem kept (x : Q) : d.label (b.read (b.put x)) = d.label x := by
  classical
  unfold put; split <;> simp [read,d.init]

noncomputable def reset (p : SimProtocol u v) : Guard b.protocol p := by
  let f (x) := (d.label (b.read x)).elim p.q₀ p.ι
  refine ⟨b.alarm,f,?_,?_,?_⟩
  · change (d.label (b.read (b.put (d.start none)))).elim _ _ = _; rw [b.kept,d.init]; rfl
  · intro i; change (d.label (b.read (b.put (d.start (some i))))).elim _ _ = _; rw [b.kept,d.init]; rfl
  intro x y; change f (b.update x y).1 = f x ∧ f (b.update x y).2 = f y
  unfold update; split <;> simp [f,b.kept,d.carry]

end Book
end Design
end PopRAM.Coding

set_option autoImplicit false
namespace PopRAM.Coding.Design.Book
open Recovery
variable {u v n : ℕ} {Q : Type} {d : Design u v Q} (b : Book d)

theorem step_write {z : Fin n → Q} (fit : ∀ i, z i ∈ b.words) (p : Pair n) :
    step b.update (b.put ∘ z) p = b.put ∘ step d.act z p := by
  have h (i) := b.proper (fit i)
  have e (i j) : b.update (b.put (z i)) (b.put (z j)) =
      (b.put (d.act (z i) (z j)).1,b.put (d.act (z i) (z j)).2) := by
    simp [update,Bool.or_eq_true_iff,(h i).1,(h j).1,(h i).2,(h j).2]
  funext i; simp only [step,Function.comp_apply,e]; split_ifs <;> rfl

theorem runs {lab : Fin n → Option (Fin u)} {ω : ℕ → Pair n} {t : ℕ}
    (fit : ∀ j < t, ∀ i, run d.act (d.start ∘ lab) ω j i ∈ b.words) :
    run b.protocol.δ (b.protocol.init lab) ω t = b.put ∘ run d.act (d.start ∘ lab) ω t := by
  induction t with
  | zero => exact b.init lab
  | succ t ih =>
    rw [run,ih (fun i lt => fit i (by omega)),run]
    exact b.step_write (fit t (by omega)) _

theorem complete {z : Fin n → Q} (fit : ∀ i, z i ∈ b.words) {goal : Fin v → ℕ} (good : z ∈ d.correct goal) :
    b.put ∘ z ∈ b.protocol.Correct goal := by
  have h (i) := b.proper (fit i)
  constructor
  · intro i j ne
    change b.update (b.put (z i)) (b.put (z j)) = _
    simp [update,Bool.or_eq_true,(h i).2,(h j).2,(h i).1,(h j).1,good.1 i j ne] <;> rfl
  intro j
  change (Finset.univ.filter fun i => d.out (b.read (b.put (z i))) = some j).card = _
  simp only [(h _).1]; exact good.2 j

theorem sound {z : Fin n → b.State} (ok : b.clean z) :
    (∀ i, b.read (z i) ∈ b.words) ∧ b.put ∘ (b.read ∘ z) = z := by
  have eq (i) : b.read (z i) ∈ b.words ∧ b.put (b.read (z i)) = z i := by
    have := ok i; cases e : z i with
    | inl x => simp [e,alarm] at this
    | inr y => exact ⟨y.property,by simp [read,put,y.property]⟩
  exact ⟨fun i => (eq i).1,funext fun i => (eq i).2⟩

theorem persists {z : Fin n → b.State} (p : Pair n) (ok : b.clean (step b.update z p)) : b.clean z := by
  intro i h; apply ok i
  unfold step; split_ifs <;> subst_vars <;> simp [update,h]

theorem project {z : Fin n → b.State} (p : Pair n) (ok : b.clean (step b.update z p)) :
    b.read ∘ step b.update z p = step d.act (b.read ∘ z) p := by
  obtain ⟨fits,eq⟩ := b.sound (b.persists p ok)
  have a := b.step_write (z := b.read ∘ z) fits p; rw [eq] at a
  rw [a] at ok ⊢; funext i
  have safe := ok i
  simp only [Function.comp_apply] at safe ⊢
  unfold put at safe ⊢; split
  · rfl
  rename_i miss; simp [alarm,miss] at safe

end PopRAM.Coding.Design.Book

set_option autoImplicit false
namespace PopRAM.Coding.Design.Book
open Recovery
variable {u v n : ℕ} {Q : Type} {d : Design u v Q} (b : Book d)
    {I : (Fin n → Q) → Prop} {S : Set (Fin n → Q)} {f : (Fin n → Q) → ℕ}

def active (I : (Fin n → Q) → Prop) (z : Fin n → b.State) := b.clean z → I (b.read ∘ z)

open scoped Classical in
noncomputable def fuel (f : (Fin n → Q) → ℕ) (z : Fin n → b.State) := if b.clean z then f (b.read ∘ z)+1 else 0

theorem start (lab : Fin n → Option (Fin u)) (ok : I (d.start ∘ lab)) (f : (Fin n → Q) → ℕ) :
    b.active I (b.protocol.init lab) ∧ b.fuel f (b.protocol.init lab) = f (d.start ∘ lab)+1 := by
  rw [b.init]
  have fit : b.clean (b.put ∘ d.start ∘ lab) := fun i => (b.proper (b.contains (lab i))).2
  have eq : b.read ∘ (b.put ∘ d.start ∘ lab) = d.start ∘ lab := funext fun i => (b.proper (b.contains (lab i))).1
  rw [active,fuel,if_pos fit,eq]; exact ⟨fun _ => ok,rfl⟩

theorem lift (goal : Fin v → ℕ) (g : Gauge d.act S I f)
    (terminal : ∀ z, (∀ i, z i ∈ b.words) → z ∈ S → z ∈ d.correct goal) :
    Gauge (n := n) b.update (b.protocol.Correct goal ∪ {z | ∃ i, b.alarm (z i) = true}) (b.active I) (b.fuel f) := by
  classical
  constructor
  · intro z hz p
    by_cases next : b.clean (step b.update z p)
    · have old := b.persists p next
      have e := g.next _ (hz old) p
      rw [←b.project p next] at e
      exact ⟨fun _ => e.1,by simpa [fuel,old,next] using e.2⟩
    exact ⟨fun e => (next e).elim,by simp [fuel,next]⟩
  intro z hz bad
  have old : b.clean z := fun i e => bad (.inr ⟨i,e⟩)
  have miss : b.read ∘ z ∉ S := by
    intro e; obtain ⟨fit,eq⟩ := b.sound old
    have hit := b.complete (z := b.read ∘ z) fit (terminal _ fit e); rw [eq] at hit; exact bad (.inl hit)
  obtain ⟨p,hp⟩ := g.drops _ (hz old) miss
  refine ⟨p,?_⟩
  by_cases next : b.clean (step b.update z p)
  · simpa [fuel,next,old,b.project p next] using hp
  simp [fuel,next,old]

end PopRAM.Coding.Design.Book

set_option autoImplicit false
open MeasureTheory
namespace PopRAM.Coding.Design
variable {u v n : ℕ} {Q : Type} {d : Design u v Q}

noncomputable def image {D : Type} [Fintype D] (decode : D → Q) (init : ∀ i, ∃ x, decode x = d.start i) : Book d := by
  classical
  refine ⟨Finset.univ.image decode,fun i => ?_⟩
  obtain ⟨x,e⟩ := init i; exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,e⟩

theorem size {D : Type} [Fintype D] (decode : D → Q) (init : ∀ i, ∃ x, decode x = d.start i) :
    Fintype.card (image decode init).protocol.Q ≤ u+1+Fintype.card D := by
  rw [Book.card]; apply Nat.add_le_add_left
  classical
  exact Finset.card_image_le.trans (le_of_eq Finset.card_univ)

namespace Book
variable (b : Book d)

def timely (lab : Fin n → Option (Fin u)) (goal : Fin v → ℕ) (H : ℕ) (ω : ℕ → Pair n) :=
  ∃ t ≤ H, run d.act (d.start ∘ lab) ω t ∈ d.correct goal ∧ ∀ s ≤ t, ∀ i, run d.act (d.start ∘ lab) ω s i ∈ b.words

theorem transfer (lab : Fin n → Option (Fin u)) (goal : Fin v → ℕ) (H : ℕ) :
    let sim := b.protocol
    sched n {ω | ¬ ∃ t ≤ H, run sim.δ (sim.init lab) ω t ∈ sim.Correct goal ∧
      ∀ s ≤ t, ∀ i, b.alarm (run sim.δ (sim.init lab) ω s i) ≠ true} ≤ sched n {ω | ¬ b.timely lab goal H ω} := by
  apply measure_mono; rintro ω bad ⟨t,le,done,fit⟩
  apply bad; refine ⟨t,le,?_,?_⟩
  · rw [b.runs (fun i lt => fit i lt.le)]; exact b.complete (fit t le_rfl) done
  intro s hs i; erw [b.runs (lab := lab) (ω := ω) (t := s) (fun j lt => fit j (lt.le.trans hs))]
  exact (b.proper (fit s hs i)).2

end Book
end PopRAM.Coding.Design

open MeasureTheory
open scoped ENNReal
set_option autoImplicit false
namespace PopRAM.Coding.Design.Book
open Calendar Recovery
variable {u v n w H : ℕ} {Q : Type} {d : Design u v Q} (b : Book d)

/-- Functional hypotheses on the reference path. No protocol components can
inspect `lab` globally: the concrete implementation uses only `d.start`. -/
structure Contract (lab : Fin n → Option (Fin u)) (goal : Fin v → ℕ) (w H k : ℕ) (η : ℝ) where
  large : 144 ≤ n
  size : Scale.Sized n w
  horizon : H+1 ≤ n^7
  scale : Scale (η+11)
  mask : (Fin n → Q) → Finset (Fin n)
  hire : (Fin n → Q) → Fin n → Recruit.Tag
  load : (Fin n → Q) → Fin n → Leveling.Load
  timely : ∀ ω, scale.Tests size.large w H d.act (d.start ∘ lab) mask hire load ω → b.timely lab goal H ω
  invariant : (Fin n → Q) → Prop
  start : invariant (d.start ∘ lab)
  rank : (Fin n → Q) → ℕ
  cap : rank (d.start ∘ lab) + 1 ≤ k
  success : Set (Fin n → Q)
  terminal : ∀ z, (∀ i, z i ∈ b.words) → z ∈ success → z ∈ d.correct goal
  drift : Gauge d.act success invariant rank

variable {b} {lab : Fin n → Option (Fin u)} {goal : Fin v → ℕ} {η : ℝ} {k : ℕ}

theorem Contract.fast (h : b.Contract lab goal w H k η) :
    let sim := b.protocol
    sched n {ω | ¬ ∃ t ≤ H, run sim.δ (sim.init lab) ω t ∈ sim.Correct goal ∧
      ∀ s ≤ t, ∀ i, b.alarm (run sim.δ (sim.init lab) ω s i) ≠ true} ≤ whpBound n η := by
  have inst := Drift.probability (n := n) (by have := h.large; omega)
  apply (b.transfer lab goal H).trans
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)).mpr
  have p := h.scale.price h.size H d.act (d.start ∘ lab) h.mask h.hire h.load
  apply le_trans _ (p.trans (Scale.paid h.large h.horizon η))
  exact measureReal_mono (fun ω e good => e (h.timely ω good))

theorem Contract.residual (h : b.Contract lab goal w H k η) :
    let sim := b.protocol
    ∀ z, Reachable sim.δ (sim.init lab) z →
    ∫⁻ ω, (hit sim.δ z (sim.Correct goal ∪ {a | ∃ i, b.alarm (a i) = true}) ω : ℝ≥0∞) ∂sched n ≤
      ((n*n*k : ℕ) : ℝ≥0∞) := by
  obtain ⟨ok,e⟩ := b.start lab h.start h.rank
  exact (b.lift goal h.drift h.terminal).residual (by have := h.large; omega) ok (e.trans_le h.cap)

theorem Contract.backup (h : b.Contract lab goal w H k η) (p : SimProtocol u v) (j : ℕ)
    (cert : Slow.Work p.δ (p.Correct goal) j (p.init lab)) :
    let S := (b.reset p).sim
    sched n {ω | hit S.δ (S.init lab) (S.Correct goal) ω = ⊤} = 0 ∧
    (∀ z, Reachable S.δ (S.init lab) z → ∫⁻ ω, (hit S.δ z (S.Correct goal) ω : ℝ≥0∞) ∂sched n ≤
      ((n*n*(k+1+(j+n)) : ℕ) : ℝ≥0∞)) ∧
    sched n {ω | (H : ℕ∞) < hit S.δ (S.init lab) (S.Correct goal) ω} ≤ whpBound n η := by
  obtain ⟨ok,e⟩ := b.start lab h.start h.rank
  obtain ⟨sure,bound⟩ := (b.reset p).stable goal (by have := h.large; omega) lab ok
    (b.lift goal h.drift h.terminal) (e.trans_le h.cap) cert
  refine ⟨sure,bound,((b.reset p).inherits goal lab H).trans ?_⟩
  apply le_trans _ h.fast
  apply measure_mono; rintro ω miss ⟨t,le,a,g⟩
  exact miss ⟨t,le,a,fun s hs ⟨i,bad⟩ => g s hs i bad⟩

end PopRAM.Coding.Design.Book

set_option autoImplicit false
open MeasureTheory PopRAM
open scoped ENNReal
namespace PopRAM.Backup

local instance : MeasurableSpace ℕ∞ := borel _
local instance : BorelSpace ℕ∞ := ⟨rfl⟩

private def splice {X : Type*} (k : ℕ) (p : (ℕ → X) × (ℕ → X)) (i : ℕ) : X :=
  if i < k then p.1 i else p.2 i

private lemma spliceMeas {X : Type*} [MeasurableSpace X] (k : ℕ) : Measurable (splice (X := X) k) := by
  apply measurable_pi_lambda; intro i
  by_cases h : i < k <;> simp [splice,h] <;> fun_prop

private lemma spliceLaw {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (k : ℕ) :
    let P := Measure.infinitePi (fun _ : ℕ => μ)
    (P.prod P).map (splice k) = P := by
  dsimp only
  apply Measure.eq_infinitePi
  intro s t ht
  classical
  let l := s.filter (· < k)
  let r := s.filter (fun i => ¬ i < k)
  have pre : splice k ⁻¹' Set.pi (s : Set ℕ) t = (Set.pi (l : Set ℕ) t) ×ˢ (Set.pi (r : Set ℕ) t) := by
    ext p; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, l,r, Finset.mem_filter]
    constructor
    · intro h; exact ⟨fun i hi => by simpa [splice,hi.2] using h i hi.1,
                       fun i hi => by simpa [splice,hi.2] using h i hi.1⟩
    · rintro ⟨hl,hr⟩ i hi
      by_cases hk : i < k
      · simpa [splice,hk] using hl i ⟨hi,hk⟩
      · simpa [splice,hk] using hr i ⟨hi,hk⟩
  have hmeas := (measurableSet_pi s.countable_toSet).2 (Or.inl fun i _ => ht i)
  rw [Measure.map_apply (spliceMeas k) hmeas, pre, Measure.prod_prod,
      Measure.infinitePi_pi _ (fun i _ => ht i), Measure.infinitePi_pi _ (fun i _ => ht i)]
  exact Finset.prod_filter_mul_prod_filter_not s (· < k) _

variable {Q : Type*} {n : ℕ} (δ : Q → Q → Q × Q) (c : Fin n → Q) (S : Set (Fin n → Q))

private lemma agreeRun (ω ω' : ℕ → Pair n) (t : ℕ) (h : ∀ i < t, ω i = ω' i) :
    run δ c ω t = run δ c ω' t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [run]; rw [ih (fun i hi => h i (by omega)), h t (by omega)]

private lemma reachableRun (ω : ℕ → Pair n) (t : ℕ) : Reachable δ c (run δ c ω t) := by
  induction t with
  | zero => exact Relation.ReflTransGen.refl
  | succ t ih => exact ih.tail ⟨ω t,rfl⟩

private lemma tailHit (ω : ℕ → Pair n) (k : ℕ) : (k : ℕ∞) < hit δ c S ω ↔ ∀ i ≤ k, run δ c ω i ∉ S := by
  rw [← ENat.natCast_add_one_le_iff, hit]; simp only [le_iInf_iff]
  constructor
  · intro h i hik hi; have hb : k+1 ≤ i := by exact_mod_cast h i hi
    omega
  · intro h i hi; have hki : k+1 ≤ i := by by_contra! lt; exact h i (by omega) hi
    exact_mod_cast hki

private lemma hitBy (ω : ℕ → Pair n) (k : ℕ) : hit δ c S ω ≤ k ↔ ∃ i ≤ k, run δ c ω i ∈ S := by
  rw [← not_lt, tailHit]; push Not; rfl

private lemma runSetMeas [Nonempty (Pair n)] (i : ℕ) : MeasurableSet {ω | run δ c ω i ∈ S} := by
  classical
  let pick (ω : ℕ → Pair n) (t : Fin i) := ω t
  let ext (v : Fin i → Pair n) (t : ℕ) := if h : t < i then v ⟨t,h⟩ else Classical.choice ‹Nonempty (Pair n)›
  have hm : Measurable pick := by unfold pick; fun_prop
  have : {ω | run δ c ω i ∈ S} = pick ⁻¹' {v | run δ c (ext v) i ∈ S} := by
    ext ω; apply iff_of_eq; change (run δ c ω i ∈ S) = (run δ c (ext (pick ω)) i ∈ S)
    rw [agreeRun δ c ω (ext (pick ω)) i (fun t ht => by simp [ext,pick,ht])]
  rw [this]; exact hm (Set.to_countable _).measurableSet

private lemma hitMeas [Nonempty (Pair n)] : Measurable (hit δ c S) := by
  classical
  have eq : hit δ c S = fun ω => ⨅ i : ℕ, if run δ c ω i ∈ S then (i : ℕ∞) else ⊤ := by
    funext ω; unfold hit; congr 1; funext i; by_cases h : run δ c ω i ∈ S <;> simp [h]
  rw [eq]; apply Measurable.iInf; intro i
  exact measurable_const.ite (runSetMeas δ c S i) measurable_const

private lemma restarted (u v : ℕ → Pair n) (A j : ℕ) :
    run δ c (splice A (u,v)) (A+j) = run δ (run δ c u A) (fun i => v (A+i)) j := by
  induction j with
  | zero => exact agreeRun δ c _ u A (fun i hi => by simp [splice,hi])
  | succ j ih =>
    change step δ (run δ c (splice A (u,v)) (A+j)) (splice A (u,v) (A+j)) = step δ _ (v (A+j))
    rw [ih]; simp [splice]

private lemma runBound (u v : ℕ → Pair n) (A : ℕ) :
    hit δ c S (splice A (u,v)) ≤ (A : ℕ∞) + hit δ (run δ c u A) S (fun i => v (A+i)) := by
  generalize hh : hit δ (run δ c u A) S (fun i => v (A+i)) = t
  induction t using WithTop.recTopCoe with
  | top => change _ ≤ (A : ℕ∞) + ⊤; simp
  | coe j =>
    obtain ⟨i,hi,hs⟩ := (hitBy δ (run δ c u A) S _ j).mp hh.le
    change _ ≤ (A : ℕ∞) + (j : ℕ∞)
    rw [← Nat.cast_add]
    exact (hitBy δ c S _ _).mpr ⟨A+i,by omega, by rwa [restarted]⟩

theorem residual {Q : Type*} {n : ℕ} (δ : Q → Q → Q × Q) (c₀ : Fin n → Q)
    (S : Set (Fin n → Q)) (A : ℕ) (ε D : ℝ≥0∞)
    (hA : sched n {ω | (A : ℕ∞) < hit δ c₀ S ω} ≤ ε)
    (hD : ∀ c, Reachable δ c₀ c → ∫⁻ ω, (hit δ c S ω : ℝ≥0∞) ∂(sched n) ≤ D) :
    ∫⁻ ω, (hit δ c₀ S ω : ℝ≥0∞) ∂(sched n) ≤ (A : ℝ≥0∞) + ε * D := by
  classical
  by_cases hn : 2 ≤ n
  · let P := sched n
    let : IsProbabilityMeasure P := by dsimp [P,sched]; rw [dif_pos hn]; infer_instance
    let : Nonempty (Pair n) := ⟨⟨(⟨0,by omega⟩,⟨1,by omega⟩),by simp [Fin.ext_iff]⟩⟩
    let H := fun c (ω : ℕ → Pair n) => (hit δ c S ω : ℝ≥0∞)
    let bad := {ω | (A : ℕ∞) < hit δ c₀ S ω}
    have hm (c) : Measurable (H c) := (measurable_of_countable _).comp (hitMeas δ c S)
    have hb : MeasurableSet bad := measurableSet_lt measurable_const (hitMeas δ c₀ S)
    have law : (P.prod P).map (splice A) = P := by dsimp [P,sched]; rw [dif_pos hn]; exact spliceLaw _ A
    have shift : P.map (fun (ω : ℕ → Pair n) i => ω (A+i)) = P := by
      dsimp [P,sched]; rw [dif_pos hn]; exact Measure.map_infinitePi_infinitePi_of_inj (by intro i j (h : A+i = A+j); omega)
    change (∫⁻ ω, H c₀ ω ∂P) ≤ _
    calc
      _ = ∫⁻ u, ∫⁻ v, H c₀ (splice A (u,v)) ∂P ∂P := by
        calc
          _ = ∫⁻ p, H c₀ (splice A p) ∂(P.prod P) := by rw [← lintegral_map (hm _) (spliceMeas A), law]
          _ = _ := lintegral_prod _ ((hm _).comp (spliceMeas A)).aemeasurable
      _ ≤ ∫⁻ u, ((A : ℝ≥0∞) + bad.indicator (fun _ => D) u) ∂P := by
        apply lintegral_mono; intro u
        change (∫⁻ v, H c₀ (splice A (u,v)) ∂P) ≤ (A : ℝ≥0∞) + bad.indicator (fun _ => D) u
        by_cases hu : u ∈ bad
        · rw [Set.indicator_of_mem hu]
          calc
            _ ≤ ∫⁻ v, ((A : ℝ≥0∞) + H (run δ c₀ u A) (fun i => v (A+i))) ∂P := by
              apply lintegral_mono; intro v
              simpa [H, ENat.toENNReal_add] using ENat.toENNReal_mono (runBound δ c₀ S u v A)
            _ = (A : ℝ≥0∞) + ∫⁻ v, H (run δ c₀ u A) v ∂P := by
              rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
                  ← lintegral_map (hm _) (show Measurable (fun (v : ℕ → Pair n) i => v (A+i)) by fun_prop), shift]
            _ ≤ _ := add_le_add_right (hD _ (reachableRun δ c₀ u A)) _
        · rw [Set.indicator_of_notMem hu, add_zero]
          have he : hit δ c₀ S u ≤ A := not_lt.mp hu
          obtain ⟨i, hi, hs⟩ := (hitBy δ c₀ S u A).mp he
          calc
            _ ≤ ∫⁻ _ : ℕ → Pair n, (A : ℝ≥0∞) ∂P := by
              apply lintegral_mono; intro v
              have hh := (hitBy δ c₀ S (splice A (u,v)) A).mpr ⟨i,hi, by
                rwa [agreeRun δ c₀ _ u i (fun j hj => by simp [splice, show j < A by omega])]⟩
              exact ENat.toENNReal_mono hh
            _ = _ := by simp
      _ = (A : ℝ≥0∞) + P bad * D := by
        rw [lintegral_add_left measurable_const, lintegral_indicator hb]; simp [mul_comm]
      _ ≤ _ := add_le_add_right (mul_le_mul_left hA D) _
  · simp [sched, hn]

end PopRAM.Backup

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
namespace PopRAM.Backup
variable {n j k H : ℕ} {η : ℝ}

theorem rare (hn : 2 ≤ n) (η : ℝ) (pos : 0 < η) (e : ℕ) : whpBound n (η+e) ≤ whpBound n η ∧
    whpBound n (η+e) * (n:ℝ≥0∞)^e ≤ 1 := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have p : (0:ℝ) < n := by linarith
  constructor
  · apply ENNReal.ofReal_le_ofReal; exact Real.rpow_le_rpow_of_exponent_le h (by linarith)
  have e' : (n:ℝ)^(-(η+e)) * (n:ℝ)^e = (n:ℝ)^(-η) := by
    rw [←Real.rpow_natCast,←Real.rpow_add p]; congr 1; ring
  rw [whpBound,←ENNReal.ofReal_natCast,←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_mul (by positivity),e']
  exact ENNReal.ofReal_le_one.mpr (Real.rpow_le_one_of_one_le_of_nonpos h (by linarith))

theorem finish {Q : Type} (δ : Q → Q → Q × Q) (init : Fin n → Q) (S : Set (Fin n → Q))
    (hn : 2 ≤ n) (η : ℝ) (pos : 0 < η) (e cost : ℕ) (time : H+1 ≤ cost)
    (late : sched n {ω | (H : ℕ∞) < hit δ init S ω} ≤ whpBound n (η+e))
    (bound : ∀ z, Reachable δ init z → ∫⁻ ω, (hit δ z S ω : ℝ≥0∞) ∂sched n ≤ (n:ℝ≥0∞)^e) :
    (∫⁻ ω, (hit δ init S ω : ℝ≥0∞) ∂sched n ≤ (cost:ℝ≥0∞)) ∧
    sched n {ω | (cost:ℕ∞) < hit δ init S ω} ≤ whpBound n η := by
  obtain ⟨risk,paid⟩ := rare hn η pos e
  constructor
  · apply (residual δ init S H _ _ late bound).trans
    apply (add_le_add_right paid (H:ℝ≥0∞)).trans; exact_mod_cast time
  apply le_trans _ (late.trans risk); apply measure_mono
  intro ω bad; exact lt_trans (show (H : ℕ∞) < cost by exact_mod_cast (show H < cost from time)) bad

end PopRAM.Backup

set_option autoImplicit false
namespace PopRAM.Calendar
open Finset
variable {n B H r T : ℕ} {A : Finset (Fin n)} {ω : ℕ → Pair n} {a : Fin n} {x : ℕ → Fin n → ℕ}

/-- Rounds are released every m leader levels. Using cut times rather than
sampling at an unproved stopping-time distribution lets us reuse all tests. -/
def Began (x : ℕ → Fin n → ℕ) (a : Fin n) (m j s : ℕ) :=
  x s a = j*m ∧ ∀ t < s, x t a < j*m

namespace Segment
variable (c : Segment ω A a x T)
include c

theorem one (s) (lt : s < T) : x (s+1) a ≤ x s a+1 := by
  rcases c.slow s lt a with h|⟨_,h⟩|⟨_,_,h⟩
  · omega
  · have := c.top s lt.le (ω s).1.1; omega
  have := c.top s lt.le (ω s).1.2; omega

theorem begins (zero : x 0 a = 0) (g : Strong A ω B H) (m j : ℕ)
    (hs : j*m*(2*B) ≤ H) (cap : j*m*(2*B) ≤ T) : ∃ s ≤ j*m*(2*B), Began x a m j s := by
  have reach := c.due (s := 0) g (j*m) (by omega) (by omega)
  simp only [zero,zero_add] at reach
  have e : ∃ t, j*m ≤ x t a := ⟨_,reach⟩
  let s := Nat.find e
  have le : s ≤ j*m*(2*B) := Nat.find_min' e reach
  have min (t) (lt : t < s) : x t a < j*m := lt_of_not_ge (Nat.find_min e lt)
  refine ⟨s,le,le_antisymm ?_ (Nat.find_spec e),min⟩
  cases eq : s with
  | zero => rw [zero]; exact Nat.zero_le _
  | succ t => have u := c.one t (by omega); have l := min t (by omega); omega

theorem slack {m j s t k : ℕ} (limit : Limit ω r B H) (beginAt : Began x a m j s)
    (enough : k*r < m) (lo : s ≤ t) (cap : t ≤ T) (hs : t ≤ H) (len : t ≤ s+k*B) :
    j*m ≤ x t a ∧ x t a < (j+1)*m := by
  have u := c.hold limit k lo cap len hs
  have l := c.grows lo cap a
  rw [Nat.succ_mul]; have := beginAt.1; omega

end Segment
end PopRAM.Calendar

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
namespace PopRAM.Coding

/-- The population algorithm is chosen before the input and labelling. -/
structure Kit (P : PProgram) (C w K : ℕ) (η : ℝ) where
  Q : Type
  design : Design (P.TR w) (P.TP w) Q
  book : design.Book
  states : Fintype.card book.protocol.Q ≤ K*(P.rho' w + w)*w*P.S w
  H : ℕ
  bound : H+1 ≤ K*P.nPop C w*w^2*P.S w
  works : ∀ k ∈ P.adm w, ∀ lab : Fin (P.nPop C w) → Option (Fin (P.TR w)), HasCounts lab k →
    Nonempty (book.Contract lab (P.out w k) w H (P.nPop C w ^ 8) η)

def Built (P : PProgram) := ∀ C : ℕ, 2 ≤ C → ∀ η : ℝ, 0 < η → ∃ K w₀ : ℕ,
    ∀ w ≥ w₀, Nonempty (Kit P C w K η)

def Reserve (P : PProgram) := ∀ C : ℕ, 2 ≤ C → ∃ K w₀ : ℕ, ∀ w ≥ w₀,
    ∃ p : SimProtocol (P.TR w) (P.TP w), Fintype.card p.Q ≤ K * P.rho' w * w^2 ∧
    ∀ k ∈ P.adm w, ∀ lab : Fin (P.nPop C w) → Option (Fin (P.TR w)), HasCounts lab k →
      Slow.Work p.δ (p.Correct (P.out w k)) (P.nPop C w ^ 8) (p.init lab)

variable {P : PProgram}

theorem envelope (P : PProgram) {w K : ℕ} (pos : 0 < w) :
    K * (P.rho' w + w)*w*P.S w ≤ (2*K) * P.rho' w * w^2 * P.S w := by
  have u : 0 < P.rho' w := by unfold PProgram.rho'; omega
  have a := Nat.le_mul_of_pos_left w u
  have b := Nat.le_mul_of_pos_right (P.rho' w) pos
  calc
    _ ≤ K * (2*(P.rho' w*w)) * w * P.S w := by gcongr; omega
    _ = _ := by ring

theorem slack {n : ℕ} (hn : 144 ≤ n) : n*n*(n^8+1+(n^8+n)) ≤ n^11 := by
  have e : n ≤ n^8 := Nat.le_self_pow (by decide) _
  have le : n^8+1+(n^8+n) ≤ n^8*n := by nlinarith
  exact (Nat.mul_le_mul_left (n*n) le).trans_eq (by ring)

end PopRAM.Coding

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
namespace PopRAM.Coding
variable {P : PProgram}

theorem improved (ready : Built P) :
    ∀ C : ℕ, 2 ≤ C → ∀ η : ℝ, 0 < η → ∃ K w₀ : ℕ, ∀ w ≥ w₀,
      ∃ Sim : SimProtocol (P.TR w) (P.TP w), ∃ Anom : Set Sim.Q,
        Fintype.card Sim.Q ≤ K * (P.rho' w + w) * w * P.S w ∧
        ∀ k ∈ P.adm w, ∀ lab : Fin (P.nPop C w) → Option (Fin (P.TR w)), HasCounts lab k →
          sched (P.nPop C w)
              {ω | ¬ ∃ t : ℕ, t ≤ K * P.nPop C w * (P.rho' w * w + w ^ 2 * P.S w) ∧
                run Sim.δ (Sim.init lab) ω t ∈ Sim.Correct (P.out w k) ∧
                ∀ s ≤ t, ∀ a, run Sim.δ (Sim.init lab) ω s a ∉ Anom}
            ≤ whpBound (P.nPop C w) η ∧
          ∀ c : Fin (P.nPop C w) → Sim.Q, Reachable Sim.δ (Sim.init lab) c →
            ∫⁻ ω, (hit Sim.δ c (Sim.Correct (P.out w k) ∪ {c' | ∃ a, c' a ∈ Anom}) ω : ℝ≥0∞)
                ∂(sched (P.nPop C w))
              ≤ (P.nPop C w : ℝ≥0∞) ^ K := by
  intro C hC η pos
  obtain ⟨a,w₀,make⟩ := ready C hC η pos
  refine ⟨max a 10,w₀,?_⟩
  intro w hw; obtain ⟨z⟩ := make w hw
  refine ⟨z.book.protocol,{x | z.book.alarm x = true},z.states.trans (by gcongr; omega),?_⟩
  intro k adm lab counts; obtain ⟨ok⟩ := z.works k adm lab counts
  have le : z.H ≤ max a 10 * P.nPop C w * (P.rho' w * w + w^2 * P.S w) := by
    apply (Nat.le_of_succ_le z.bound).trans
    rw [mul_assoc (a*P.nPop C w)]; gcongr <;> omega
  constructor
  · apply le_trans _ ok.fast; apply measure_mono
    rintro ω miss ⟨t,hi,good,safe⟩; exact miss ⟨t,hi.trans le,good,safe⟩
  intro x hx
  apply (ok.residual x hx).trans
  have hn := ok.large
  exact_mod_cast (show P.nPop C w * P.nPop C w * P.nPop C w ^ 8 ≤ P.nPop C w ^ max a 10 by
    rw [show P.nPop C w * P.nPop C w * P.nPop C w ^ 8 = P.nPop C w ^ 10 by ring]
    exact Nat.pow_le_pow_right (by omega) (by omega))

theorem basic (ready : Built P) :
    ∀ C : ℕ, 2 ≤ C → ∀ η : ℝ, 0 < η → ∃ K w₀ : ℕ, ∀ w ≥ w₀,
      ∃ Sim : SimProtocol (P.TR w) (P.TP w), ∃ Anom : Set Sim.Q,
        Fintype.card Sim.Q ≤ K * P.rho' w * w ^ 2 * P.S w ∧
        ∀ k ∈ P.adm w, ∀ lab : Fin (P.nPop C w) → Option (Fin (P.TR w)), HasCounts lab k →
          sched (P.nPop C w)
              {ω | ¬ ∃ t : ℕ, t ≤ K * P.nPop C w * (P.rho' w * w + w ^ 2 * P.S w) ∧
                run Sim.δ (Sim.init lab) ω t ∈ Sim.Correct (P.out w k) ∧
                ∀ s ≤ t, ∀ a, run Sim.δ (Sim.init lab) ω s a ∉ Anom}
            ≤ whpBound (P.nPop C w) η ∧
          ∀ c : Fin (P.nPop C w) → Sim.Q, Reachable Sim.δ (Sim.init lab) c →
            ∫⁻ ω, (hit Sim.δ c (Sim.Correct (P.out w k) ∪ {c' | ∃ a, c' a ∈ Anom}) ω : ℝ≥0∞)
                ∂(sched (P.nPop C w))
              ≤ (P.nPop C w : ℝ≥0∞) ^ K := by
  intro C hC η pos
  obtain ⟨a,w₀,make⟩ := improved ready C hC η pos
  refine ⟨2*a,max 1 w₀,?_⟩
  intro w hw
  obtain ⟨p,A,card,good⟩ := make w (by omega)
  refine ⟨p,A,card.trans (envelope P (by omega)),?_⟩
  intro k adm lab counts
  obtain ⟨timely,bound⟩ := good k adm lab counts
  constructor
  · apply le_trans _ timely; apply measure_mono
    rintro ω miss ⟨t,le,ok,safe⟩; exact miss ⟨t,le.trans (by gcongr; omega),ok,safe⟩
  intro x path; apply (bound x path).trans
  have size : 1 ≤ P.nPop C w := by unfold PProgram.nPop; exact Nat.succ_le_of_lt (by positivity)
  exact pow_le_pow_right₀ (by exact_mod_cast size) (by omega)

end PopRAM.Coding

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
namespace PopRAM.Coding
variable {P : PProgram}

theorem stable (ready : Built P) (reserve : Reserve P) :
    ∀ C : ℕ, 2 ≤ C → ∀ η : ℝ, 0 < η → ∃ K w₀ : ℕ, ∀ w ≥ w₀,
      ∃ Sim : SimProtocol (P.TR w) (P.TP w),
        Fintype.card Sim.Q ≤ K * P.rho' w * w ^ 2 * P.S w ∧
        ∀ k ∈ P.adm w, ∀ lab : Fin (P.nPop C w) → Option (Fin (P.TR w)), HasCounts lab k →
          sched (P.nPop C w)
              {ω | hit Sim.δ (Sim.init lab) (Sim.Correct (P.out w k)) ω = ⊤} = 0 ∧
          ∫⁻ ω, (hit Sim.δ (Sim.init lab) (Sim.Correct (P.out w k)) ω : ℝ≥0∞)
              ∂(sched (P.nPop C w)) ≤ ((K * P.nPop C w * w ^ 2 * P.S w : ℕ) : ℝ≥0∞) ∧
          sched (P.nPop C w)
              {ω | ((K * P.nPop C w * w ^ 2 * P.S w : ℕ) : ℕ∞) <
                hit Sim.δ (Sim.init lab) (Sim.Correct (P.out w k)) ω}
            ≤ whpBound (P.nPop C w) η := by
  intro C hC η pos
  obtain ⟨a,w₀,make⟩ := ready C hC (η+(11:ℕ)) (by positivity)
  obtain ⟨b,w₁,slow⟩ := reserve C hC
  let K := 2*a+b
  refine ⟨K,max 1 (max w₀ w₁),?_⟩
  intro w hw
  obtain ⟨z⟩ := make w (by omega)
  obtain ⟨p,card,cert⟩ := slow w (by omega)
  let S := (z.book.reset p).sim
  refine ⟨S,?_,?_⟩
  · have positive : 0 < P.S w := by have := P.tram_pos w; unfold PProgram.S; omega
    change Fintype.card (z.book.protocol.Q ⊕ p.Q) ≤ _
    rw [Fintype.card_sum]
    apply (Nat.add_le_add (z.states.trans (envelope P (by omega))) (card.trans (Nat.le_mul_of_pos_right _ positive))).trans
    unfold K; exact le_of_eq (by ring)
  intro k adm lab counts
  obtain ⟨ok⟩ := z.works k adm lab counts
  obtain ⟨sure,bound,late⟩ := ok.backup p _ (cert k adm lab counts)
  have hn := ok.large
  refine ⟨sure,Backup.finish S.δ (S.init lab) (S.Correct (P.out w k)) (by omega) η pos 11 _
    (z.bound.trans (by unfold K; gcongr; omega)) late ?_⟩
  intro x path
  apply (bound x path).trans; exact_mod_cast slack hn

end PopRAM.Coding

set_option autoImplicit false
namespace PopRAM.Release

/-- Reactions use only the public round number. A packet arriving at r
carries all data needed to validate departure from r-1, not a second address. -/
structure Engine (Q C : Type) where
  pair : ℕ → Q → Q → Q × Q
  take : ℕ → C → Q → Option Q
  due : Node Q → ℕ
  later : ∀ x, x.epoch < due x
  sleeps : ∀ x k, x.epoch < k → k < due x → ∀ c, take k c x.body = some x.body
  last : ℕ
  wakes : ∀ x, x.epoch < last → due x ≤ last
  still : ∀ x y, pair last x y = (x,y)

namespace Engine
variable {Q C : Type} (e : Engine Q C) {n : ℕ}

def script : Script Q C := ⟨fun r _ => e.pair r,fun r _ c => e.take (r+1) c⟩

def visit (x : Node Q) (k : ℕ) (c : C) : Option (Node Q) :=
  if k < e.due x then some x else if k = e.due x then (e.take k c x.body).map (Node.mk k) else none

theorem visits {x y : Node Q} {k : ℕ} {c : C} (ok : e.visit x k c = some y) :
    y = x ∨ (y.epoch = k ∧ k = e.due x ∧ e.take k c x.body = some y.body) := by
  unfold visit at ok; split at ok
  · exact .inl (Option.some.inj ok).symm
  split at ok
  · rename_i eq; obtain ⟨a,h,rfl⟩ := Option.map_eq_some_iff.mp ok; exact .inr ⟨rfl,eq,h⟩
  contradiction

theorem finish {x y : Node Q} {c : C} (old : x.epoch < e.last) (ok : e.visit x e.last c = some y) :
    y.epoch = e.last := by
  have le := e.wakes x old
  simp only [visit,not_lt.mpr le,if_false] at ok
  split at ok
  · obtain ⟨a,h,rfl⟩ := Option.map_eq_some_iff.mp ok; rfl
  contradiction

theorem deliver {u z : Fin n → Node Q} {w : ℕ → C} (path : e.script.Trace w u z) (i : Fin n)
    {y : Node Q} {k : ℕ} (ok : e.visit (z i) k (w k) = some y) :
    e.script.Trace w u (Function.update z i y) := by
  rcases e.visits ok with rfl|⟨r,h,valid⟩
  · simpa using path
  have lt := e.later (z i)
  have mid := Script.skip path i (r := k-1) (by omega) (by
    intro j lo hi; exact e.sleeps (z i) (j+1) (by omega) (by omega) _)
  have eq : k-1+1 = k := by omega
  have endp := Script.arrive mid i y.body (by
    simp only [Function.update_self,script,eq]; exact valid)
  have mark : Node.mk k y.body = y := by rw [←r]
  simpa only [Function.update_self,eq,Function.update_idem,mark] using endp

end Engine
end PopRAM.Release

set_option autoImplicit false
namespace PopRAM.Release

/-- The local interface to a timed implementation. Only forwarding sites
need to remember which command they received. -/
structure Wire (F Q C : Type) extends Engine Q C where
  node : F → Node Q
  source : F → Bool
  packet : F → Option C
  initial : C
  make : F → C
  send : F → ℕ → C → Option F
  listen : ∀ x r c y, send x r c = some y → toEngine.visit (node x) r c = some (node y)
  news : ∀ x r c y, send x r c = some y → packet y = none ∨
    (node y = node x ∧ packet y = packet x) ∨ ((node y).epoch = r ∧ packet y = some c)

namespace Wire
variable {F Q C : Type} (d : Wire F Q C) {n : ℕ}

abbrev atSite (z : Fin n → F) := d.node ∘ z

def Shows (w : ℕ → C) (x : F) := d.packet x = none ∨ d.packet x = some (w (d.node x).epoch)

structure Record (a : Fin n) (u : Fin n → Q) (w : ℕ → C) (z : Fin n → F) : Prop where
  head : w 0 = d.initial
  top : ∀ i, (d.node (z i)).epoch ≤ (d.node (z a)).epoch
  cap : (d.node (z a)).epoch ≤ d.last
  tags : ∀ i, d.Shows w (z i)
  path : d.toEngine.script.Trace w (Script.frozen 0 u) (d.atSite z)

variable {d} {a : Fin n} {u : Fin n → Q} {w : ℕ → C} {z : Fin n → F}

theorem beginAt (d : Wire F Q C) (a : Fin n) (u : Fin n → Q) (z : Fin n → F)
    (start : ∀ i, d.node (z i) = ⟨0,u i⟩) (tag : ∀ i, d.packet (z i) = none ∨ d.packet (z i) = some d.initial) :
    d.Record a u (fun _ => d.initial) z := by
  refine ⟨rfl,by intro i; rw [start,start],by rw [start]; exact Nat.zero_le _,tag,?_⟩
  rw [show d.atSite z = Script.frozen 0 u from funext start]

theorem Record.conclude (h : d.Record a u w z) (done : ∀ i, (d.node (z i)).epoch = d.last) :
    d.toEngine.script.Replay w 0 d.last u (fun i => (d.node (z i)).body) := by
  apply Script.replay _ (by rw [zero_add]; exact d.still)
  have eq : Script.frozen (0+d.last) (fun i => (d.node (z i)).body) = d.atSite z := by
    funext i; simp only [Script.frozen,zero_add,←done i]; rfl
  rw [eq]; exact h.path

theorem Record.packetAt (h : d.Record a u w z) {j : Fin n} {c} (sent : d.packet (z j) = some c) :
    w (d.node (z j)).epoch = c := by
  rcases h.tags j with k|k
  · rw [sent] at k; contradiction
  exact Option.some.inj (k.symm.trans sent)

end Wire
end PopRAM.Release

set_option autoImplicit false
namespace PopRAM.Release.Wire
variable {F Q C : Type} {d : Wire F Q C} {n : ℕ} {a i j : Fin n}
    {u : Fin n → Q} {w : ℕ → C} {z : Fin n → F} {x y : F} {c : C}

theorem shown {r : ℕ} (h : d.Shows w x) (send : d.send x r (w r) = some y) : d.Shows w y := by
  rcases d.news _ _ _ _ send with no|⟨eq,same⟩|⟨eq,tag⟩
  · exact .inl no
  · unfold Shows; rw [same,eq]; exact h
  exact .inr (by rw [eq,tag])

theorem mapSet (d : Wire F Q C) (z : Fin n → F) (i) (x) :
    d.atSite (Function.update z i x) = Function.update (d.atSite z) i (d.node x) := by
  funext j; by_cases eq : j = i <;> simp [atSite,eq]

theorem Record.receive (h : d.Record a u w z) (other : i ≠ a)
    (packet : d.packet (z j) = some c) (sent : d.send (z i) (d.node (z j)).epoch c = some x) :
    d.Record a u w (Function.update z i x) := by
  rw [←h.packetAt packet] at sent
  have ok := d.listen _ _ _ _ sent
  refine ⟨h.head,?_,by rw [Function.update_of_ne other.symm]; exact h.cap,?_,?_⟩
  · intro b; rw [Function.update_of_ne other.symm]
    by_cases eq : b = i
    · subst b; rw [Function.update_self]
      rcases d.toEngine.visits ok with e|⟨e,_⟩
      · rw [e]; exact h.top _
      rw [e]; exact h.top _
    rw [Function.update_of_ne eq]; exact h.top _
  · intro b; by_cases eq : b = i
    · subst b; rw [Function.update_self]; exact shown (h.tags _) sent
    rw [Function.update_of_ne eq]; exact h.tags _
  rw [mapSet]; exact d.toEngine.deliver h.path i ok

theorem Record.publish (h : d.Record a u w z) (room : (d.node (z a)).epoch < d.last)
    (sent : d.send (z a) ((d.node (z a)).epoch+1) c = some x)
    (advanced : (d.node x).epoch = (d.node (z a)).epoch+1) :
    d.Record a u (Function.update w ((d.node (z a)).epoch+1) c) (Function.update z a x) := by
  let r := (d.node (z a)).epoch
  let v := Function.update w (r+1) c
  have same (t) (ht : t ≤ r) : w t = v t := (Function.update_of_ne (by omega : t ≠ r+1) _ _).symm
  have tags (b) : d.Shows v (z b) := by unfold Shows; rw [←same _ (h.top b)]; exact h.tags b
  have next : d.send (z a) (r+1) (v (r+1)) = some x := by unfold v; rw [Function.update_self]; exact sent
  refine ⟨(same _ (Nat.zero_le _)).symm.trans h.head,?_,?_,?_,?_⟩
  · intro b; rw [Function.update_self,advanced]; by_cases eq : b = a
    · subst b; rw [Function.update_self,advanced]
    rw [Function.update_of_ne eq]; exact Nat.le_succ_of_le (h.top b)
  · rw [Function.update_self,advanced]; exact room
  · intro b; by_cases eq : b = a
    · subst b; rw [Function.update_self]; exact shown (tags _) next
    rw [Function.update_of_ne eq]; exact tags _
  rw [mapSet]; exact d.toEngine.deliver (Script.extend h.path h.top same) a (d.listen _ _ _ _ next)

end PopRAM.Release.Wire

set_option autoImplicit false
namespace PopRAM.Release.Wire
variable {F Q C : Type} {d : Wire F Q C} {n : ℕ} {a : Fin n}
    {u : Fin n → Q} {w : ℕ → C} {z z' : Fin n → F}

def Quiet (d : Wire F Q C) (x y : F) := d.node y = d.node x ∧ d.packet y = d.packet x

theorem Record.quiet (h : d.Record a u w z) (same : ∀ i, d.Quiet (z i) (z' i)) : d.Record a u w z' := by
  have e (i) := (same i).1
  refine ⟨h.head,by intro i; rw [e,e]; exact h.top i,by rw [e]; exact h.cap,?_,?_⟩
  · intro i; unfold Shows; rw [e,(same i).2]; exact h.tags _
  rw [show d.atSite z' = d.atSite z from funext e]; exact h.path

theorem Record.meet (h : d.Record a u w z) (p : Pair n) {r : ℕ}
    (l : (d.node (z p.1.1)).epoch = r) (q : (d.node (z p.1.2)).epoch = r)
    (left : d.node (z' p.1.1) = ⟨r,(d.pair r (d.node (z p.1.1)).body (d.node (z p.1.2)).body).1⟩)
    (right : d.node (z' p.1.2) = ⟨r,(d.pair r (d.node (z p.1.1)).body (d.node (z p.1.2)).body).2⟩)
    (rest : ∀ i, i ≠ p.1.1 → i ≠ p.1.2 → d.node (z' i) = d.node (z i))
    (same : ∀ i, d.packet (z' i) = d.packet (z i)) : d.Record a u w z' := by
  have eq (i) : (d.node (z' i)).epoch = (d.node (z i)).epoch := by
    by_cases e : i = p.1.1
    · subst i; rw [left,l]
    by_cases f : i = p.1.2
    · subst i; rw [right,q]
    rw [rest i e f]
  refine ⟨h.head,by intro i; rw [eq,eq]; exact h.top i,by rw [eq]; exact h.cap,?_,?_⟩
  · intro i; unfold Shows; rw [eq,same]; exact h.tags _
  let b := (d.node (z p.1.1)).body; let c := (d.node (z p.1.2)).body
  have e : d.atSite z' = Script.paint (d.atSite z) p r (d.pair r b c) := by
    funext i; unfold Script.paint; split_ifs with x y
    · subst i; exact left
    · subst i; exact right
    exact rest i x y
  rw [e]; apply Relation.ReflTransGen.tail h.path
  exact Script.Act.react _ p r b c (by unfold b; rw [←l]; rfl) (by unfold c; rw [←q]; rfl)

/-- Do not need to remember a log at runtime, only exhibit a possible one. -/
def Honest (d : Wire F Q C) (a : Fin n) (u : Fin n → Q) (z : Fin n → F) := ∃ w, d.Record a u w z

theorem Honest.result (h : d.Honest a u z) (done : ∀ i, (d.node (z i)).epoch = d.last) :
    ∃ w, w 0 = d.initial ∧ d.toEngine.script.Replay w 0 d.last u (fun i => (d.node (z i)).body) := by
  obtain ⟨w,rec⟩ := h; exact ⟨w,rec.head,rec.conclude done⟩

end PopRAM.Release.Wire

set_option autoImplicit false
namespace PopRAM.Release.Wire
variable {F Q C : Type} (d : Wire F Q C) {n : ℕ}

/-- The three operations available to an ordered pair. A send to the first
endpoint is allowed too: a sleeping cell must be able to pull on contact. -/
inductive Change : F → F → F → F → Prop where
  | quiet {x y b c} (l : d.Quiet x b) (r : d.Quiet y c) : Change x y b c
  | publish {x y b c} (lead : d.source x = true) (room : (d.node x).epoch < d.last)
      (save : d.send x ((d.node x).epoch+1) (d.make x) = some b)
      (advance : (d.node b).epoch = (d.node x).epoch+1) (other : d.Quiet y c) : Change x y b c
  | push {x y b c t} (free : d.source y = false) (sent : d.packet x = some t)
      (save : d.send y (d.node x).epoch t = some c) (other : d.Quiet x b) : Change x y b c
  | pull {x y b c t} (free : d.source x = false) (sent : d.packet y = some t)
      (save : d.send x (d.node y).epoch t = some b) (other : d.Quiet y c) : Change x y b c
  | meet {x y b c r} (l : (d.node x).epoch = r) (q : (d.node y).epoch = r)
      (first : d.node b = ⟨r,(d.pair r (d.node x).body (d.node y).body).1⟩)
      (second : d.node c = ⟨r,(d.pair r (d.node x).body (d.node y).body).2⟩)
      (keep : d.packet b = d.packet x ∧ d.packet c = d.packet y) : Change x y b c

variable {d} {a : Fin n} {u : Fin n → Q} {w : ℕ → C} {z : Fin n → F}

def replace (z : Fin n → F) (p : Pair n) (x y : F) := Function.update (Function.update z p.1.1 x) p.1.2 y

theorem left (z : Fin n → F) (p : Pair n) (x y : F) : replace z p x y p.1.1 = x := by
  simp [replace,p.property]

theorem right (z : Fin n → F) (p : Pair n) (x y : F) : replace z p x y p.1.2 = y := by simp [replace]

theorem restore (z : Fin n → F) (p : Pair n) (x y : F) (i) (l : i ≠ p.1.1) (r : i ≠ p.1.2) :
    replace z p x y i = z i := by simp [replace,l,r]

theorem leftQuiet {x y} (p : Pair n) (q : d.Quiet (z p.1.1) x) (i) :
    d.Quiet (Function.update z p.1.2 y i) (replace z p x y i) := by
  by_cases l : i = p.1.1
  · subst i; rw [left,Function.update_of_ne p.property]; exact q
  simp [replace,Function.update_apply,l,Quiet]

theorem rightQuiet {x y} (p : Pair n) (q : d.Quiet (z p.1.2) y) (i) :
    d.Quiet (Function.update z p.1.1 x i) (replace z p x y i) := by
  by_cases r : i = p.1.2
  · subst i; rw [right,Function.update_of_ne p.property.symm]; exact q
  simp [replace,r,Quiet]

end PopRAM.Release.Wire

set_option autoImplicit false
namespace PopRAM.Release.Wire
variable {F Q C : Type} {d : Wire F Q C} {n : ℕ} {a : Fin n} {u : Fin n → Q} {z : Fin n → F}

theorem Honest.moved (h : d.Honest a u z) (one : ∀ i, d.source (z i) = true ↔ i = a)
    (p : Pair n) {x y : F} (e : d.Change (z p.1.1) (z p.1.2) x y) : d.Honest a u (replace z p x y) := by
  obtain ⟨w,r⟩ := h
  cases e with
  | quiet l q =>
    refine ⟨w,r.quiet ?_⟩; intro i
    by_cases a : i = p.1.1
    · subst i; rw [left]; exact l
    by_cases b : i = p.1.2
    · subst i; rw [right]; exact q
    rw [restore _ _ _ _ _ a b]; exact ⟨rfl,rfl⟩
  | publish lead room save advance other =>
    have eq := (one _).mp lead; subst a
    exact ⟨_,(r.publish room save advance).quiet (rightQuiet p other)⟩
  | push free sent save other =>
    have ne : p.1.2 ≠ a := by intro eq; rw [(one _).mpr eq] at free; contradiction
    exact ⟨_,(r.receive ne sent save).quiet (leftQuiet p other)⟩
  | pull free sent save other =>
    have ne : p.1.1 ≠ a := by intro eq; rw [(one _).mpr eq] at free; contradiction
    exact ⟨_,(r.receive ne sent save).quiet (rightQuiet p other)⟩
  | meet l q first second keep =>
    refine ⟨w,r.meet p l q (by rw [left]; exact first) (by rw [right]; exact second) ?_ ?_⟩
    · intro i a b; rw [restore _ _ _ _ _ a b]
    intro i; by_cases a : i = p.1.1
    · subst i; rw [left]; exact keep.1
    by_cases b : i = p.1.2
    · subst i; rw [right]; exact keep.2
    rw [restore _ _ _ _ _ a b]

theorem changeStep (δ : F → F → F × F) (z : Fin n → F) (p : Pair n) :
    step δ z p = replace z p (δ (z p.1.1) (z p.1.2)).1 (δ (z p.1.1) (z p.1.2)).2 := by
  funext i; by_cases l : i = p.1.1
  · subst i; rw [left]; simp [step]
  by_cases r : i = p.1.2
  · subst i; rw [right]; simp [step,l]
  rw [restore _ _ _ _ _ l r]; simp [step,l,r]

theorem Honest.run (h : d.Honest a u z) {δ : F → F → F × F} {z' : Fin n → F} (path : Reachable δ z z')
    (kept : ∀ x, Reachable δ z x → ∀ i, d.source (x i) = true ↔ i = a)
    (move : ∀ x y, d.Change x y (δ x y).1 (δ x y).2) : d.Honest a u z' := by
  induction path with
  | refl => exact h
  | tail prev e ih =>
    obtain ⟨p,rfl⟩ := e; rw [changeStep]; exact ih.moved (kept _ prev) p (move _ _)

end PopRAM.Release.Wire

set_option autoImplicit false
namespace PopRAM.Release

/-- Physical state once the permanent controller has allocated memory. The
finite alphabet will be a subset, not this record's unrestricted product. -/
structure Frame (Q C R : Type) where
  leader : Bool
  relay : Bool
  fine : ℕ
  cell : Node Q
  tag : Option C
  answer : Option R

structure Bus (Q C R : Type) extends Engine Q C where
  first : C
  propose : ℕ → Q → Option R → C
  query : ℕ → C → Node Q → Option R
  stride : ℕ
  pos : 0 < stride

namespace Bus
variable {Q C R : Type} (b : Bus Q C R)

def hear (x : Frame Q C R) (k : ℕ) (c : C) : Option (Frame Q C R) := do
  let y ← b.toEngine.visit x.cell k c
  if y.epoch = k then
    return {x with cell := y,tag := if x.relay then some c else none,answer := none}
  return x

def wire : Wire (Frame Q C R) Q C where
  toEngine := b.toEngine
  node := Frame.cell
  source := Frame.leader
  packet := Frame.tag
  initial := b.first
  make x := b.propose x.cell.epoch x.cell.body x.answer
  send := b.hear
  listen := by
    intro x r c y h
    cases v : b.toEngine.visit x.cell r c with
    | none => simp [hear,v] at h
    | some z =>
      by_cases eq : z.epoch = r
      · simp [hear,v,eq] at h; subst y; rfl
      simp [hear,v,eq] at h; subst y
      rcases b.toEngine.visits v with same|⟨er,_⟩
      · rw [same]
      contradiction
  news := by
    intro x r c y h
    cases v : b.toEngine.visit x.cell r c with
    | none => simp [hear,v] at h
    | some z =>
      by_cases eq : z.epoch = r
      · simp [hear,v,eq] at h; subst y; cases e : x.relay <;> simp [eq,e]
      simp [hear,v,eq] at h; subst y; exact .inr (.inl ⟨rfl,rfl⟩)

/-- Initiators only can raise the leader clock. A responder can copy from
an initiating relay; a nonrelay always stays at fine clock zero. -/
def clocks (x y : Frame Q C R) : ℕ × ℕ :=
  if x.relay && y.relay then
    (if x.leader then max x.fine (min (b.last*b.stride) (y.fine+1)) else x.fine,max x.fine y.fine)
  else (x.fine,y.fine)

def listenTo (x y : Frame Q C R) : Option R := do
  let c ← x.tag
  x.answer <|> (if x.cell.epoch = y.cell.epoch then y.answer else none) <|> b.query x.cell.epoch c y.cell

def change (x : Frame Q C R) (s : ℕ) (a : Option R) : Frame Q C R := { x with fine := s, answer := a }

theorem quiet (x : Frame Q C R) (s : ℕ) (a : Option R) : b.wire.Quiet x (change x s a) := ⟨rfl,rfl⟩

end Bus
end PopRAM.Release

set_option autoImplicit false
namespace PopRAM.Release.Bus
variable {Q C R : Type} (b : Bus Q C R)

/-- One validation or one reaction. Timing is added afterwards and never
participates in the validation of a command by a remote site. -/
def route (x y : Frame Q C R) : Option (Frame Q C R × Frame Q C R) :=
  if x.leader && y.leader then none
  else if x.cell.epoch = b.last ∧ y.cell.epoch = b.last then some (x,y)
  else if x.leader ∧ x.cell.epoch < b.last ∧ (x.cell.epoch+1)*b.stride ≤ (b.clocks x y).1 then
    (b.hear x (x.cell.epoch+1) (b.wire.make x)).bind fun z =>
      if z.cell.epoch = x.cell.epoch+1 then some (z,y) else none
  else if x.relay ∧ y.relay ∧ (!y.leader) ∧ y.cell.epoch < x.cell.epoch then
    x.tag.bind fun c => (b.hear y x.cell.epoch c).map (fun z => (x,z))
  else if (!x.relay) ∧ y.relay ∧ (!x.leader) ∧ x.cell.epoch < y.cell.epoch then
    y.tag.bind fun c => (b.hear x y.cell.epoch c).map (fun z => (z,y))
  else if x.cell.epoch = y.cell.epoch then
    let pair := b.pair x.cell.epoch x.cell.body y.cell.body
    some ({x with cell := ⟨x.cell.epoch,pair.1⟩}, {y with cell := ⟨x.cell.epoch,pair.2⟩})
  else some (x,y)

def revise (x y z : Frame Q C R) (f : ℕ) : Frame Q C R :=
  change z f (if z.cell.epoch = x.cell.epoch ∧ x.cell.epoch < b.last then b.listenTo x y else z.answer)

def act (x y : Frame Q C R) : Option (Frame Q C R × Frame Q C R) :=
  (b.route x y).map fun z => (b.revise x y z.1 (b.clocks x y).1,b.revise y x z.2 (b.clocks x y).2)

theorem lawful {x y u v : Frame Q C R} (ok : b.route x y = some (u,v)) : b.wire.Change x y u v := by
  unfold route at ok
  split at ok
  · contradiction
  split at ok
  · cases ok; exact .quiet ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
  split at ok
  · rename_i yes
    cases a : b.hear x (x.cell.epoch+1) (b.wire.make x) with
    | none => simp [a] at ok
    | some z =>
      by_cases good : z.cell.epoch = x.cell.epoch+1
      · simp [a,good] at ok; obtain ⟨rfl,rfl⟩ := ok
        exact .publish yes.1 yes.2.1 a good ⟨rfl,rfl⟩
      simp [a,good] at ok
  split at ok
  · rename_i yes
    cases tag : x.tag with
    | none => simp [tag] at ok
    | some c =>
      cases a : b.hear y x.cell.epoch c <;> simp [tag,a] at ok
      obtain ⟨rfl,rfl⟩ := ok
      exact .push (by simpa [wire] using yes.2.2.1) tag a ⟨rfl,rfl⟩
  split at ok
  · rename_i yes
    cases tag : y.tag with
    | none => simp [tag] at ok
    | some c =>
      cases a : b.hear x y.cell.epoch c <;> simp [tag,a] at ok
      obtain ⟨rfl,rfl⟩ := ok
      exact .pull (by simpa [wire] using yes.2.2.1) tag a ⟨rfl,rfl⟩
  split at ok
  · rename_i eq; cases ok; exact .meet rfl eq.symm rfl rfl ⟨rfl,rfl⟩
  cases ok; exact .quiet ⟨rfl,rfl⟩ ⟨rfl,rfl⟩

end PopRAM.Release.Bus

set_option autoImplicit false
namespace PopRAM.Release.Bus
open Wire
variable {Q C R : Type} {b : Bus Q C R} {x y u v : Frame Q C R}

theorem heard {r : ℕ} {c : C} (h : b.hear x r c = some u) :
    u.leader = x.leader ∧ u.relay = x.relay ∧ x.cell.epoch ≤ u.cell.epoch ∧
      (u.cell = x.cell ∨ u.cell.epoch = r) := by
  obtain ⟨z,vz,out⟩ : ∃ z, b.toEngine.visit x.cell r c = some z ∧
      (if z.epoch = r then some {x with cell := z,tag := if x.relay then some c else none,answer := none} else some x) = some u := by
    cases e : b.toEngine.visit x.cell r c with
    | none => simp [hear,e] at h
    | some z => exact ⟨z,rfl,by simpa [hear,e] using h⟩
  split at out
  · rename_i eq; cases out
    refine ⟨rfl,rfl,?_,.inr eq⟩
    rcases b.toEngine.visits vz with e|⟨e,g,_⟩
    · rw [e]
    rw [e,g]; exact (b.later x.cell).le
  cases out; exact ⟨rfl,rfl,le_rfl,.inl rfl⟩

def Follows (x u : Frame Q C R) := u.leader = x.leader ∧ u.relay = x.relay ∧ x.cell.epoch ≤ u.cell.epoch

theorem follows {r : ℕ} {c : C} (h : b.hear x r c = some u) : Follows x u :=
  ⟨(heard h).1,(heard h).2.1,(heard h).2.2.1⟩

theorem routed (h : b.route x y = some (u,v)) : Follows x u ∧ Follows y v := by
  unfold route at h; split at h
  · contradiction
  split at h
  · cases h; simp [Follows]
  split at h
  · cases a : b.hear x (x.cell.epoch+1) (b.wire.make x) with
    | none => simp [a] at h
    | some z =>
      simp only [a,Option.bind_some] at h; split at h
      · cases h; exact ⟨follows a,by simp [Follows]⟩
      contradiction
  split at h
  · obtain ⟨c,_,t⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z,e,eq⟩ := Option.map_eq_some_iff.mp t; cases eq; exact ⟨by simp [Follows],follows e⟩
  split at h
  · obtain ⟨c,_,t⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z,e,eq⟩ := Option.map_eq_some_iff.mp t; cases eq; exact ⟨follows e,by simp [Follows]⟩
  split at h
  · rename_i eq; cases h; simp [Follows,eq]
  cases h; simp [Follows]

theorem stepFacts (h : b.act x y = some (u,v)) : Follows x u ∧ Follows y v ∧
    u.fine = (b.clocks x y).1 ∧ v.fine = (b.clocks x y).2 := by
  obtain ⟨⟨s,t⟩,e,eq⟩ := Option.map_eq_some_iff.mp h; cases eq
  exact ⟨(routed e).1,(routed e).2,rfl,rfl⟩

theorem honest {n : ℕ} {z : Fin n → Frame Q C R} {a : Fin n} {init : Fin n → Q}
    (old : b.wire.Honest a init z) (one : ∀ i, (z i).leader = true ↔ i = a) (p : Pair n)
    (ok : b.act (z p.1.1) (z p.1.2) = some (u,v)) : b.wire.Honest a init (replace z p u v) := by
  obtain ⟨⟨s,t⟩,e,eq⟩ := Option.map_eq_some_iff.mp ok; cases eq
  obtain ⟨w,r⟩ := old.moved one p (b.lawful e)
  refine ⟨w,r.quiet ?_⟩; intro i
  by_cases l : i = p.1.1
  · subst i; rw [Wire.left,Wire.left]; exact ⟨rfl,rfl⟩
  by_cases q : i = p.1.2
  · subst i; rw [Wire.right,Wire.right]; exact ⟨rfl,rfl⟩
  rw [restore _ _ _ _ _ l q,restore _ _ _ _ _ l q]; exact ⟨rfl,rfl⟩

end PopRAM.Release.Bus

set_option autoImplicit false
namespace PopRAM.Release.Bus
variable {Q C R : Type} (b : Bus Q C R) {x y u v : Frame Q C R}

def limit := b.last*b.stride

def debt (x : Frame Q C R) := (b.limit-x.fine)+(b.last-x.cell.epoch)

def paid (x : Frame Q C R) := x.cell.epoch = b.last ∧ (x.relay = true → x.fine = b.limit)

variable {b}

theorem clocks_mono (ok : b.act x y = some (u,v)) : x.fine ≤ u.fine ∧ y.fine ≤ v.fine := by
  have fact := stepFacts ok; rw [fact.2.2.1,fact.2.2.2]
  unfold clocks; split_ifs <;> simp

theorem less (ok : b.act x y = some (u,v)) : b.debt u ≤ b.debt x ∧ b.debt v ≤ b.debt y := by
  have a := (stepFacts ok).1.2.2; have c := (stepFacts ok).2.1.2.2
  have s := clocks_mono ok; unfold debt; omega

theorem strict (ok : b.act x y = some (u,v)) (lead : x.leader = true) (p : x.relay = true) (q : y.relay = true)
    (room : x.fine < b.limit ∨ y.fine < b.limit) : b.debt u + b.debt v < b.debt x + b.debt y := by
  obtain ⟨a,c,l,r⟩ := stepFacts ok
  have e := a.2.2; have f := c.2.2
  simp only [clocks,p,q,lead,Bool.and_self,if_true] at l r
  unfold debt; unfold limit at *; omega

theorem lastPush (ok : b.act x y = some (u,v)) (p : x.relay = true)
    (free : y.leader = false) (q : y.relay = true) (endp : x.cell.epoch = b.last) (late : y.cell.epoch < b.last) :
    v.cell.epoch = b.last := by
  obtain ⟨⟨s,t⟩,e,eq⟩ := Option.map_eq_some_iff.mp ok; cases eq
  simp only [route,free,p,q,endp,late,late.ne,Bool.not_false,Bool.and_false,Bool.and_self,
    Bool.false_eq_true,lt_self_iff_false,true_and,false_and,and_false,if_false,if_true] at e
  obtain ⟨c,_,h⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨z,a,g⟩ := Option.map_eq_some_iff.mp h; cases g
  exact b.toEngine.finish late (b.wire.listen _ _ _ _ a)

theorem lastPull (ok : b.act x y = some (u,v)) (free : x.leader = false) (p : x.relay = false)
    (q : y.relay = true) (endp : y.cell.epoch = b.last) (late : x.cell.epoch < b.last) : u.cell.epoch = b.last := by
  obtain ⟨⟨s,t⟩,e,eq⟩ := Option.map_eq_some_iff.mp ok; cases eq
  simp only [route,free,p,q,endp,late,late.ne,Bool.not_false,Bool.false_and,Bool.false_eq_true,
    true_and,false_and,if_false,if_true] at e
  obtain ⟨c,_,h⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨z,a,g⟩ := Option.map_eq_some_iff.mp h; cases g
  exact b.toEngine.finish late (b.wire.listen _ _ _ _ a)

theorem silent (a : b.paid x) (c : b.paid y) (safe : ¬(x.leader = true ∧ y.leader = true)) :
    b.act x y = some (x,y) := by
  have route : b.route x y = some (x,y) := by simp [Bus.route,Bool.and_eq_true,safe,a.1,c.1]
  have time : b.clocks x y = (x.fine,y.fine) := by
    by_cases e : x.relay = true ∧ y.relay = true
    · simp [clocks,e.1,e.2,a.2 e.1,c.2 e.2,limit]
    simp [clocks,Bool.and_eq_true,e]
  simp [act,route,time,revise,change,a.1,c.1]

end PopRAM.Release.Bus

set_option autoImplicit false
namespace PopRAM.Release.Bus
variable {Q C R : Type} (b : Bus Q C R) {n : ℕ}

def improves (x y : Frame Q C R) := ∀ u v, b.act x y = some (u,v) → b.debt u+b.debt v < b.debt x+b.debt y

structure Valid (z : Fin n → Frame Q C R) (a : Fin n) : Prop where
  leader : ∀ i, (z i).leader = true ↔ i = a
  hub : (z a).relay = true
  another : ∃ j, a ≠ j ∧ (z j).relay = true
  bounded : ∀ i, (z i).fine ≤ b.limit ∧ (z i).cell.epoch ≤ b.last
  complete : (z a).fine = b.limit → (z a).cell.epoch = b.last

variable {b} {a : Fin n} {z : Fin n → Frame Q C R}

theorem Valid.progress (h : b.Valid z a) (notYet : ¬∀ i, b.paid (z i)) :
    ∃ p : Pair n, b.improves (z p.1.1) (z p.1.2) := by
  have lead := (h.leader a).mpr rfl
  rcases (h.bounded a).1.eq_or_lt with endp|early
  · have last := h.complete endp
    obtain ⟨i,bad⟩ := not_forall.mp notYet
    have ne : i ≠ a := by rintro rfl; exact bad ⟨last,fun _ => endp⟩
    have free := Bool.eq_false_iff.mpr (mt (h.leader i).mp ne)
    rcases e : (z i).relay with _|_
    · have late : (z i).cell.epoch < b.last := lt_of_le_of_ne (h.bounded _).2 fun eq => bad ⟨eq,by simp [e]⟩
      refine ⟨⟨(i,a),ne⟩,?_⟩
      intro u v ok
      change b.act (z i) (z a) = some (u,v) at ok
      have got := lastPull ok free e h.hub last late
      have cmp := (less ok).2; have up := (clocks_mono ok).1
      apply Nat.add_lt_add_of_lt_of_le _ cmp; unfold debt; dsimp only; omega
    refine ⟨⟨(a,i),ne.symm⟩,?_⟩
    intro u v ok; change b.act (z a) (z i) = some (u,v) at ok
    rcases (h.bounded i).1.eq_or_lt with full|room
    · have late := lt_of_le_of_ne (h.bounded i).2 (fun eq => bad ⟨eq,fun _ => full⟩)
      have got := lastPush ok h.hub free e last late
      have up := (clocks_mono ok).2
      apply Nat.add_lt_add_of_le_of_lt (less ok).1; unfold debt; dsimp only; omega
    exact strict ok lead h.hub e (.inr room)
  obtain ⟨j,ne,q⟩ := h.another
  exact ⟨⟨(a,j),ne⟩,fun _ _ ok => strict ok lead h.hub q (.inl early)⟩

theorem Valid.rest (h : b.Valid z a) (done : ∀ i, b.paid (z i)) (p : Pair n) :
    b.act (z p.1.1) (z p.1.2) = some (z p.1.1,z p.1.2) := by
  apply silent (done _) (done _)
  rintro ⟨x,y⟩; exact p.property (((h.leader _).mp x).trans ((h.leader _).mp y).symm)

end PopRAM.Release.Bus

set_option autoImplicit false
namespace PopRAM.Release.Bus
variable {Q C R : Type} (b : Bus Q C R) {x y u v : Frame Q C R}

def Sync (x : Frame Q C R) := x.cell.epoch*b.stride ≤ x.fine ∧ x.fine < (x.cell.epoch+1)*b.stride

variable {b}

theorem Sync.complete (h : b.Sync x) (le : x.cell.epoch ≤ b.last) (eq : x.fine = b.limit) : x.cell.epoch = b.last := by
  by_contra ne
  have lt : x.cell.epoch+1 ≤ b.last := by omega
  have e := h.2.trans_le (Nat.mul_le_mul_right _ lt); exact (Nat.ne_of_lt e) eq

theorem noJump (ok : b.act x y = some (u,v)) (le : y.fine ≤ x.fine) : u.fine ≤ x.fine+1 := by
  rw [(stepFacts ok).2.2.1]; unfold clocks; split_ifs <;> dsimp <;> omega

theorem cap (ok : b.act x y = some (u,v)) (a : x.fine ≤ b.limit) (c : y.fine ≤ b.limit) :
    u.fine ≤ b.limit ∧ v.fine ≤ b.limit := by
  have e := stepFacts ok; rw [e.2.2.1,e.2.2.2]
  unfold clocks; split_ifs <;> dsimp <;> unfold limit at * <;> omega

theorem sourceClock (ok : b.act x y = some (u,v)) (lead : x.leader = true) (le : y.fine ≤ x.fine)
    (ax : x.fine ≤ b.limit) (bound : x.cell.epoch ≤ b.last) (sync : b.Sync x) : b.Sync u := by
  have inc := noJump ok le
  have mono := (clocks_mono ok).1
  have top := (cap ok ax (le.trans ax)).1
  have next : u.cell.epoch = if (x.cell.epoch+1)*b.stride ≤ u.fine then x.cell.epoch+1 else x.cell.epoch := by
    rw [(stepFacts ok).2.2.1]
    obtain ⟨⟨s,t⟩,e,eq⟩ := Option.map_eq_some_iff.mp ok; cases eq
    change s.cell.epoch = _
    have stay (atEnd : x.cell.epoch = b.last) : ¬ (x.cell.epoch+1)*b.stride ≤ (b.clocks x y).1 := by
      change (b.clocks x y).1 ≤ b.last*b.stride at top
      rw [atEnd,Nat.succ_mul]; have := b.pos; omega
    unfold route at e; split at e
    · contradiction
    split at e
    · rename_i done; cases e; rw [if_neg (stay done.1)]
    split at e
    · rename_i yes; rw [if_pos yes.2.2]
      obtain ⟨a,_,out⟩ := Option.bind_eq_some_iff.mp e
      split at out
      · rename_i same; cases out; exact same
      contradiction
    rename_i no
    have low : ¬ (x.cell.epoch+1)*b.stride ≤ (b.clocks x y).1 := by
      intro hi; apply no; exact ⟨lead,lt_of_le_of_ne bound (fun q => stay q hi),hi⟩
    rw [if_neg low]
    split at e
    · obtain ⟨c,_,tmp⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨a,_,eq⟩ := Option.map_eq_some_iff.mp tmp; cases eq; rfl
    split at e
    · rename_i pull; simp [lead] at pull
    split at e <;> cases e <;> rfl
  unfold Sync; rw [next]; obtain ⟨lo,hi⟩ := sync; have := b.pos
  split <;> simp only [Nat.succ_mul] at * <;> omega

end PopRAM.Release.Bus

set_option autoImplicit false
namespace PopRAM.Release.Bus
open Wire
variable {Q C R : Type} (b : Bus Q C R) {n : ℕ}

structure Secure (a : Fin n) (init : Fin n → Q) (z : Fin n → Frame Q C R) : Prop where
  history : b.wire.Honest a init z
  leader : ∀ i, (z i).leader = true ↔ i = a
  hub : (z a).relay = true
  another : ∃ i, a ≠ i ∧ (z i).relay = true
  top : ∀ i, (z i).fine ≤ (z a).fine
  cap : (z a).fine ≤ b.limit
  sync : b.Sync (z a)

variable {b} {z : Fin n → Frame Q C R} {a : Fin n} {init : Fin n → Q} {u v x y : Frame Q C R}

theorem Secure.valid (h : b.Secure a init z) : b.Valid z a := by
  obtain ⟨w,r⟩ := h.history
  exact ⟨h.leader,h.hub,h.another,fun i => ⟨(h.top i).trans h.cap,(r.top i).trans r.cap⟩,h.sync.complete r.cap⟩

theorem responder (ok : b.act x y = some (u,v)) (lead : y.leader = true) (le : x.fine ≤ y.fine) :
    v.fine = y.fine ∧ v.cell.epoch = y.cell.epoch := by
  refine ⟨by rw [(stepFacts ok).2.2.2]; unfold clocks; split_ifs <;> simp [max_eq_right le],?_⟩
  obtain ⟨⟨s,t⟩,h,e⟩ := Option.map_eq_some_iff.mp ok; cases e
  change t.cell.epoch = _
  unfold route at h; split at h
  · contradiction
  split at h
  · cases h; rfl
  split at h
  · obtain ⟨m,_,e⟩ := Option.bind_eq_some_iff.mp h; split at e <;> cases e; rfl
  split at h
  · rename_i bad; simp [lead] at bad
  split at h
  · obtain ⟨c,_,tmp⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p,_,e⟩ := Option.map_eq_some_iff.mp tmp; cases e; rfl
  split at h
  · rename_i eq; cases h; exact eq
  cases h; rfl

theorem onlyLeader (ok : b.act x y = some (u,v)) (off : x.leader = false) :
    u.fine = x.fine ∧ v.fine ≤ max x.fine y.fine := by
  have f := stepFacts ok; rw [f.2.2.1,f.2.2.2]; unfold clocks; split <;> simp [off]

theorem Secure.fields (h : b.Secure a init z) (p : Pair n) (ok : b.act (z p.1.1) (z p.1.2) = some (u,v)) (i) :
    (replace z p u v i).leader = (z i).leader ∧ (replace z p u v i).relay = (z i).relay := by
  obtain ⟨⟨l,r,_⟩,⟨l',r',_⟩,_⟩ := stepFacts ok
  by_cases x : i = p.1.1
  · subst i; rw [Wire.left]; exact ⟨l,r⟩
  by_cases y : i = p.1.2
  · subst i; rw [Wire.right]; exact ⟨l',r'⟩
  rw [restore _ _ _ _ _ x y]; exact ⟨rfl,rfl⟩

end PopRAM.Release.Bus

set_option autoImplicit false
namespace PopRAM.Release.Bus
open Wire
variable {Q C R : Type} {b : Bus Q C R} {n : ℕ} {z : Fin n → Frame Q C R} {a : Fin n}
    {init : Fin n → Q} {u v x y : Frame Q C R}

theorem Secure.tick (h : b.Secure a init z) (p : Pair n) (ok : b.act (z p.1.1) (z p.1.2) = some (u,v)) :
    b.Secure a init (replace z p u v) := by
  have old := h.valid
  have f := h.fields p ok
  have mono (i) : (z i).fine ≤ (replace z p u v i).fine := by
    by_cases l : i = p.1.1
    · subst i; rw [Wire.left]; exact (clocks_mono ok).1
    by_cases r : i = p.1.2
    · subst i; rw [Wire.right]; exact (clocks_mono ok).2
    rw [restore _ _ _ _ _ l r]
  have top : ∀ i, (replace z p u v i).fine ≤ (replace z p u v a).fine := by
    intro i
    by_cases l : i = p.1.1
    · subst i; by_cases hit : p.1.1 = a
      · rw [hit]
      rw [Wire.left,(onlyLeader ok (Bool.eq_false_iff.mpr (mt (h.leader _).mp hit))).1]
      exact (h.top _).trans (mono _)
    by_cases r : i = p.1.2
    · subst i; rw [Wire.right,(stepFacts ok).2.2.2]; apply le_trans _ (mono a)
      unfold clocks; split_ifs <;> first | exact max_le (h.top _) (h.top _) | exact h.top _
    rw [restore _ _ _ _ _ l r]; exact (h.top _).trans (mono _)
  obtain ⟨j,ne,relay⟩ := h.another
  refine ⟨honest h.history h.leader p ok,by intro i; rw [(f i).1,h.leader],(f a).2.trans h.hub,
    ⟨j,ne,(f j).2.trans relay⟩,top,?_,?_⟩
  · have bound := Bus.cap ok (old.bounded _).1 (old.bounded _).1
    by_cases l : a = p.1.1
    · rw [l,Wire.left]; exact bound.1
    by_cases r : a = p.1.2
    · rw [r,Wire.right]; exact bound.2
    rw [restore _ _ _ _ _ l r]; exact h.cap
  by_cases l : a = p.1.1
  · subst a; rw [Wire.left]
    exact sourceClock ok ((h.leader _).mpr rfl) (h.top _) h.cap (old.bounded _).2 h.sync
  by_cases r : a = p.1.2
  · subst a; rw [Wire.right]; have eq := responder ok ((h.leader _).mpr rfl) (h.top _)
    unfold Sync; rw [eq.1,eq.2]; exact h.sync
  rw [restore _ _ _ _ _ l r]; exact h.sync

end PopRAM.Release.Bus

set_option autoImplicit false
namespace PopRAM.Slow

/-- The helper vocabulary is a sum, so a bit never needs to carry an input label. -/
inductive Hand (I O K : Type) where
  | raw (i : Option I)
  | spare
  | output (j : O)
  | cell (i : K) (b : Bool)
  | reader (i : Option I)
  | printer (j : Option O)
  deriving DecidableEq, Fintype

namespace Hand
variable {I O K C : Type} [DecidableEq K]

def key : Hand I O K → Option K
  | .cell i _ => some i
  | _ => none

def bit (x : Hand I O K) : Bool := match x with | .cell _ b => b | _ => false

def label : Hand I O K → Option O
  | .output j => some j
  | _ => none

def bank [Fintype K] (f : K → Bool) : Multiset (Hand I O K) := Finset.univ.val.map (fun i => cell i (f i))

def Clean (s : Multiset (Hand I O K)) : Prop := ∀ x ∈ s, key x = none

def tap (i : K) (g : Bool → C × Bool) (x : Hand I O K) : Option (C × Hand I O K) :=
  if x.key = some i then some ((g x.bit).1,cell i (g x.bit).2) else none

variable [Fintype K] {go : Machine C (Hand I O K)} {target : C → Multiset (Hand I O K) → Prop}
    {s : Multiset (Hand I O K)} {k : ℕ} {c : C}

theorem access (clean : Clean s) (f : K → Bool) (i : K) (g : Bool → C × Bool) (act : go c = tap i g)
    (next : Wins go target k (g (f i)).1 (bank (Function.update f i (g (f i)).2) + s)) :
    Wins go target (k+1) c (bank f + s) := by
  let rest := (Finset.univ.erase i).val.map (fun j => (cell j (f j) : Hand I O K))
  have eq (v : K → Bool) (off : ∀ j, j ≠ i → v j = f j) :
      bank v + s = cell i (v i) ::ₘ (rest + s) := by
    have e := Finset.insert_erase (Finset.mem_univ i)
    unfold bank; rw [←e,Finset.insert_val_of_notMem (Finset.notMem_erase _ _),Multiset.map_cons,Multiset.cons_add]
    congr 2; apply Multiset.map_congr rfl; intro j hj; rw [off j (Finset.mem_erase.mp hj).1]
  rw [eq f (by simp)]
  rw [eq _ (by intro j ne; exact Function.update_of_ne ne _ _),Function.update_self] at next
  refine Wins.only ?_ ?_ next
  · simp [act,tap,key,bit]
  intro z hz active
  have e : z.key = some i := by by_contra e; simp [act,tap,e] at active
  rcases Multiset.mem_add.mp hz with h|h
  · obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp h
    exact ((Finset.mem_erase.mp hj).1 (Option.some.inj e)).elim
  · rw [clean _ h] at e; contradiction

theorem read (clean : Clean s) (f : K → Bool) (i : K) (g : Bool → C)
    (act : go c = tap i (fun b => (g b,b))) (next : Wins go target k (g (f i)) (bank f + s)) :
    Wins go target (k+1) c (bank f + s) := by
  apply access clean f i _ act; simpa using next

theorem put (clean : Clean s) (f : K → Bool) (i : K) (v : Bool) (d : C)
    (act : go c = tap i (fun _ => (d,v)))
    (next : Wins go target k d (bank (Function.update f i v) + s)) :
    Wins go target (k+1) c (bank f + s) := access clean f i _ act next

end Hand
end PopRAM.Slow

set_option autoImplicit false
namespace PopRAM.BitPass
variable {w : ℕ}
abbrev File (w : ℕ) := ℕ → BitVec w

def write (F : File w) (d i : ℕ) (b : Bool) := Function.update F d (setBit (F d) i b)

private theorem read (F : File w) (d i : ℕ) (b : Bool) (r j : ℕ) (lt : j < w) :
    (write F d i b r).getLsbD j = if r = d ∧ j = i then b else (F r).getLsbD j := by
  by_cases rd : r = d
  · subst r; by_cases eq : j = i
    · subst j; cases b <;> simp [write,setBit,lt]
    · cases b <;> simp [write,setBit,lt,eq]
  · simp [write,rd]

/-- At the start of iteration `i`, the low bits of `d` are already final.
All higher bits, including those at aliased source registers, are original. -/
def image (F : File w) (d : ℕ) (x : BitVec w) : ℕ → File w
  | 0 => F
  | i+1 => write (image F d x i) d i (x.getLsbD i)

private theorem bit (F : File w) (d : ℕ) (x : BitVec w) (i r j : ℕ) (lt : j < w) :
    (image F d x i r).getLsbD j = if r = d ∧ j < i then x.getLsbD j else (F r).getLsbD j := by
  induction i with
  | zero => simp [image]
  | succ i ih =>
    rw [image,read _ _ _ _ _ _ lt,ih]
    by_cases rd : r = d
    · by_cases eq : j = i
      · subst j; simp [rd]
      · simp [rd,eq,show j < i+1 ↔ j < i by omega]
    · simp [rd]

theorem fresh (F : File w) (d : ℕ) (x : BitVec w) (i r : ℕ) (lt : i < w) :
    (image F d x i r).getLsbD i = (F r).getLsbD i := by rw [bit _ _ _ _ _ _ lt]; simp

theorem final (F : File w) (d : ℕ) (x : BitVec w) : image F d x w = Function.update F d x := by
  funext r; apply BitVec.eq_of_getLsbD_eq; intro j lt
  rw [bit _ _ _ _ _ _ lt]; by_cases eq : r = d <;> simp [eq,lt]

theorem bind {α β : Type} (z : RM w α) (k : α → RM w β) (s : RF w) :
    (z >>= k).run s = (k (z.run s).1).run (z.run s).2 := rfl

theorem pass {α : Type} (body : ℕ → α → RM w (ForInStep α)) (acc : ℕ → α)
    (F : File w) (d : ℕ) (x : BitVec w) (a k : ℕ)
    (step : ∀ i, i < w → ∀ c, (body i (acc i)).run ⟨image F d x i,c⟩ =
      (.yield (acc (i+1)),⟨write (image F d x i) d i (x.getLsbD i),c+k⟩)) :
    (forIn (List.range w) (acc 0) body).run ⟨F,a⟩ = (acc w,⟨Function.update F d x,a+k*w⟩) := by
  have loop (n i : ℕ) (eq : i+n = w) :
      (forIn (List.range' i n) (acc i) body).run ⟨image F d x i,a+k*i⟩ = (acc w,⟨Function.update F d x,a+k*w⟩) := by
    induction n generalizing i with
    | zero => rw [Nat.add_zero] at eq; subst i; rw [final,List.range'_zero,List.forIn_nil]; rfl
    | succ n ih =>
      rw [List.range'_succ,List.forIn_cons,bind,step i (by omega)]
      have next := ih (i+1) (by omega)
      rw [Nat.mul_succ,←Nat.add_assoc] at next
      exact next
  rw [List.range_eq_range']; simpa only [image,Nat.mul_zero,Nat.add_zero] using loop w 0 (Nat.zero_add _)

private theorem carryTable (x y c : Bool) :
    let n := x.toNat + y.toNat + c.toNat
    decide (n % 2 = 1) = (x ^^ (y ^^ c)) ∧ n / 2 = (Bool.atLeastTwo x y c).toNat := by
  cases x <;> cases y <;> cases c <;> decide

def sum (x y : BitVec w) (c : Bool) := x + y + (BitVec.ofBool c).setWidth w

theorem column (x y : BitVec w) (c : Bool) (i : ℕ) (lt : i < w) :
    let n := (x.getLsbD i).toNat + (y.getLsbD i).toNat + (BitVec.carry i x y c).toNat
    decide (n % 2 = 1) = (sum x y c).getLsbD i ∧ n / 2 = (BitVec.carry (i+1) x y c).toNat := by
  dsimp only [sum]; rw [BitVec.getLsbD_add_add_bool lt,BitVec.carry_succ]; exact carryTable _ _ _

theorem plus (x y : BitVec w) : sum x y false = x+y := by simp [sum]
theorem minus (x y : BitVec w) : sum x (~~~y) true = x-y := by
  rw [BitVec.sub_eq_add_neg,BitVec.neg_eq_not_add,←BitVec.add_assoc]; simp [sum]; exact BitVec.setWidth_ofNat_one_eq_ofNat_one_of_lt (by decide : 0 < 1)

end PopRAM.BitPass

set_option autoImplicit false
namespace PopRAM.Slow
open BitPass Hand

/-- Abstract a low-to-high column operation. It can read two words (including aliases),
carry one bit and write a word. Direct arguments are fixed by the instruction. -/
structure Column (D : Type) where
  x : D
  y : D
  dst : D
  start : Bool
  op : ℕ → Bool → Bool → Bool → Bool × Bool

/-- The three interactions for one bit: read, read, write. -/
inductive Part where
  | first (carry : Bool)
  | second (carry left : Bool)
  | last (carry result : Bool)
  deriving DecidableEq, Fintype

namespace Column
variable {K D I O C : Type} [DecidableEq K] [DecidableEq D] {w k : ℕ}
    {go : Machine C (Hand I O K)} {target : C → Multiset (Hand I O K) → Prop}

structure Wiring (go : Machine C (Hand I O K)) (loc : D → ℕ → K) (u : Column D)
    (pc : ℕ → Part → C) (w : ℕ) : Prop where
  first : ∀ i < w, ∀ c, go (pc i (.first c)) = tap (loc u.x i) (fun b => (pc i (.second c b),b))
  second : ∀ i < w, ∀ c a, go (pc i (.second c a)) = tap (loc u.y i) (fun b =>
    (pc i (.last (u.op i c a b).1 (u.op i c a b).2), b))
  last : ∀ i < w, ∀ c r, go (pc i (.last c r)) = tap (loc u.dst i) (fun _ => (pc (i+1) (.first c),r))

def Correct (u : Column D) (F : D → BitVec w) (z : BitVec w) (carry : ℕ → Bool) :=
  carry 0 = u.start ∧ ∀ i < w, u.op i (carry i) ((F u.x).getLsbD i) ((F u.y).getLsbD i) =
    (carry (i+1),z.getLsbD i)

structure Chart (loc : D → ℕ → K) (w : ℕ) where
  bits : (D → BitVec w) → K → Bool
  read : ∀ F d i, i < w → bits F (loc d i) = (F d).getLsbD i
  alter : ∀ F d i b, i < w →
    bits (Function.update F d (setBit (F d) i b)) = Function.update (bits F) (loc d i) b

def partialWord (x z : BitVec w) : ℕ → BitVec w
  | 0 => x
  | i+1 => setBit (partialWord x z i) i (z.getLsbD i)

private theorem what (x z : BitVec w) (i j : ℕ) (lt : j < w) :
    (partialWord x z i).getLsbD j = if j < i then z.getLsbD j else x.getLsbD j := by
  induction i with
  | zero => simp [partialWord]
  | succ i ih =>
    rw [partialWord]
    by_cases e : j = i
    · subst j; cases b : z.getLsbD i <;> simp [setBit,b,lt]
    · cases b : z.getLsbD i <;> simpa [setBit,b,lt,e,show j < i+1 ↔ j < i by omega] using ih

theorem execute [Fintype K] {s : Multiset (Hand I O K)} (clean : Clean s) (F : D → BitVec w)
    {loc : D → ℕ → K} (chart : Chart loc w) (u : Column D) (pc : ℕ → Part → C)
    (circuit : Wiring go loc u pc w) (z : BitVec w) (carry : ℕ → Bool) (ok : Correct u F z carry)
    (after : Wins go target k (pc w (.first (carry w))) (bank (chart.bits (Function.update F u.dst z)) + s)) :
    Wins go target (k+3*w) (pc 0 (.first u.start)) (bank (chart.bits F) + s) := by
  let G := fun i => Function.update F u.dst (partialWord (F u.dst) z i)
  have fresh (d) (i) (lt : i < w) : chart.bits (G i) (loc d i) = (F d).getLsbD i := by
    rw [chart.read _ _ _ lt]; by_cases e : d = u.dst <;> simp [G,e,what _ _ _ _ lt]
  have loop (m i : ℕ) (eq : i+m = w) : Wins go target (k+3*m) (pc i (.first (carry i))) (bank (chart.bits (G i)) + s) := by
    induction m generalizing i with
    | zero =>
      rw [Nat.add_zero] at eq; subst i
      have e : partialWord (F u.dst) z w = z := by
        apply BitVec.eq_of_getLsbD_eq; intro j lt; rw [what _ _ _ _ lt,if_pos lt]
      simpa [G,e] using after
    | succ m ih =>
      have lt : i < w := by omega
      rw [show k+3*(m+1) = k+3*m+1+1+1 by omega]
      apply Hand.read clean _ _ _ (circuit.first i lt _); rw [fresh _ i lt]
      apply Hand.read clean _ _ _ (circuit.second i lt _ _); rw [fresh _ i lt,ok.2 i lt]
      apply Hand.put clean _ _ _ _ (circuit.last i lt _ _)
      rw [←chart.alter _ _ _ _ lt]
      have e : Function.update (G i) u.dst (setBit (G i u.dst) i (z.getLsbD i)) = G (i+1) := by
        simp [G,partialWord]
      rw [e]; exact ih (i+1) (by omega)
  simpa [G,partialWord,ok.1] using loop w 0 (by omega)

end Column
end PopRAM.Slow

set_option autoImplicit false
namespace PopRAM.Slow.Column
open BitPass
variable {D : Type} {w : ℕ}

def copy (x d : D) : Column D := ⟨x,x,d,false,fun _ _ b _ => (false,b)⟩
def load (x : BitVec w) (d : D) : Column D := ⟨d,d,d,false,fun i _ _ _ => (false,x.getLsbD i)⟩

theorem copy_ok (x d : D) (F : D → BitVec w) : Correct (copy x d) F (F x) (fun _ => false) :=
  ⟨rfl,fun _ _ => rfl⟩
theorem load_ok (x : BitVec w) (d : D) (F : D → BitVec w) : Correct (load x d) F x (fun _ => false) :=
  ⟨rfl,fun _ _ => rfl⟩

def arith (x y d : D) (c : Bool) (op : ℕ → Bool → Bool) : Column D :=
  ⟨x,y,d,c,fun i k a b =>
    let t := a.toNat + (op i b).toNat + k.toNat
    (decide (t/2 = 1),decide (t%2 = 1))⟩

private theorem correct (x y d : D) (c : Bool) (op : ℕ → Bool → Bool) (F : D → BitVec w)
    (Y : BitVec w) (h : ∀ i < w, op i ((F y).getLsbD i) = Y.getLsbD i) :
    Correct (arith x y d c op) F (sum (F x) Y c) (fun i => BitVec.carry i (F x) Y c) := by
  refine ⟨by simp [arith],?_⟩
  intro i hi; have eq := column (F x) Y c i hi
  simp only [arith,h i hi,eq.1,eq.2]
  cases BitVec.carry (i+1) (F x) Y c <;> rfl

def add (x y d : D) := arith x y d false (fun _ b => b)
def sub (x y d : D) := arith x y d true (fun _ b => !b)
def inc (x : D) := arith x x x false (fun i _ => decide (i = 0))
def dec (x : D) := arith x x x true (fun i _ => decide (i ≠ 0))

theorem add_ok (x y d : D) (F : D → BitVec w) :
    Correct (add x y d) F (F x + F y) (fun i => BitVec.carry i (F x) (F y) false) := by
  rw [←plus]; exact correct _ _ _ _ _ _ _ (fun _ _ => rfl)

theorem sub_ok (x y d : D) (F : D → BitVec w) :
    Correct (sub x y d) F (F x - F y) (fun i => BitVec.carry i (F x) (~~~(F y)) true) := by
  rw [←minus]; exact correct _ _ _ _ _ _ _ (fun _ hi => by simp [BitVec.getLsbD_not,hi])

theorem inc_ok (x : D) (F : D → BitVec w) :
    Correct (inc x) F (F x + 1) (fun i => BitVec.carry i (F x) 1 false) := by
  rw [←plus]; apply correct; intro i hi; simp [BitVec.getLsbD_one,show 0<w by omega]

theorem dec_ok (x : D) (F : D → BitVec w) :
    Correct (dec x) F (F x - 1) (fun i => BitVec.carry i (F x) (~~~1) true) := by
  rw [←minus]; apply correct; intro i hi; simp [BitVec.getLsbD_not,BitVec.getLsbD_one,hi,show 0<w by omega]

theorem dec_flag (hw : 0 < w) (x : BitVec w) :
    BitVec.carry w x (~~~1) true = decide (0 < x.toNat) := by
  rw [←BitVec.ule_eq_carry]; simp [BitVec.ule,BitVec.toNat_one,hw]; omega

theorem dec_word (m) (fit : m+1 < 2^w) : BitVec.ofNat w (m+1) - 1 = BitVec.ofNat w m := by
  rw [show BitVec.ofNat w (m+1) = BitVec.ofNat w m + 1 by simp [BitVec.ofNat_add]]
  exact add_sub_cancel_right _ _

end PopRAM.Slow.Column

set_option autoImplicit false
namespace PopRAM.Slow

abbrev Address (m u v : ℕ) := Fin m ⊕ (Fin u ⊕ Fin v)
abbrev Keys (D : Type) (w : ℕ) := (D × Fin w) ⊕ Fin (3*w)

namespace Layout
variable {D : Type} [DecidableEq D] {w : ℕ}

def pack {l : ℕ} (h : 0 < l) (i : ℕ) : Fin l := if hi : i < l then ⟨i,hi⟩ else ⟨0,h⟩

def word (hw : 0 < w) (d : D) (i : ℕ) : Keys D w := .inl (d,pack hw i)
def counter (hw : 0 < w) (_ : Unit) (i : ℕ) : Keys D w := .inr (pack (by omega) i)

def memory (F : D → BitVec w) (r : BitVec (3*w)) : Keys D w → Bool
  | .inl (d,i) => (F d).getLsbD i.val
  | .inr i => r.getLsbD i.val

private theorem change (z : BitVec w) (i : ℕ) (v : Bool) (j : Fin w) :
    (setBit z i v).getLsbD j.val = if j.val = i then v else z.getLsbD j.val := by
  by_cases eq : j.val = i
  · subst i; cases v <;> simp [setBit,j.isLt]
  · cases v <;> simp [setBit,j.isLt,eq]

def words (hw : 0 < w) (r : BitVec (3*w)) : Column.Chart (word (D := D) hw) w where
  bits F := memory F r
  read F d i hi := by simp [word,pack,hi,memory]
  alter F d i v hi := by
    funext k; cases k with
    | inr j => simp [memory,Function.update_apply,word]
    | inl u =>
      obtain ⟨x,j⟩ := u
      by_cases e : x = d
      · subst x; simpa [memory,word,Function.update_apply,pack,hi,Fin.ext_iff] using change (F d) i v j
      · simp [memory,word,Function.update_apply,e]

def countdown (hw : 0 < w) (F : D → BitVec w) : Column.Chart (counter (D := D) hw) (3*w) where
  bits V := memory F (V ())
  read V d i hi := by cases d; simp [counter,pack,hi,memory]
  alter V d i v hi := by
    cases d; funext k; cases k with
    | inr j => simpa [memory,Function.update_apply,counter,pack,hi,Fin.ext_iff] using change (V ()) i v j
    | inl p => obtain ⟨x,j⟩ := p; simp [memory,Function.update_apply,counter]

theorem keys (m u v w) : Fintype.card (Keys (Address m u v) w) = (m+u+v)*w + 3*w := by
  simp [Keys,Address,add_assoc]

end Layout
end PopRAM.Slow

set_option autoImplicit false
namespace PopRAM.Slow
variable {w : ℕ} {code : List Instr} {ρ : ℕ} {k : List ℕ} {s z : MState w}

def tally (s : MState w) := s.nRead + s.nRAM + s.nPrint

theorem halted (h : code.length ≤ s.ip) : ramStep code ρ s = some s := by
  simp [ramStep,List.getElem?_eq_none h]

theorem rest (h : code.length ≤ s.ip) {i t : ℕ} (atI : runSteps w code ρ k i = some s) (le : i ≤ t) :
    runSteps w code ρ k t = some s := by
  induction t,le using Nat.le_induction with
  | base => exact atI
  | succ t _ ih => rw [runSteps,ih,Option.bind_some,halted h]

theorem active (before : s.ip < code.length) (h : ramStep code ρ s = some z) :
    tally z = tally s + 1 := by
  rw [ramStep,List.getElem?_eq_getElem before] at h
  split at h
  all_goals repeat' first | contradiction | (cases h; simp [tally,MState.set,MState.nextRAM] <;> omega) | (split at h)

theorem atTally {t : ℕ} (h : runSteps w code ρ k t = some s) : runSteps w code ρ k (tally s) = some s := by
  induction t generalizing s with
  | zero => rw [runSteps] at h; cases h; rfl
  | succ t ih =>
    rw [runSteps] at h
    cases e : runSteps w code ρ k t with
    | none => simp [e] at h
    | some y =>
      rw [e,Option.bind_some] at h
      by_cases lt : y.ip < code.length
      · rw [active lt h,runSteps,ih e,Option.bind_some,h]
      · rw [halted (not_lt.mp lt)] at h; cases h; exact ih e

structure Complete (P : PProgram) (w : ℕ) (k : Fin (P.TR w) → ℕ) (s : MState w) : Prop where
  endState : runSteps w (P.code w) (P.rho w) (List.ofFn k) (P.T w) = some s
  enter : runSteps w (P.code w) (P.rho w) (List.ofFn k) (tally s) = some s
  time : tally s ≤ P.T w
  stopped : (P.code w).length ≤ s.ip
  reads : s.nRead = P.TR w
  prints : s.nPrint = P.TP w
  range : ∀ x ∈ s.output, 0 ≤ x ∧ x < 2^(w-1)

theorem complete (P : PProgram) (k : Fin (P.TR w) → ℕ)
    (good : Behaves (P.code w) w (P.TR w) (P.TRAM w) (P.TP w) (P.rho w) k) : ∃ s, Complete P w k s := by
  obtain ⟨_,s,run,halt,read,ram,pr,range⟩ := good
  have le : tally s ≤ P.T w := by unfold tally PProgram.T; omega
  exact ⟨s,rest halt (atTally run) le,atTally run,le,halt,read,pr,range⟩

theorem Complete.out {P : PProgram} {input : Fin (P.TR w) → ℕ} (h : Complete P w input s) (i : Fin (P.TP w)) :
    P.out w input i = (s.output.getD i 0).toNat := by simp [PProgram.out,progOut,h.endState]

/-- Backwards induction on successful evaluation yields a forward computation chain,
skipping all padding steps after the halt. -/
theorem execute_to {t} (e : runSteps w code ρ k t = some s) (p : MState w → Prop)
    (start : p (MState.init k))
    (next : ∀ y z, p y → y.ip < code.length → ramStep code ρ y = some z → p z) : p s := by
  induction t generalizing s with
  | zero => simp [runSteps] at e; subst s; exact start
  | succ t ih =>
    rw [runSteps] at e
    cases h : runSteps w code ρ k t with
    | none => simp [h] at e
    | some y =>
      rw [h,Option.bind_some] at e
      by_cases lt : y.ip < code.length
      · exact next _ _ (ih h) lt e
      · rw [halted (not_lt.mp lt)] at e; cases e; exact ih h

end PopRAM.Slow

set_option autoImplicit false
namespace PopRAM.Slow.Hand
variable {I O K C : Type} {go : Machine C (Hand I O K)} {goal : C → Multiset (Hand I O K) → Prop}
    {k : ℕ} {c d : C}

/-- Consume a still uncounted blank; leave a prescribed worker. -/
def fill (d : C) (x : Hand I O K) : Hand I O K → Option (C × Hand I O K)
  | .raw none => some (d,x)
  | _ => none

theorem convertBlank (x : Hand I O K) (s : Multiset (Hand I O K)) (act : go c = fill d x)
    (done : Wins go goal k d (x ::ₘ s)) : Wins go goal (k+1) c (raw none ::ₘ s) := by
  refine Wins.only (by rw [act]; rfl) ?_ done
  intro z h yes; rw [act] at yes; cases z <;> try contradiction
  rename_i i; cases i <;> first | rfl | contradiction

/-- Indexing the fixed allocation table by position avoids a list in the controller. -/
def build (pc : ℕ → C) (xs : List (Hand I O K)) (go : Machine C (Hand I O K)) :=
  ∀ (i : ℕ) (x : Hand I O K), xs[i]? = some x → go (pc i) = fill (pc (i+1)) x

theorem reserve (pc : ℕ → C) (xs : List (Hand I O K)) (s : Multiset (Hand I O K))
    (act : build pc xs go) (done : Wins go goal k (pc xs.length) ((xs : Multiset _) + s)) :
    Wins go goal (k+xs.length) (pc 0) (Multiset.replicate xs.length (raw none) + s) := by
  induction xs generalizing pc s with
  | nil => simpa using done
  | cons x xs ih =>
    let pc' (i) := pc (i+1)
    have next : build pc' xs go := by
      intro i y e; exact act (i+1) y (by simpa using e)
    have rest : Wins go goal k (pc' xs.length) ((xs : Multiset _) + (x ::ₘ s)) := by
      change Wins go goal k (pc (xs.length+1)) ((x ::ₘ (xs : Multiset _)) + s) at done
      simpa only [pc',Multiset.add_cons,Multiset.cons_add] using done
    have tail := ih pc' (x ::ₘ s) next rest
    rw [List.length_cons,Multiset.replicate_succ,Multiset.cons_add,Nat.add_succ]
    apply convertBlank x _ (act 0 x rfl); simpa [pc',Multiset.add_cons] using tail

theorem transfer (pc : Option I → C) (born : ∀ i, go (pc (some i)) = fill (pc none) (raw (some i)))
    (lab : Option I) (s : Multiset (Hand I O K)) (b : ℕ) (inputs : Multiset (Hand I O K))
    (counted : raw lab ::ₘ s = Multiset.replicate (b+1) (raw none) + inputs)
    (finish : Wins go goal k (pc none) (Multiset.replicate b (raw none) + inputs)) :
    Wins go goal (k+1) (pc lab) s := by
  rw [Multiset.replicate_succ,Multiset.cons_add] at counted
  cases lab with
  | none => rw [(Multiset.cons_inj_right _).mp counted]; exact finish.mono (Nat.le_succ _)
  | some i =>
    have mem : raw none ∈ s := by
      have h : raw none ∈ raw (some i) ::ₘ s := by rw [counted]; simp
      simpa using h
    obtain ⟨r,e⟩ := Multiset.exists_cons_of_mem mem; subst s
    rw [Multiset.cons_swap] at counted
    apply convertBlank _ _ (born i)
    rw [(Multiset.cons_inj_right _).mp counted]; exact finish

end PopRAM.Slow.Hand

set_option autoImplicit false
namespace PopRAM.Slow
variable {P : PProgram} {C w : ℕ}

private theorem poly (w c : ℕ) : (w+1)^c ≤ (c+1)^c * 2^w := by
  let q := w/(c+1)
  have bound : w < (q+1)*(c+1) := (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self _)
  have part : q+1 ≤ 2^q := Nat.lt_two_pow_self
  have small : q*c ≤ w := (Nat.mul_le_mul_left q (Nat.le_succ _)).trans (Nat.div_mul_le_self _ _)
  calc
    _ ≤ ((c+1)*2^q)^c := by
      apply Nat.pow_le_pow_left
      rw [Nat.mul_comm]; exact bound.trans_le (Nat.mul_le_mul_right _ part)
    _ = (c+1)^c*2^(q*c) := by rw [mul_pow,pow_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) small)

private theorem large (P : PProgram) : ∃ K : ℕ, ∀ w, P.T w + P.rho' w + 1 ≤ K * 2^w := by
  obtain ⟨c,h⟩ := P.poly
  obtain ⟨d,g⟩ := P.rho_le
  refine ⟨(d+2)*(c*(c+1)^c)+5,?_⟩
  intro w
  have p := (h w).trans (Nat.mul_le_mul_left c (poly w c))
  rw [←mul_assoc c] at p
  have z := Nat.mul_le_mul_left d p
  have pos : 1 ≤ 2^w := Nat.one_le_pow _ _ (by decide)
  have r := g w
  unfold PProgram.T PProgram.rho'; nlinarith

structure Room (P : PProgram) (C w : ℕ) : Prop where
  width : 3 ≤ w
  many : 2 ≤ P.nPop C w
  tokens : P.rho' w*w + P.TR w*2^(w-1) + P.TP w*2^(w-1) ≤ P.nPop C w
  fits : P.nPop C w < 2^(3*w)

theorem Room.log (h : Room P C w) : Nat.log 2 (P.nPop C w) + 1 ≤ 3*w :=
  Nat.log_lt_of_lt_pow (by have := h.many; omega) h.fits

theorem Room.memory (h : Room P C w) :
    Fintype.card (Keys (Address (P.rho w) (P.TR w) (P.TP w)) w) + 2 + 1 +
      P.TR w*2^(w-1) + P.TP w*2^(w-1) ≤ P.nPop C w := by
  rw [Layout.keys]; have bound := h.tokens; unfold PProgram.rho' at bound; have := h.width; nlinarith

theorem resources (P : PProgram) (hC : 2 ≤ C) : ∃ K w₀ : ℕ, ∀ w ≥ w₀,
    Room P C w ∧ P.T w ≤ K * P.nPop C w := by
  obtain ⟨K,h⟩ := large P
  refine ⟨K,C*(K+K)+3,?_⟩; intro w hw
  have cap := h w
  have big : (P.TR w + P.TP w + 1) + P.rho' w ≤ K * 2^w := by unfold PProgram.T at cap; omega
  have one : 1 ≤ 2^w := Nat.one_le_pow _ _ (by decide)
  have w2 : w ≤ 2^w := Nat.lt_two_pow_self.le
  have first : 2^w ≤ (P.TR w+P.TP w+1)*2^w := Nat.le_mul_of_pos_left _ (by omega)
  have base : (P.TR w+P.TP w+1)*2^w + P.rho' w*w ≤ P.nPop C w := Nat.le_mul_of_pos_left _ (by omega)
  have n2 := first.trans ((Nat.le_add_right _ _).trans base)
  have enough : P.nPop C w < 2^(3*w) := by
    have ratio : C*(K+K) < 2^w := by omega
    calc
      _ ≤ C*((K*2^w)*2^w + (K*2^w)*2^w) := by unfold PProgram.nPop; gcongr <;> omega
      _ = C*(K+K)*2^w*2^w := by ring
      _ < 2^w*2^w*2^w := by gcongr
      _ = 2^(3*w) := by rw [←pow_add,←pow_add]; congr 1; omega
  have supply : P.rho' w*w + P.TR w*2^(w-1) + P.TP w*2^(w-1) ≤ P.nPop C w := by
    have u := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le w 1)
    apply le_trans _ base; nlinarith [Nat.mul_le_mul_left (P.TR w) u,Nat.mul_le_mul_left (P.TP w) u]
  exact ⟨⟨by omega,by omega,supply,enough⟩,(show P.T w ≤ K*2^w by omega).trans (Nat.mul_le_mul_left _ n2)⟩

end PopRAM.Slow

set_option autoImplicit false
namespace PopRAM.Slow.Hand
variable {I O K C : Type} {go : Machine C (Hand I O K)} {goal : C → Multiset (Hand I O K) → Prop}
    {k : ℕ} {c : C}

def takeRaw (g : Option I → C) : Hand I O K → Option (C × Hand I O K)
  | .raw i => some (g i,spare)
  | _ => none

/-- Every possible next label is charged once, regardless of the order of meetings. -/
theorem pick (s : Multiset (Option I)) (pos : 0 < s.card) (extra : Multiset (Hand I O K))
    (no : ∀ i, raw i ∉ extra) (g : Option I → C) (act : go c = takeRaw g)
    (next : ∀ i t, s = i ::ₘ t → Wins go goal k (g i) (spare ::ₘ (t.map raw + extra))) :
    Wins go goal (k+1) c (s.map raw + extra) := by
  apply Wins.ask
  · obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp pos
    exact ⟨raw x,Multiset.mem_add.mpr (.inl (Multiset.mem_map_of_mem _ hx)),by simp [act,takeRaw]⟩
  intro x t d y eq play
  rw [act] at play
  cases x <;> try contradiction
  rename_i i
  simp [takeRaw] at play; obtain ⟨rfl,rfl⟩ := play
  have h : raw i ∈ s.map raw + extra := by rw [eq]; simp
  obtain ⟨j,hj,e⟩ := Multiset.mem_map.mp ((Multiset.mem_add.mp h).resolve_right (no i))
  cases e
  obtain ⟨r,er⟩ := Multiset.exists_cons_of_mem hj
  rw [er,Multiset.map_cons,Multiset.cons_add] at eq
  rw [←(Multiset.cons_inj_right _).mp eq]; exact next _ _ er

private theorem noRaw [Fintype K] (F : K → Bool) (i : Option I) :
    (raw i : Hand I O K) ∉ bank F := by simp [bank]

def pile (s : Multiset (Option I)) (q : ℕ) (u : Option I) (v : Option O) : Multiset (Hand I O K) :=
  s.map raw + Multiset.replicate q spare + (reader u ::ₘ printer v ::ₘ 0)

theorem pile_clean (s : Multiset (Option I)) (q : ℕ) (u : Option I) (v : Option O) :
    Clean (K := K) (pile s q u v) := by
  intro x hx; simp only [pile,Multiset.mem_add,Multiset.mem_map,Multiset.mem_replicate,
    Multiset.mem_cons,Multiset.notMem_zero,or_false] at hx
  rcases hx with (⟨i,_,rfl⟩|⟨_,rfl⟩)|rfl|rfl <;> rfl

theorem takePile [Fintype K] (F : K → Bool) (s : Multiset (Option I)) (pos : 0 < s.card)
    (q : ℕ) (u : Option I) (v : Option O) (g : Option I → C) (act : go c = takeRaw g)
    (next : ∀ i t, s = i ::ₘ t → Wins go goal k (g i) (bank F + pile t (q+1) u v)) :
    Wins go goal (k+1) c (bank F + pile s q u v) := by
  let extra := bank F + (Multiset.replicate q spare + (reader u ::ₘ printer v ::ₘ 0) : Multiset (Hand I O K))
  have eq (z : Multiset (Option I)) : bank F + pile z q u v = z.map raw + extra := by unfold pile extra; ac_rfl
  rw [eq]
  refine pick s pos extra ?_ g act ?_
  · intro i; simp [extra,noRaw,Multiset.mem_replicate]
  intro i t e; have h := next i t e
  rw [←eq t]; simpa only [pile,Multiset.replicate_succ,←Multiset.singleton_add,add_assoc,add_comm,add_left_comm] using h

end PopRAM.Slow.Hand

set_option autoImplicit false
namespace PopRAM.Slow
open Column Layout Hand
namespace Census
variable {w m u v : ℕ} {C : Type}

abbrev Card (m u v w : ℕ) := Hand (Fin u) (Fin v) (Keys (Address m u v) w)

/-- Count down before each census request. A borrow on zero finishes the census. -/
structure Wiring (go : Machine C (Card m u v w)) (hw : 0 < w) where
  test : ℕ → Part → C
  take : C
  inc : Fin u → ℕ → Part → C
  exit : C
  countdown : Column.Wiring go (counter hw) (Column.dec ()) test (3*w)
  branch : ∀ b, test (3*w) (.first b) = if b then take else exit
  gather : go take = takeRaw (fun i => i.elim (test 0 (.first true)) (fun j => inc j 0 (.first false)))
  update : ∀ j, Column.Wiring go (word hw) (Column.inc (.inr (.inl j))) (inc j) w
  back : ∀ j b, inc j w (.first b) = test 0 (.first true)

def data (m v w : ℕ) (count : Fin u → ℕ) : Address m u v → BitVec w
  | .inr (.inl j) => BitVec.ofNat w (count j)
  | _ => 0

private theorem succ (j : Fin u) (count : Fin u → ℕ) :
    Function.update (data m v w count) (.inr (.inl j)) (data m v w count (.inr (.inl j)) + 1) =
      data m v w (Function.update count j (count j + 1)) := by
  funext x; rcases x with i|i|i
  · simp [Function.update_apply,data]
  · by_cases e : i = j <;> simp [Function.update_apply,data,e,BitVec.ofNat_add]
  · simp [Function.update_apply,data]

variable {go : Machine C (Card m u v w)} {goal : C → Multiset (Card m u v w) → Prop}
    {hw : 0 < w} {k : ℕ}

def table (m v w : ℕ) (count : Fin u → ℕ) (left : ℕ) :=
  memory (data m v w count) (BitVec.ofNat (3*w) left)

private theorem used (s : Multiset (Option (Fin u))) (count want : Fin u → ℕ) (j : Fin u)
    (h : ∀ i, count i + (some j ::ₘ s).count (some i) = want i) :
    ∀ i, (Function.update count j (count j + 1)) i + s.count (some i) = want i := by
  intro i; have e := h i
  by_cases eq : i = j
  · subst i; rw [Multiset.count_cons_self] at e; rw [Function.update_self]; omega
  · rw [Multiset.count_cons_of_ne (by simpa using eq : some i ≠ some j)] at e
    rwa [Function.update_of_ne eq]

/-- The consumed input registers plus the unconsumed labels are the requested counts. -/
theorem run (wire : Wiring go hw) (want : Fin u → ℕ) (r : ℕ) (a : Option (Fin u)) (b : Option (Fin v))
    (finish : Wins go goal k wire.exit
      (bank (memory (data m v w want) (-1)) + pile 0 r a b))
    (s : Multiset (Option (Fin u))) (q : ℕ) (count : Fin u → ℕ) (hr : s.card + q = r)
    (small : s.card < 2^(3*w)) (h : ∀ i, count i + s.count (some i) = want i) :
    Wins go goal (k+9*w+s.card*(12*w+1)) (wire.test 0 (.first true))
      (bank (table m v w count s.card) + pile s q a b) := by
  induction s using Multiset.strongInductionOn generalizing count q with
  | _ s ih =>
    let F := data m v w count
    let x := BitVec.ofNat (3*w) s.card
    have hw' : 0 < 3*w := by omega
    have flag : BitVec.carry (3*w) x (~~~1) true = decide (0 < s.card) := by
      rw [dec_flag hw']; simp [x,Nat.mod_eq_of_lt small]
    rw [show k+9*w+s.card*(12*w+1) = (k+s.card*(12*w+1))+3*(3*w) by omega]
    refine Column.execute (pile_clean s q a b) (fun _ => x) (countdown hw F) (Column.dec ()) wire.test
      wire.countdown _ _ (dec_ok () _) ?_
    rw [wire.branch,flag]
    change Wins _ _ _ _ (bank (memory F (x - 1)) + _)
    by_cases pos : 0 < s.card
    · rw [if_pos (decide_eq_true pos)]
      obtain ⟨l,el⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
      have sub : x - 1 = BitVec.ofNat (3*w) l := by unfold x; rw [el]; exact dec_word l (by omega)
      rw [sub,el,Nat.succ_mul,←Nat.add_assoc,←Nat.add_assoc]
      apply takePile _ s pos _ _ _ _ wire.gather
      intro i t eq
      have et : t.card = l := by rw [eq,Multiset.card_cons] at el; omega
      have below : t < s := by rw [eq]; exact Multiset.lt_cons_self _ _
      have balance : t.card + (q+1) = r := by omega
      have fit : t.card < 2^(3*w) := by omega
      rw [←et]
      cases i with
      | none =>
        have h' : ∀ i, count i + t.count (some i) = want i := by
          intro i; simpa [eq] using h i
        exact (ih t below (q+1) count balance fit h').mono (by omega)
      | some j =>
        have next := ih t below (q+1) _ balance fit (used t count want j (by rw [←eq]; exact h))
        rw [show k+t.card*(12*w+1)+12*w = (k+9*w+t.card*(12*w+1))+3*w by omega]
        refine Column.execute (pile_clean t (q+1) a b) F (words hw (BitVec.ofNat (3*w) t.card)) _ _ (wire.update j)
          _ _ (inc_ok _ _) ?_
        rw [wire.back]; unfold F; simp only [Column.inc,Column.arith,succ]; exact next
    · have zero : s = 0 := Multiset.card_eq_zero.mp (by omega)
      subst s; simp at hr h; subst q
      have e : count = want := funext h
      subst count; simpa [F,x] using finish

end Census
end PopRAM.Slow

set_option autoImplicit false
namespace PopRAM.Slow
open Hand Finset
variable {n u v m w : ℕ}

def labels (lab : Fin n → Option (Fin u)) := univ.val.map lab

theorem counts (lab : Fin n → Option (Fin u)) (k : Fin u → ℕ) (h : HasCounts lab k) (j : Fin u) :
    (labels lab).count (some j) = k j := by
  rw [←h j,labels,Multiset.count_eq_card_filter_eq,Multiset.filter_map,Multiset.card_map]
  have eq : univ.filter ((some j = ·) ∘ lab) = univ.filter (fun i => lab i = some j) := by
    ext; simp [eq_comm]
  exact congrArg Finset.card eq

theorem divide (lab : Fin n → Option (Fin u)) (k : Fin u → ℕ) (h : HasCounts lab k) (B : ℕ)
    (space : B+1 + (∑ j, k j) ≤ n) :
    ∃ s : Multiset (Option (Fin u)), labels lab = Multiset.replicate (B+1) none + s ∧
      s.card = n-1-B ∧ ∀ j, s.count (some j) = k j := by
  have all : (∑ i, (labels lab).count i) = n := by
    rw [Multiset.sum_count_eq_card (by simp),labels,Multiset.card_map]; simp
  rw [Fintype.sum_option] at all
  simp_rw [counts lab k h] at all
  have le : Multiset.replicate (B+1) none ≤ labels lab :=
    Multiset.le_count_iff_replicate_le.mp (by omega)
  obtain ⟨s,e⟩ := exists_add_of_le le
  refine ⟨s,e,?_,?_⟩
  · have card := congrArg Multiset.card e
    simp [labels] at card; omega
  · intro j; have eq := counts lab k h j; rw [e,Multiset.count_add,Multiset.count_replicate] at eq; simpa using eq

theorem labelTransfer {C K : Type} {go : Machine C (Hand (Fin u) (Fin v) K)}
    {goal : C → Multiset (Hand (Fin u) (Fin v) K) → Prop} {k : ℕ}
    (pc : Option (Fin u) → C) (born : ∀ i, go (pc (some i)) = fill (pc none) (raw (some i)))
    (lab : Fin n → Option (Fin u)) (a : Fin n) (B) (s : Multiset (Option (Fin u)))
    (e : labels lab = Multiset.replicate (B+1) none + s)
    (finish : Wins go goal k (pc none) (Multiset.replicate B (raw none) + s.map raw)) :
    Wins go goal (k+1) (pc (lab a)) (bench a (raw ∘ lab)) := by
  apply transfer pc born _ _ B _ _ finish
  have eq := congrArg (Multiset.map (raw (O := Fin v) (K := K))) e
  rw [Multiset.map_add,Multiset.map_replicate,labels,Multiset.map_map] at eq
  change (raw ∘ lab) a ::ₘ _ = _
  rw [←eq,bench,←Multiset.map_cons,←Finset.insert_val_of_notMem (notMem_erase _ _),Finset.insert_erase (mem_univ _)]

noncomputable def kit {K : Type} [Fintype K] (F : K → Bool) (a : Option (Fin u)) (b : Option (Fin v)) : List (Hand (Fin u) (Fin v) K) :=
  reader a :: printer b :: (Finset.univ.toList.map fun i => cell i (F i))

theorem lengthKit {K : Type} [Fintype K] (F : K → Bool) (a : Option (Fin u)) (b : Option (Fin v)) :
    (kit F a b).length = Fintype.card K + 2 := by simp [kit]

theorem kitInit {K : Type} [Fintype K] (F : K → Bool) (a : Option (Fin u)) (b : Option (Fin v))
    (s : Multiset (Option (Fin u))) :
    (kit F a b : Multiset _) + s.map raw = bank F + pile s 0 a b := by
  simp only [kit,←Multiset.cons_coe,←Multiset.map_coe,Finset.coe_toList,bank,pile,Multiset.replicate_zero,←Multiset.singleton_add,add_zero]; ac_rfl

end PopRAM.Slow

set_option autoImplicit false
namespace PopRAM.Slow
open Hand

namespace Column
variable {I O K D C : Type} [DecidableEq K] {w : ℕ}

def reply (loc : D → ℕ → K) (op : Column D) (pc : ℕ → Part → C) (i : ℕ) :
    Part → Hand I O K → Option (C × Hand I O K)
  | .first carry => tap (loc op.x i) (fun b => (pc i (.second carry b),b))
  | .second carry left => tap (loc op.y i) (fun b =>
      let out := op.op i carry left b
      (pc i (.last out.1 out.2),b))
  | .last carry result => tap (loc op.dst i) (fun _ => (pc (i+1) (.first carry),result))

def place (active : Fin w → Part → C) (after : Bool → C) (i : ℕ) (p : Part) : C :=
  if h : i < w then active ⟨i,h⟩ p else after (match p with | .first c => c | _ => false)

theorem place_stop (active : Fin w → Part → C) (after : Bool → C) (c) :
    place active after w (.first c) = after c := by simp [place]

theorem setup (go : Machine C (Hand I O K)) (loc : D → ℕ → K) (op : Column D)
    (active : Fin w → Part → C) (after : Bool → C)
    (rule : ∀ i p, go (active i p) = reply loc op (place active after) i.val p) :
    Wiring go loc op (place active after) w := by
  constructor
  · intro i lt c; simp only [place,dif_pos lt,rule,reply]
  · intro i lt c a; simpa only [place,dif_pos lt,reply] using rule ⟨i,lt⟩ (.second c a)
  · intro i lt c r; simpa only [place,dif_pos lt,reply] using rule ⟨i,lt⟩ (.last c r)

end Column

/-- A transition that only changes control uses the next arbitrary responder. -/
def jump {C R : Type} (d : C) (x : R) := some (d,x)

theorem Wins.jump {C R : Type} {go : Machine C R} {goal : C → Multiset R → Prop}
    {c d : C} {k : ℕ} {s : Multiset R} (pos : 0 < s.card) (act : go c = Slow.jump d)
    (later : Wins go goal k d s) : Wins go goal (k+1) c s := by
  obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp pos
  refine .ask ⟨x,hx,by simp [act,Slow.jump]⟩ ?_
  intro z t a b eq e; rw [act,Slow.jump] at e; cases e; rw [←eq]; exact later

end PopRAM.Slow

set_option autoImplicit false
namespace PopRAM.Slow
open Hand Column Layout

/-- The opcode fixes direct operands. A copy holds at most one computed address. -/
inductive CPU (L m u v w : ℕ) where
  | fetch (ip : Fin (L+1))
  | indirect (ip : Fin (L+1)) (i : Fin w) (value : Fin (m+1))
  | pass (ip : Fin (L+1)) (dynamic : Option (Address m u v)) (i : Fin w) (part : Part)
  deriving Fintype, DecidableEq

namespace CPU
variable {m u v w L : ℕ} {C : Type}

def pc (L i : ℕ) : Fin (L+1) := ⟨min L i,by omega⟩
def index (n i : ℕ) : Option (Fin n) := if lt : i < n then some ⟨i,lt⟩ else none

def direct (r : ℕ) : Option (Address m u v) := (index m r).map Sum.inl

def job (w : ℕ) (I : Instr) (d : Option (Address m u v)) : Option (Column (Address m u v)) := do
  match I with
  | .load z r => return Column.load (BitVec.ofInt w z) (← direct r)
  | .add x y r => return Column.add (← direct x) (← direct y) (← direct r)
  | .sub x y r => return Column.sub (← direct x) (← direct y) (← direct r)
  | .copyInd _ r | .read r => return Column.copy (← d) (← direct r)
  | .storeInd x _ | .print x => return Column.copy (← direct x) (← d)
  | .jge _ _ => none

def carryIn : Instr → Bool
  | .sub .. => true
  | _ => false

def pointer : Instr → ℕ
  | .copyInd x _ | .storeInd _ x | .jge x _ => x
  | _ => 0

def cursorRead (f : Fin u → C) : Census.Card m u v w → Option (C × Census.Card m u v w)
  | .reader (some i) => some (f i,.reader (index u (i.val+1)))
  | _ => none

def cursorPrint (f : Fin v → C) : Census.Card m u v w → Option (C × Census.Card m u v w)
  | .printer (some i) => some (f i,.printer (index v (i.val+1)))
  | _ => none

variable (hw : 0 < w) (code : List Instr) (inject : CPU code.length m u v w → C) (exit : C)

abbrev CPUOf (code : List Instr) (m u v w) := CPU code.length m u v w

def enter (i : ℕ) := inject (.fetch (pc code.length i))

def pipe (ip : Fin (code.length+1)) (d : Option (Address m u v)) :=
  place (fun i p => inject (.pass ip d i p)) (fun _ => enter code inject (ip.val+1))

def seek (ip : Fin (code.length+1)) (i value : ℕ) : C :=
  if lt : i < w then inject (.indirect ip ⟨i,lt⟩ (pc m value))
  else pipe code inject ip (direct value) 0 (.first false)

def ask (ip : Fin (code.length+1)) (I : Instr) : Census.Card m u v w → Option (C × Census.Card m u v w) :=
  match I with
  | .copyInd .. | .storeInd .. => jump (seek code inject ip 0 0)
  | .read _ => cursorRead (fun i => pipe code inject ip (some (.inr (.inl i))) 0 (.first false))
  | .print _ => cursorPrint (fun i => pipe code inject ip (some (.inr (.inr i))) 0 (.first false))
  | .jge r z => match direct (m := m) (u := u) (v := v) r with
    | some d => tap (word hw d (w-1)) (fun b => (enter code inject (if b then ip.val+1 else z),b))
    | none => fun _ => none
  | _ => jump (pipe code inject ip none 0 (.first (carryIn I)))

def cpu : CPUOf code m u v w → Census.Card m u v w → Option (C × Census.Card m u v w)
  | .fetch ip => match code[ip.val]? with
    | none => jump exit
    | some I => ask hw code inject ip I
  | .pass ip d i p => match code[ip.val]?.bind (fun I => job w I d) with
    | none => fun _ => none
    | some op => reply (word hw) op (pipe code inject ip d) i.val p
  | .indirect ip i value => match code[ip.val]?.bind (fun I => direct (m := m) (u := u) (v := v) (pointer I)) with
    | none => fun _ => none
    | some d => tap (word hw d i.val) (fun b =>
        (seek code inject ip (i.val+1) (value.val + if b then 2^i.val else 0),b))

end CPU
end PopRAM.Slow

set_option autoImplicit false
namespace PopRAM.Slow.CPU
open Hand Layout
variable {m u v w : ℕ} {C : Type} {go : Machine C (Census.Card m u v w)}
    {goal : C → Multiset (Census.Card m u v w) → Prop} {code : List Instr} {hw : 0 < w}
    {inject : CPUOf code m u v w → C} {exit : C}

def ImplementsCPU (go : Machine C (Census.Card m u v w)) (hw : 0 < w) (code : List Instr)
    (inject : CPUOf code m u v w → C) (exit : C) := ∀ a, go (inject a) = cpu hw code inject exit a

variable (wire : ImplementsCPU go hw code inject exit)
include wire

theorem dispatch {i : ℕ} {I : Instr} (lt : i < code.length) (ins : code[i]? = some I) :
    go (enter code inject i) = ask hw code inject (pc code.length i) I := by
  have e : (pc code.length i).val = i := min_eq_right lt.le
  rw [enter,wire,cpu]; simp only [e,ins]

theorem loaded (ip : Fin (code.length+1)) {I : Instr} (ins : code[ip.val]? = some I)
    {d : Option (Address m u v)} {op : Column (Address m u v)} (jobEq : job w I d = some op) :
    Column.Wiring go (word hw) op (pipe code inject ip d) w := by
  apply Column.setup; intro i p
  rw [wire,cpu]; simp only [ins,Option.bind_some,jobEq]; rfl

omit wire in
private theorem part (x : BitVec w) (i : ℕ) :
    x.toNat % 2^(i+1) = x.toNat % 2^i + (if x.getLsbD i then 2^i else 0) := by
  rw [Nat.mod_pow_succ,←Nat.toNat_testBit]
  change _ + _ * (x.getLsbD i).toNat = _
  cases x.getLsbD i <;> simp

omit wire in
theorem ptr {x : BitVec w} {b : ℕ} (e : addr m x = some b) : x.toNat = b ∧ b < m := by
  unfold addr at e; split at e
  · rename_i ok; cases e
    cases sign : x.msb with
    | true => exact False.elim ((BitVec.toInt_neg_of_msb_true sign).not_ge ok.1)
    | false => rw [BitVec.toInt_eq_toNat_of_msb sign] at ok ⊢; omega
  · contradiction

theorem walk {s : Multiset (Census.Card m u v w)} (clean : Clean s) (F : Address m u v → BitVec w)
    (ip : Fin (code.length+1)) {I : Instr} (ins : code[ip.val]? = some I)
    (p : Address m u v) (src : direct (pointer I) = some p) (b k : ℕ) (ok : addr m (F p) = some b)
    (after : Wins go goal k (pipe code inject ip (direct b) 0 (.first false)) (bank (memory F (-1)) + s)) :
    Wins go goal (k+w) (seek code inject ip 0 0) (bank (memory F (-1)) + s) := by
  have fit := ptr ok
  let x := F p
  let pre := fun i : ℕ => x.toNat % 2^i
  have loop (l i : ℕ) (e : i+l = w) : Wins go goal (k+l) (seek code inject ip i (pre i))
      (bank (memory F (-1)) + s) := by
    induction l generalizing i with
    | zero =>
      rw [Nat.add_zero] at e; subst i
      have q : pre w = b := (Nat.mod_eq_of_lt x.isLt).trans fit.1
      rw [q,seek,dif_neg (by omega)]; exact after
    | succ l ih =>
      have lt : i < w := by omega
      have bnd : (pc m (pre i)).val = pre i := min_eq_right ((Nat.mod_le _ _).trans (fit.1.le.trans fit.2.le))
      rw [seek,dif_pos lt, Nat.add_succ]
      have rule := wire (.indirect ip ⟨i,lt⟩ (pc m (pre i)))
      rw [cpu] at rule; simp only [ins,Option.bind_some,src,bnd] at rule
      apply Hand.read clean _ _ _ rule
      have bit : memory F (-1) (word hw p i) = x.getLsbD i := (words hw (-1)).read F p i lt
      rw [bit]; exact (show Wins go goal (k+l) (seek code inject ip (i+1) (pre i + if x.getLsbD i then 2^i else 0))
        (bank (memory F (-1)) + s) by rw [show pre i + (if x.getLsbD i then 2^i else 0) = pre (i+1) from (part x i).symm]; exact ih (i+1) (by omega))
  simpa [pre,Nat.mod_one] using loop w 0 (by omega)

end PopRAM.Slow.CPU

set_option autoImplicit false
namespace PopRAM.Slow.CPU
open Hand Layout
variable {m u v w k r : ℕ} {C : Type} {go : Machine C (Census.Card m u v w)}
    {goal : C → Multiset (Census.Card m u v w) → Prop} {c : C}

abbrev store (r a b : ℕ) (F : Address m u v → BitVec w) : Multiset (Census.Card m u v w) :=
  bank (memory F (-1)) + pile 0 r (index u a) (index v b)

private theorem shiftR (F : Address m u v → BitVec w) (a b : ℕ) :
    store r a b F = reader (index u a) ::ₘ (printer (index v b) ::ₘ
      (bank (memory F (-1)) + Multiset.replicate r spare)) := by
  simp only [store,pile,Multiset.map_zero,zero_add,←Multiset.singleton_add,add_zero]; ac_rfl

private theorem shiftP (F : Address m u v → BitVec w) (a b : ℕ) :
    store r a b F = printer (index v b) ::ₘ (reader (index u a) ::ₘ
      (bank (memory F (-1)) + Multiset.replicate r spare)) := by
  rw [shiftR,Multiset.cons_swap]

theorem advanceR (F : Address m u v → BitVec w) (a b : ℕ) (lt : a < u)
    (f : Fin u → C) (act : go c = cursorRead f)
    (after : Wins go goal k (f ⟨a,lt⟩) (store r (a+1) b F)) :
    Wins go goal (k+1) c (store r a b F) := by
  rw [shiftR] at after ⊢; rw [index,dif_pos lt]
  apply Wins.only _ _ after
  · rw [act]; rfl
  intro z hz; rw [act]; cases z <;> simp [cursorRead,bank,Multiset.mem_replicate] at hz ⊢

theorem advanceP (F : Address m u v → BitVec w) (a b : ℕ) (lt : b < v)
    (f : Fin v → C) (act : go c = cursorPrint f)
    (after : Wins go goal k (f ⟨b,lt⟩) (store r a (b+1) F)) :
    Wins go goal (k+1) c (store r a b F) := by
  rw [shiftP] at after ⊢; rw [index,dif_pos lt]
  apply Wins.only _ _ after
  · rw [act]; rfl
  intro z hz; rw [act]; cases z <;> simp [cursorPrint,bank,Multiset.mem_replicate] at hz ⊢

theorem progress (F : Address m u v → BitVec w) (a b : ℕ) : 0 < (store r a b F).card := by
  rw [shiftR,Multiset.card_cons]; omega

end PopRAM.Slow.CPU

set_option autoImplicit false
namespace PopRAM.Slow.CPU
variable {m u v w : ℕ} {k : Fin u → ℕ} {s : MState w} {code : List Instr}

/-- A total projection of the RAM configuration; unwritten output slots are zero. -/
def mirror (m v : ℕ) (k : Fin u → ℕ) (s : MState w) : Address m u v → BitVec w
  | .inl j => s.reg j.val
  | .inr (.inl i) => BitVec.ofNat w (k i)
  | .inr (.inr j) => BitVec.ofInt w (s.output.getD j.val 0)

theorem initial (k : Fin u → ℕ) (m v w : ℕ) :
    mirror m v k (MState.init (w := w) (List.ofFn k)) = Census.data m v w k := by
  funext d; rcases d with i|i|i <;> simp [mirror,Census.data,MState.init,List.getD]

theorem setWord (k : Fin u → ℕ) (s : MState w) (v : ℕ) {r} (lt : r < m) (z : BitVec w) :
    mirror m v k (s.set r z) = Function.update (mirror m v k s) (.inl ⟨r,lt⟩) z := by
  funext d; rcases d with i|i|i <;> simp [mirror,MState.set,Function.update_apply,Fin.ext_iff]

theorem printWord (k : Fin u → ℕ) (s : MState w) (m : ℕ) (lt : s.nPrint < v)
    (len : s.output.length = s.nPrint) (z : BitVec w) :
    mirror m v k {s with output := s.output ++ [z.toInt]} =
      Function.update (mirror m v k s) (.inr (.inr ⟨s.nPrint,lt⟩)) z := by
  funext d; rcases d with i|i|i
  · rfl
  · rfl
  simp only [mirror,Function.update_apply,Sum.inr.injEq,Fin.ext_iff]
  rcases lt_trichotomy i.val s.nPrint with l|e|g
  · rw [if_neg l.ne]; simp [List.getD,List.getElem?_append_left (show i.val < s.output.length by omega)]
  · rw [if_pos e,e,←len]; simp [List.getD]
  · rw [if_neg g.ne']; simp [List.getD,List.getElem?_eq_none (show (s.output ++ [z.toInt]).length ≤ i.val by simp; omega),
      List.getElem?_eq_none (show s.output.length ≤ i.val by omega)]

structure Valid (k : Fin u → ℕ) (s : MState w) : Prop where
  input : s.input = (List.ofFn k).drop s.nRead
  output : s.output.length = s.nPrint

theorem Valid.next (valid : Valid k s) {z : MState w} (before : s.ip < code.length)
    (act : ramStep code m s = some z) : Valid k z ∧ s.nRead ≤ z.nRead ∧ s.nPrint ≤ z.nPrint := by
  have inp := valid.input; have out := valid.output
  rw [ramStep,List.getElem?_eq_getElem before] at act
  split at act <;> repeat' split at act
  all_goals cases act
  all_goals refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> simp [MState.set,MState.nextRAM,inp,out]
  all_goals first | (rename_i _ _ h; rw [←List.drop_drop,←inp,h]; rfl) | omega

theorem Valid.head (valid : Valid k s) {x : ℕ} {tail : List ℕ} (e : s.input = x :: tail) :
    ∃ lt : s.nRead < u, x = k ⟨s.nRead,lt⟩ := by
  have eq := valid.input.symm.trans e
  have lt : s.nRead < u := by have h := congrArg List.length eq; simp at h; omega
  have head := congrArg (fun l => l[0]?) eq
  simp [List.getElem?_drop,lt] at head
  exact ⟨lt,head.symm⟩

end PopRAM.Slow.CPU

set_option autoImplicit false
namespace PopRAM.Slow.CPU
variable {m u v w r : ℕ} {C : Type} {go : Machine C (Census.Card m u v w)}
    {goal : C → Multiset (Census.Card m u v w) → Prop}

/-- Continuation form of the simulation invariant. The time budget is debited at the
end of each successful instruction, not on the padding used by `runSteps`. -/
def Runs (go : Machine C (Census.Card m u v w)) (goal : C → Multiset (Census.Card m u v w) → Prop)
    (code : List Instr) (inject : CPUOf code m u v w → C) (r : ℕ) (input : Fin u → ℕ) (s : MState w) (b : ℕ) :=
  Wins go goal b (enter code inject s.ip) (store r s.nRead s.nPrint (mirror m v input s))

theorem inductionOn {code : List Instr} {input : Fin u → ℕ} {s : MState w} {k : ℕ}
    {inject : CPUOf code m u v w → C}
    (done : runSteps w code m (List.ofFn input) (tally s) = some s) (pr : s.nPrint ≤ v)
    (finish : Valid input s → Runs go goal code inject r input s k)
    (stepper : ∀ y z b, Valid input y → y.ip < code.length → ramStep code m y = some z → z.nPrint ≤ v →
      Runs go goal code inject r input z b → Runs go goal code inject r input y (b+(4*w+1))) :
    Runs go goal code inject r input (MState.init (List.ofFn input)) (k+tally s*(4*w+1)) := by
  let sim (s : MState w) : Prop := Valid input s ∧ ∀ b, s.nPrint ≤ v → Runs go goal code inject r input s b →
    Runs go goal code inject r input (MState.init (List.ofFn input)) (b+tally s*(4*w+1))
  have base : sim (MState.init (List.ofFn input)) := by
    refine ⟨⟨rfl,rfl⟩,?_⟩; intro b _ h; simpa [tally,MState.init] using h
  have step (y z) (ih : sim y) (lt : y.ip < code.length) (act : ramStep code m y = some z) : sim z := by
    obtain ⟨val,_,le⟩ := ih.1.next lt act
    refine ⟨val,?_⟩; intro b cap win
    have inductionStep := ih.2 _ (le.trans cap) (stepper y z b ih.1 lt act cap win)
    rw [active lt act,Nat.succ_mul]; convert inductionStep using 1; omega
  have endSim := execute_to done sim base step
  exact endSim.2 k pr (finish endSim.1)

end PopRAM.Slow.CPU

set_option autoImplicit false
namespace PopRAM.Slow.Emit
open Hand Layout Census
variable {m u v w k : ℕ} {C : Type} {go : Machine C (Card m u v w)} {hw : 0 < w}
    {goal : C → Multiset (Card m u v w) → Prop}

def give (j : Fin v) (d : C) : Card m u v w → Option (C × Card m u v w)
  | .spare => some (d,output j)
  | _ => none

structure Wiring (go : Machine C (Card m u v w)) (hw : 0 < w) where
  stop : C
  test : Fin v → ℕ → Part → C
  ready : Fin v → C
  decrement : ∀ j, Column.Wiring go (word hw) (Column.dec (.inr (.inr j))) (test j) w
  branch : ∀ j b, test j w (.first b) = if b then ready j else
    (CPU.index v (j.val+1)).elim stop (fun i => test i 0 (.first true))
  emit : ∀ j, go (ready j) = give j (test j 0 (.first true))
  frozen : ∀ x, go stop x = none

def stage (wire : Wiring go hw) (i : ℕ) :=
  (CPU.index v i).elim wire.stop (fun j => wire.test j 0 (.first true))

def extra (u : ℕ) (r : ℕ) (out : Multiset (Fin v)) : Multiset (Card m u v w) :=
  out.map output + pile 0 r none none

def resident (F : Address m u v → BitVec w) (r : ℕ) (out : Multiset (Fin v)) :=
  bank (memory F (-1)) + extra u r out

private theorem clean (r : ℕ) (out : Multiset (Fin v)) : Clean (extra (m := m) (w := w) u r out) := by
  intro z hz; rcases Multiset.mem_add.mp hz with e|e
  · obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp e; rfl
  · exact pile_clean _ _ _ _ z e

private theorem exchange (wire : Wiring go hw) (j : Fin v) (F : Address m u v → BitVec w)
    (r : ℕ) (out : Multiset (Fin v))
    (after : Wins go goal k (wire.test j 0 (.first true)) (resident F r (j ::ₘ out))) :
    Wins go goal (k+1) (wire.ready j) (resident F (r+1) out) := by
  simp only [resident,extra,pile,Multiset.replicate_succ,Multiset.map_cons,Multiset.cons_add,Multiset.add_cons] at after ⊢
  rw [Multiset.cons_swap (printer none),Multiset.cons_swap (reader none)] at after ⊢
  refine Wins.only ?_ ?_ after
  · rw [wire.emit]; rfl
  intro x _ e; rw [wire.emit] at e; cases x <;> first | rfl | contradiction

def addr (j : Fin v) : Address m u v := .inr (.inr j)

theorem drain (wire : Wiring go hw) (j : Fin v) (z : ℕ) (fit : z < 2^w) (F : Address m u v → BitVec w)
    (r : ℕ) (out : Multiset (Fin v))
    (later : Wins go goal k (stage wire (j.val+1)) (resident (Function.update F (addr j) (-1)) r
       (Multiset.replicate z j + out))) :
    Wins go goal (k+3*w+z*(3*w+1)) (wire.test j 0 (.first true))
      (resident (Function.update F (addr j) (BitVec.ofNat w z)) (r+z) out) := by
  induction z generalizing out with
  | zero =>
    simp only [zero_mul,Nat.add_zero,Multiset.replicate_zero,zero_add] at later ⊢
    let G := Function.update F (addr j) (BitVec.ofNat w 0)
    apply Column.execute (clean r out) G (words hw (-1)) _ _ (wire.decrement j) _ _ (Column.dec_ok (addr j) G)
    rw [wire.branch,Column.dec_flag hw]; simp [G,addr,words,stage,resident,Column.dec,Column.arith] at later ⊢; exact later
  | succ z ih =>
    let G := Function.update F (addr j) (BitVec.ofNat w (z+1))
    have visit := ih (by omega) (j ::ₘ out) (by simpa [Multiset.replicate_succ,Multiset.cons_add,Multiset.add_cons] using later)
    rw [show k+3*w+(z+1)*(3*w+1) = (k+3*w+z*(3*w+1)+1)+3*w by ring]
    apply Column.execute (clean (r+(z+1)) out) G (words hw (-1)) _ _ (wire.decrement j) _ _ (Column.dec_ok (addr j) G)
    rw [wire.branch,Column.dec_flag hw]
    have eq : G (addr j) = BitVec.ofNat w (z+1) := Function.update_self _ _ _
    rw [eq,Column.dec_word z fit]
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit,Nat.succ_pos,decide_true,if_true,G,addr,Column.dec,Column.arith,Function.update_idem]
    exact exchange wire j _ _ out visit

end PopRAM.Slow.Emit

set_option autoImplicit false
namespace PopRAM.Slow.Emit
open Hand Layout Census
variable {m u v w : ℕ} {C : Type} {go : Machine C (Card m u v w)} {hw : 0 < w}

def final (go : Machine C (Card m u v w)) (want : Fin v → ℕ) (d : C) (s : Multiset (Card m u v w)) :=
  (∀ x ∈ s,go d x = none) ∧ ∀ j, (s.filter (fun x => label x = some j)).card = want j

private theorem count (F : Address m u v → BitVec w) (r : ℕ) (out : Multiset (Fin v)) (j : Fin v) :
    ((resident F r out).filter (fun x => label x = some j)).card = out.count j := by
  have zero : (bank (I := Fin u) (O := Fin v) (memory F (-1))).filter (fun x => label x = some j) = 0 := by
    rw [Multiset.filter_eq_nil]; intro x hx; cases x <;> simp [bank,label] at hx ⊢
  have no : (pile (K := Keys (Address m u v) w) 0 r (none : Option (Fin u)) (none : Option (Fin v))).filter
      (fun x => label x = some j) = 0 := by
    rw [Multiset.filter_eq_nil]; intro x hx; cases x <;> simp [pile,label,Multiset.mem_replicate] at hx ⊢
  rw [resident,extra,Multiset.filter_add,Multiset.filter_add,zero,no,zero_add,add_zero,Multiset.filter_map,
    Multiset.card_map,Multiset.count_eq_card_filter_eq]
  simp [Function.comp_def,label,eq_comm]

private theorem space (s : Multiset (Fin v)) (want : Fin v → ℕ) (cap : ∀ j, s.count j ≤ want j) :
    s.card ≤ ∑ j, want j := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => cap j)
  rw [Multiset.sum_count_eq_card (by simp)] at h; exact h

theorem all (wire : Wiring go hw) (want : Fin v → ℕ) (fit : ∀ j, want j < 2^w)
    (i l : ℕ) (idx : i+l = v) (F : Address m u v → BitVec w) (r : ℕ) (out : Multiset (Fin v))
    (pre : ∀ j, out.count j = if j.val < i then want j else 0)
    (post : ∀ j, i ≤ j.val → F (addr j) = BitVec.ofNat w (want j))
    (cap : (∑ j, want j) ≤ r+out.card) :
    Wins go (final go want) (l*(3*w)+r*(3*w+1)) (stage wire i) (resident F r out) := by
  induction l generalizing i F r out with
  | zero =>
    have e : CPU.index v i = none := by simp [CPU.index,show ¬ i < v by omega]
    rw [stage,e]; apply Wins.done
    exact ⟨fun _ _ => wire.frozen _,fun j => by rw [count,pre,if_pos (by omega)]⟩
  | succ l ih =>
    let j : Fin v := ⟨i,by omega⟩
    have ej : j.val = i := rfl
    let more := Multiset.replicate (want j) j + out
    have add : more.card = want j + out.card := by simp [more]
    have next (b : Fin v) : more.count b = if b.val < j.val+1 then want b else 0 := by
      by_cases eq : b = j
      · subst b; simp [more,pre,ej]
      · have ne := mt Fin.ext eq
        simp [more,pre,Multiset.count_replicate,Multiset.mem_replicate,eq,Ne.symm eq,show b.val < j.val+1 ↔ b.val < i by omega]
    have le : want j ≤ r := by
      have h := space more want (fun b => by rw [next]; split <;> omega)
      omega
    let z := r-want j
    have split : r = z+want j := by unfold z; omega
    have suffix (b : Fin v) (h : j.val+1 ≤ b.val) :
        (Function.update F (addr j) (-1)) (addr b) = BitVec.ofNat w (want b) := by
      have ne : b ≠ j := by intro e; subst b; omega
      rw [Function.update_of_ne (by simp [addr,ne]),post b (by omega)]
    have later := ih (j.val+1) (by omega) _ z more next suffix (by omega)
    have step := drain wire j (want j) (fit j) F z out later
    rw [←post j (by omega),Function.update_eq_self,←split] at step
    have e : CPU.index v i = some j := by simp [CPU.index,j,show i<v by omega]
    rw [stage,e]; apply step.mono; rw [split]; exact le_of_eq (by ring)

end PopRAM.Slow.Emit

set_option autoImplicit false
namespace PopRAM.Slow
open Hand Layout Census Column

abbrev slots (m u v w : ℕ) := Fintype.card (Keys (Address m u v) w) + 2

inductive Control (L m u v w : ℕ) where
  | transfer (i : Fin u)
  | reserve (i : Fin (slots m u v w))
  | check (i : Fin (3*w)) (p : Part)
  | take
  | inc (j : Fin u) (i : Fin w) (p : Part)
  | compute (x : CPU L m u v w)
  | dec (j : Fin v) (i : Fin w) (p : Part)
  | pay (j : Fin v)
  | stop
  deriving Fintype, DecidableEq

noncomputable section
namespace Control
variable {m u v w : ℕ} (code : List Instr) (hw : 0 < w) (r : ℕ)

abbrev State (code : List Instr) (m u v w : ℕ) := Control code.length m u v w

def checkAt : ℕ → Part → State code m u v w :=
  place check (fun b => if b then take else compute (.fetch (CPU.pc code.length 0)))

def incAt (j : Fin u) : ℕ → Part → State code m u v w :=
  place (inc j) (fun _ => checkAt code 0 (.first true))

def enter (i : ℕ) : State code m u v w :=
  if h : i < slots m u v w then reserve ⟨i,h⟩ else checkAt code 0 (.first true)

def beginAt (j : Option (Fin u)) : State code m u v w := j.elim (enter code 0) transfer

def emission (i : ℕ) : State code m u v w :=
  (CPU.index v i).elim stop (fun j => dec j ⟨0,hw⟩ (.first true))

def decAt (j : Fin v) : ℕ → Part → State code m u v w :=
  place (dec j) (fun b => if b then pay j else emission code hw (j.val+1))

def stock (m u v w r : ℕ) : List (Card m u v w) :=
  kit (table m v w (fun _ : Fin u => 0) r) (CPU.index u 0) (CPU.index v 0)

theorem stockSize (m u v w r) : (stock m u v w r).length = slots m u v w := lengthKit ..

def go : Machine (State code m u v w) (Card m u v w)
  | .transfer i => fill (enter code 0) (.raw (some i))
  | .reserve i => fill (enter code (i.val+1)) ((stock m u v w r)[i.val]?.getD .spare)
  | .check i p => reply (counter hw) (Column.dec ()) (checkAt code) i.val p
  | .take => takeRaw (fun x => x.elim (checkAt code 0 (.first true)) (fun j => incAt code j 0 (.first false)))
  | .inc j i p => reply (word hw) (Column.inc (.inr (.inl j))) (incAt code j) i.val p
  | .compute x => CPU.cpu hw code compute (emission code hw 0) x
  | .dec j i p => reply (word hw) (Column.dec (.inr (.inr j))) (decAt code hw j) i.val p
  | .pay j => Emit.give j (decAt code hw j 0 (.first true))
  | .stop => fun _ => none

def plan (m u v : ℕ) : Plan (Fin u) (Fin v) (State code m u v w) (Card m u v w) :=
  ⟨beginAt code,raw,go code hw r,label⟩

theorem alloc : build (enter code) (stock m u v w r) (go code hw r) := by
  intro i x e
  have hi : i < slots m u v w := by rw [←stockSize m u v w r]; exact List.getElem?_eq_some_iff.mp e |>.choose
  rw [enter,dif_pos hi,go]; simp only [e,Option.getD_some]

def intake : Census.Wiring (go (m := m) (u := u) (v := v) code hw r) hw where
  test := checkAt code
  take := take
  inc := incAt code
  exit := CPU.enter code compute 0
  countdown := Column.setup _ _ _ _ _ (fun _ _ => rfl)
  branch := fun _ => place_stop _ _ _
  gather := rfl
  update := fun _ => Column.setup _ _ _ _ _ (fun _ _ => rfl)
  back := fun _ _ => place_stop _ _ _

def output : Emit.Wiring (go (m := m) (u := u) (v := v) code hw r) hw where
  stop := stop
  test := decAt code hw
  ready := pay
  decrement := fun _ => Column.setup _ _ _ _ _ (fun _ _ => rfl)
  branch := by
    intro j b; rw [decAt,place_stop]; simp only [emission]; split
    · rfl
    cases CPU.index v (j.val+1) <;> simp [decAt,place,hw]
  emit := fun _ => rfl
  frozen := fun _ => rfl

end Control
end
end PopRAM.Slow

set_option autoImplicit false
namespace PopRAM.Slow
variable {m u v w L : ℕ}

theorem workers : Fintype.card (Census.Card m u v w) ≤
    (u+1)+(1+(v+(2*((m+u+v)*w+3*w)+((u+1)+(v+1))))) := by
  let f : Option (Fin u) ⊕ Unit ⊕ Fin v ⊕ (Bool × Keys (Address m u v) w) ⊕ Option (Fin u) ⊕ Option (Fin v) → Census.Card m u v w :=
    Sum.elim Hand.raw (Sum.elim (fun _ => .spare) (Sum.elim Hand.output
      (Sum.elim (fun p => .cell p.2 p.1) (Sum.elim Hand.reader Hand.printer))))
  have surj : Function.Surjective f := by
    intro x; cases x with
    | raw i => exact ⟨.inl i,rfl⟩
    | spare => exact ⟨.inr (.inl ()),rfl⟩
    | output j => exact ⟨.inr (.inr (.inl j)),rfl⟩
    | cell i b => exact ⟨.inr (.inr (.inr (.inl (b,i)))),rfl⟩
    | reader i => exact ⟨.inr (.inr (.inr (.inr (.inl i)))),rfl⟩
    | printer j => exact ⟨.inr (.inr (.inr (.inr (.inr j)))),rfl⟩
  simpa only [Fintype.card_sum,Fintype.card_option,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
    Fintype.card_unit,Layout.keys,add_assoc] using Fintype.card_le_of_surjective f surj

theorem chip : Fintype.card (CPU L m u v w) ≤
    L+1+((L+1)*(w*(m+1))+(L+1)*((m+(u+v)+1)*(w*Fintype.card Part))) := by
  let f : Fin (L+1) ⊕ (Fin (L+1) × Fin w × Fin (m+1)) ⊕
      (Fin (L+1) × Option (Address m u v) × Fin w × Part) → CPU L m u v w :=
    Sum.elim CPU.fetch (Sum.elim (fun t => .indirect t.1 t.2.1 t.2.2) (fun t => .pass t.1 t.2.1 t.2.2.1 t.2.2.2))
  have surj : Function.Surjective f := by
    intro x; cases x with
    | fetch i => exact ⟨.inl i,rfl⟩
    | indirect i b a => exact ⟨.inr (.inl (i,b,a)),rfl⟩
    | pass i d b p => exact ⟨.inr (.inr (i,d,b,p)),rfl⟩
  simpa [Address] using Fintype.card_le_of_surjective f surj

theorem controller : Fintype.card (Control L m u v w) ≤
    u+(slots m u v w+(3*w*Fintype.card Part+(1+(u*(w*Fintype.card Part)+
      (Fintype.card (CPU L m u v w)+(v*(w*Fintype.card Part)+(v+1))))))) := by
  let f : Fin u ⊕ Fin (slots m u v w) ⊕ (Fin (3*w) × Part) ⊕ Unit ⊕ (Fin u × Fin w × Part) ⊕
      CPU L m u v w ⊕ (Fin v × Fin w × Part) ⊕ Fin v ⊕ Unit → Control L m u v w :=
    Sum.elim Control.transfer (Sum.elim Control.reserve (Sum.elim (fun t => .check t.1 t.2)
      (Sum.elim (fun _ => .take) (Sum.elim (fun t => .inc t.1 t.2.1 t.2.2)
        (Sum.elim Control.compute (Sum.elim (fun t => .dec t.1 t.2.1 t.2.2) (Sum.elim Control.pay (fun _ => .stop))))))))
  have surj : Function.Surjective f := by
    intro x; cases x with
    | transfer i => exact ⟨.inl i,rfl⟩
    | reserve i => exact ⟨.inr (.inl i),rfl⟩
    | check i p => exact ⟨.inr (.inr (.inl (i,p))),rfl⟩
    | take => exact ⟨.inr (.inr (.inr (.inl ()))),rfl⟩
    | inc i j p => exact ⟨.inr (.inr (.inr (.inr (.inl (i,j,p))))),rfl⟩
    | compute c => exact ⟨.inr (.inr (.inr (.inr (.inr (.inl c))))),rfl⟩
    | dec i j p => exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inl (i,j,p))))))),rfl⟩
    | pay i => exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl i))))))),rfl⟩
    | stop => exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ()))))))),rfl⟩
  simpa only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit]
    using Fintype.card_le_of_surjective f surj

end PopRAM.Slow

set_option autoImplicit false
namespace PopRAM.Slow.CPU
open Hand Layout
variable {m u v w k r : ℕ} {C : Type} {go : Machine C (Census.Card m u v w)}
    {goal : C → Multiset (Census.Card m u v w) → Prop} {code : List Instr} {hw : 0 < w}
    {inject : CPUOf code m u v w → C} {exit : C}
    {input : Fin u → ℕ} {s : MState w}

def reg {x : ℕ} (lt : x < m) : Address m u v := .inl ⟨x,lt⟩

theorem direct_eq {x : ℕ} (lt : x < m) : direct (u := u) (v := v) x = some (reg lt) := by
  simp [direct,index,lt,reg]

variable (wire : ImplementsCPU go hw code inject exit)
include wire

theorem runPass {i a b : ℕ} {I : Instr} (lt : i < code.length) (ins : code[i]? = some I)
    (F : Address m u v → BitVec w) (d : Option (Address m u v)) {op : Column (Address m u v)}
    (jobEq : job w I d = some op) {z : BitVec w} {carry : ℕ → Bool} (correct : Column.Correct op F z carry)
    (after : Wins go goal k (enter code inject (i+1)) (store r a b (Function.update F op.dst z))) :
    Wins go goal (k+3*w) (pipe code inject (pc code.length i) d 0 (.first op.start)) (store r a b F) := by
  have e : (pc code.length i).val = i := min_eq_right lt.le
  have circuit := loaded wire (pc code.length i) (by rw [e]; exact ins : code[(pc code.length i).val]? = some I) jobEq
  apply Column.execute (pile_clean 0 r (index u a) (index v b)) F (words hw (-1)) _ _ circuit _ _ correct
  rw [pipe,Column.place_stop,e]; exact after

theorem fixed {I : Instr} (lt : s.ip < code.length) (ins : code[s.ip]? = some I)
    (start : ∀ ip, ask hw code inject ip I = jump (pipe code inject ip none 0 (.first (carryIn I))))
    {op : Column (Address m u v)} (jobEq : job w I none = some op) (bit : op.start = carryIn I)
    {z : BitVec w} {carry : ℕ → Bool} (correct : Column.Correct op (mirror m v input s) z carry)
    {x : ℕ} (bound : x < m) (dest : op.dst = reg bound)
    (after : Runs go goal code inject r input (s.set x z).nextRAM k) :
    Runs go goal code inject r input s (k+(4*w+1)) := by
  let F := mirror m v input s
  have done : Wins go goal k (enter code inject (s.ip+1))
      (store r s.nRead s.nPrint (Function.update F op.dst z)) := by
    rw [dest]; unfold F; rw [reg,←setWord]; exact after
  have move := runPass wire lt ins F none jobEq correct done
  rw [bit] at move
  exact (Wins.jump (progress ..) ((dispatch wire lt ins).trans (start _)) move).mono (by omega)

theorem indirectCopy {I : Instr} (lt : s.ip < code.length) (ins : code[s.ip]? = some I)
    (start : ∀ ip, ask hw code inject ip I = jump (seek code inject ip 0 0))
    {b : ℕ} (hp : pointer I < m) (ok : addr m (s.reg (pointer I)) = some b)
    {x y : ℕ} (hx : x < m) (hy : y < m)
    (eq : job w I (direct b) = some (Column.copy (reg (u := u) (v := v) hx) (reg hy)))
    (after : Runs go goal code inject r input (s.set y (s.reg x)).nextRAM k) :
    Runs go goal code inject r input s (k+(4*w+1)) := by
  let F := mirror m v input s
  have e : (pc code.length s.ip).val = s.ip := min_eq_right lt.le
  have done : Wins go goal k (enter code inject (s.ip+1))
      (store r s.nRead s.nPrint (Function.update F (reg hy) (s.reg x))) := by
    unfold F; rw [reg,←setWord]; exact after
  have pass := runPass wire lt ins F _ eq (Column.copy_ok _ _ F) done
  have fetch := walk wire (pile_clean 0 r (index u s.nRead) (index v s.nPrint)) F (pc code.length s.ip)
    (by rw [e]; exact ins : code[(pc code.length s.ip).val]? = some I) (reg hp) (direct_eq hp) b _ ok pass
  exact (Wins.jump (progress ..) ((dispatch wire lt ins).trans (start _)) fetch).mono (by omega)

theorem branch {x z : ℕ} (lt : s.ip < code.length) (ins : code[s.ip]? = some (.jge x z)) (hx : x < m)
    (after : Runs go goal code inject r input {s with ip := if 0 ≤ (s.reg x).toInt then z else s.ip+1, nRAM := s.nRAM+1} k) : Runs go goal code inject r input s (k+(4*w+1)) := by
  have act := dispatch wire lt ins
  rw [ask,direct_eq hx] at act
  let F := mirror m v input s
  unfold Runs store
  apply Wins.mono (k := k+1) _ (by omega)
  apply Hand.read (pile_clean 0 r (index u s.nRead) (index v s.nPrint)) (memory F (-1)) _ _ act
  have h : memory F (-1) (word hw (reg hx) (w-1)) = (s.reg x).getLsbD (w-1) :=
    (words hw (-1)).read F (reg hx) _ (by omega)
  have e : (pc code.length s.ip).val = s.ip := min_eq_right lt.le
  have sign : (if (s.reg x).getLsbD (w-1) then s.ip+1 else z) =
      (if 0 ≤ (s.reg x).toInt then z else s.ip+1) := by
    rw [←BitVec.msb_eq_getLsbD_last]
    cases f : (s.reg x).msb with
    | true => rw [if_neg (BitVec.toInt_neg_of_msb_true f).not_ge]; rfl
    | false => simp [BitVec.toInt_eq_toNat_of_msb f]
  rw [h,e,sign]; exact after

end PopRAM.Slow.CPU

set_option autoImplicit false
namespace PopRAM.Slow.CPU
open Hand Layout
variable {m u v w r : ℕ} {C : Type} {go : Machine C (Census.Card m u v w)}
    {goal : C → Multiset (Census.Card m u v w) → Prop} {code : List Instr} {hw : 0 < w}
    {inject : CPUOf code m u v w → C} {exit : C} {input : Fin u → ℕ}

set_option maxHeartbeats 2000000 in
theorem instruction (wire : ImplementsCPU go hw code inject exit)
    (s t : MState w) (k : ℕ) (valid : Valid input s) (lt : s.ip < code.length)
    (act : ramStep code m s = some t) (pr : t.nPrint ≤ v)
    (after : Runs go goal code inject r input t k) : Runs go goal code inject r input s (k+(4*w+1)) := by
  let F := mirror m v input s
  rw [ramStep] at act
  cases ins : code[s.ip]? with
  | none => simp [List.getElem?_eq_getElem lt] at ins
  | some I =>
    rw [ins] at act
    cases I with
    | load c d =>
      by_cases hd : d < m
      · simp only [if_pos hd,Option.some.injEq] at act; subst t
        exact fixed wire lt ins (fun _ => rfl) (by simp [job,direct_eq hd]) rfl
          (Column.load_ok (BitVec.ofInt w c) (reg hd) F) hd rfl after
      · simp [hd] at act
    | add x y d =>
      by_cases h : readable m s x ∧ readable m s y ∧ d < m
      · simp only [if_pos h,Option.some.injEq] at act; subst t
        exact fixed wire lt ins (fun _ => rfl) (by simp [job,direct_eq h.1.1,direct_eq h.2.1.1,direct_eq h.2.2])
          rfl (Column.add_ok (reg h.1.1) (reg h.2.1.1) (reg h.2.2) F) h.2.2 rfl after
      · simp [h] at act
    | sub x y d =>
      by_cases h : readable m s x ∧ readable m s y ∧ d < m
      · simp only [if_pos h,Option.some.injEq] at act; subst t
        exact fixed wire lt ins (fun _ => rfl) (by simp [job,direct_eq h.1.1,direct_eq h.2.1.1,direct_eq h.2.2])
          rfl (Column.sub_ok (reg h.1.1) (reg h.2.1.1) (reg h.2.2) F) h.2.2 rfl after
      · simp [h] at act
    | copyInd x d =>
      by_cases h : readable m s x ∧ d < m
      · cases e : addr m (s.reg x) with
        | none => simp [h,e] at act
        | some b =>
          by_cases mem : b ∈ s.written
          · simp [h,e,mem] at act; subst t
            exact indirectCopy wire lt ins (fun _ => rfl) h.1.1 e (ptr e).2 h.2
              (by simp [job,direct_eq (ptr e).2,direct_eq h.2]) after
          · simp [h,e,mem] at act
      · simp [h] at act
    | storeInd x y =>
      by_cases h : readable m s x ∧ readable m s y
      · cases e : addr m (s.reg y) with
        | none => simp [h,e] at act
        | some b =>
          simp [h,e] at act; subst t
          exact indirectCopy wire lt ins (fun _ => rfl) h.2.1 e h.1.1 (ptr e).2
            (by simp [job,direct_eq (ptr e).2,direct_eq h.1.1]) after
      · simp [h] at act
    | jge x z =>
      by_cases h : readable m s x
      · simp only [if_pos h,Option.some.injEq] at act; subst t
        exact branch wire lt ins h.1 after
      · simp [h] at act
    | read d =>
      by_cases hd : d < m
      · cases e : s.input with
        | nil => simp [hd,e] at act
        | cons x tail =>
          simp [hd,e] at act; subst t
          obtain ⟨i,rfl⟩ := valid.head e
          let a : Address m u v := .inr (.inl ⟨s.nRead,i⟩)
          have done : Wins go goal k (enter code inject (s.ip+1))
              (store r (s.nRead+1) s.nPrint (Function.update F (reg hd) (F a))) := by
            unfold F; rw [reg,←setWord]; exact after
          have pass := runPass wire lt ins F (some a) (by simp [job,direct_eq hd])
            (Column.copy_ok a (reg hd) F) done
          exact (advanceR F _ _ i _ ((dispatch wire lt ins).trans rfl) pass).mono (by omega)
      · simp [hd] at act
    | print x =>
      by_cases h : readable m s x
      · simp only [if_pos h,Option.some.injEq] at act; subst t
        have i : s.nPrint < v := pr
        let a : Address m u v := .inr (.inr ⟨s.nPrint,i⟩)
        have done : Wins go goal k (enter code inject (s.ip+1))
            (store r s.nRead (s.nPrint+1) (Function.update F a (s.reg x))) := by
          unfold F a; rw [←printWord input s m i valid.output]; exact after
        have pass := runPass wire lt ins F (some a) (by simp [job,direct_eq h.1])
          (Column.copy_ok (reg h.1) a F) done
        exact (advanceP F _ _ i _ ((dispatch wire lt ins).trans rfl) pass).mono (by omega)
      · simp [h] at act

end PopRAM.Slow.CPU

set_option autoImplicit false
namespace PopRAM.Slow
open Hand Layout Census

theorem sumBound {v w : ℕ} (k : Fin v → ℕ) (bound : ∀ i, k i < 2^(w-1)) :
    (∑ i, k i) ≤ v*2^(w-1) := by
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (bound i).le)

namespace Control
variable {m u v w n r : ℕ} {code : List Instr} {input : Fin u → ℕ}

private theorem halt (hw : 0 < w) (want : Fin v → ℕ) (s : MState w)
    (stopped : code.length ≤ s.ip) (reads : s.nRead = u) (prints : s.nPrint = v)
    (valid : CPU.Valid input s) (range : ∀ x ∈ s.output, 0 ≤ x ∧ x < 2^(w-1))
    (correct : ∀ j, want j = (s.output.getD j.val 0).toNat) (space : v*2^(w-1) ≤ r) :
    CPU.Runs (go (m := m) code hw r) (Emit.final (go code hw r) want) code compute r input s
      (v*(3*w)+r*(3*w+1)+1) := by
  have bounds (j : Fin v) : 0 ≤ s.output.getD j.val 0 ∧ s.output.getD j.val 0 < 2^(w-1) := by
    have lt : j.val < s.output.length := by rw [valid.output,prints]; exact j.isLt
    apply range; simp [List.getD,lt]
  have small (j) : want j < 2^(w-1) := by
    rw [correct]; have h := bounds j
    have e : (2:ℤ)^(w-1) = ((2^(w-1) : ℕ) : ℤ) := by norm_cast
    omega
  have fit (j) := (small j).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le w 1))
  let F := CPU.mirror m v input s
  have out (j : Fin v) (_ : 0 ≤ j.val) : F (Emit.addr j) = BitVec.ofNat w (want j) := by
    rw [correct]; simp only [F,CPU.mirror,Emit.addr]
    rw [←BitVec.ofInt_natCast,Int.toNat_of_nonneg (bounds j).1]
  have result := Emit.all (output (m := m) (u := u) code hw r) want fit 0 v (by omega) F r 0
    (by simp) out (by simpa using (sumBound want small).trans space)
  have start : Emit.stage (output (m := m) (u := u) (v := v) code hw r) 0 = emission code hw 0 := by
    unfold Emit.stage emission; cases CPU.index v 0 <;> simp [output,decAt,Column.place,hw]
  rw [start] at result
  have e : (CPU.pc code.length s.ip).val = code.length := min_eq_left stopped
  unfold CPU.Runs
  apply Wins.jump (CPU.progress ..) (d := emission code hw 0)
  · rw [CPU.enter,go,CPU.cpu]; simp [e]
  rw [reads,prints]; simpa [CPU.store,CPU.index,Emit.resident,Emit.extra,F] using result

theorem computeAll (hw : 0 < w) (want : Fin v → ℕ) (s : MState w)
    (run : runSteps w code m (List.ofFn input) (tally s) = some s)
    (stopped : code.length ≤ s.ip) (reads : s.nRead = u) (prints : s.nPrint = v)
    (range : ∀ x ∈ s.output, 0 ≤ x ∧ x < 2^(w-1))
    (correct : ∀ j, want j = (s.output.getD j.val 0).toNat) (space : v*2^(w-1) ≤ r) :
    Wins (go code hw r) (Emit.final (go code hw r) want)
      (v*(3*w)+r*(3*w+1)+1+tally s*(4*w+1)) (CPU.enter code compute 0)
      (bank (memory (data m v w input) (-1)) + pile 0 r (CPU.index u 0) (CPU.index v 0)) := by
  have wire : CPU.ImplementsCPU (go (m := m) (u := u) (v := v) code hw r) hw code compute (emission code hw 0) := fun _ => rfl
  have sim := CPU.inductionOn run prints.le
    (fun val => halt (m := m) hw want s stopped reads prints val range correct space) (CPU.instruction wire)
  unfold CPU.Runs at sim; rw [CPU.initial] at sim; exact sim

theorem boot (hw : 0 < w) (lab : Fin n → Option (Fin u)) (a : Fin n)
    (h : HasCounts lab input) (space : slots m u v w+1+(∑ i, input i) ≤ n)
    (size : n-1-slots m u v w = r) (fit : n < 2^(3*w))
    (want : Fin v → ℕ) (k : ℕ)
    (after : Wins (go code hw r) (Emit.final (go code hw r) want) k (CPU.enter code compute 0)
      (bank (memory (data m v w input) (-1)) + pile 0 r (CPU.index u 0) (CPU.index v 0))) :
    let p := plan code hw r m u v
    Wins p.go (p.Target want) (k+9*w+r*(12*w+1)+slots m u v w+1) (p.birth (lab a)) (bench a (p.raw ∘ lab)) := by
  obtain ⟨s,e,card,count⟩ := divide lab input h _ space
  have er := card.trans size
  have census := Census.run (intake code hw r) input r _ _ after s 0 (fun _ => 0) (by omega) (by omega)
    (fun i => by simpa using count i)
  rw [er] at census
  have done : Wins (go (m := m) code hw r) (Emit.final (go code hw r) want) (k+9*w+r*(12*w+1))
      (enter code (stock m u v w r).length) ((stock m u v w r : Multiset (Card m u v w)) + s.map raw) := by
    rw [stockSize,enter,dif_neg (by omega),stock,kitInit]; exact census
  have init := Hand.reserve _ _ _ (alloc code hw r) done
  rw [stockSize] at init
  exact labelTransfer (beginAt code) (fun _ => rfl) lab a _ s e init

end Control
end PopRAM.Slow

set_option autoImplicit false
namespace PopRAM.Slow
open Census

/-- Number of possible local states; keep the finite flag alphabet symbolic. -/
def factor (L : ℕ) := 32 + 5 * Fintype.card Part + (L+1)*(2 + Fintype.card Part)

theorem states {m u v w n L : ℕ} (code : List Instr) (hw : 0 < w) (r : ℕ)
    (len : code.length ≤ L) (log : Nat.log 2 n + 1 ≤ 3*w) :
    Fintype.card ((Control.plan code hw r m u v).protocol n).Q ≤ factor L * (m+u+v+4) * w^2 := by
  let p := Fintype.card Part
  let T := (m+u+v+4)*w
  have mem : (m+u+v)*w+3*w+2 ≤ T+1 := by unfold T; nlinarith
  have wt : w ≤ T := Nat.le_mul_of_pos_left _ (by omega)
  have uv : m+u+v+4 ≤ T := Nat.le_mul_of_pos_right _ hw
  have part : 3*w*p+u*(w*p)+v*(w*p) ≤ 5*p*T := by
    have h : (3+u+v)*w ≤ T := Nat.mul_le_mul_right w (by omega)
    nlinarith [Nat.mul_le_mul_right p h]
  have tick : (u+1)*(2*(Nat.log 2 n+1)+1) ≤ 7*T := by
    calc
      _ ≤ (m+u+v+4)*(7*w) := by gcongr <;> omega
      _ = _ := by unfold T; ring
  have a : w*(m+1) ≤ T := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right w (by omega)
  have b : (m+(u+v)+1)*(w*p) ≤ T*p := by rw [←mul_assoc]; exact Nat.mul_le_mul_right p (Nat.mul_le_mul_right w (by omega))
  have core : Fintype.card (CPU code.length m u v w) ≤ (L+1)*(2+p)*T := by
    apply chip.trans
    calc
      _ ≤ (L+1)*T + ((L+1)*T+(L+1)*(T*p)) := by
        apply Nat.add_le_add ((Nat.succ_le_succ len).trans (Nat.le_mul_of_pos_right _ (by omega)))
        exact Nat.add_le_add (Nat.mul_le_mul (by omega) a) (Nat.mul_le_mul (by omega) b)
      _ = _ := by ring
  have control := controller (L := code.length) (m := m) (u := u) (v := v) (w := w)
  rw [slots,Layout.keys] at control
  have worker := workers (m := m) (u := u) (v := v) (w := w)
  apply (Plan.card _ _).trans
  calc
    _ ≤ 32*T+5*p*T+(L+1)*(2+p)*T := by unfold Control.State; unfold p at *; omega
    _ = factor L * (m+u+v+4)*w := by unfold factor p T; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)

/-- Sum the costs in units of productive ordered interactions. -/
theorem budget {n v w r t B K D : ℕ} (hw : 0 < w) (hn : 2 ≤ n) (rle : r ≤ n) (ble : B ≤ n)
    (vle : v ≤ n) (tle : t ≤ D*n) (large : 40+5*D ≤ K) :
    n*n*((v*(3*w)+r*(3*w+1)+1+t*(4*w+1)+9*w+r*(12*w+1)+B+1)+n) ≤ K*n*(n^2*w) := by
  have bound : v*(3*w)+r*(3*w+1)+1+t*(4*w+1)+9*w+r*(12*w+1)+B+1+n ≤ K*n*w := by
    calc
      _ ≤ n*(3*w)+n*(4*w)+n*w+D*n*(5*w)+9*(n*w)+n*(13*w)+n*w+n*w+n*w := by
        have nw := Nat.le_mul_of_pos_right n hw
        have wn := Nat.le_mul_of_pos_left w (show 0<n by omega)
        gcongr <;> omega
      _ ≤ (40+5*D)*n*w := by nlinarith
      _ ≤ _ := by gcongr
  exact (Nat.mul_le_mul_left (n*n) bound).trans_eq (by ring)

end PopRAM.Slow

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
namespace PopRAM.Slow

theorem finish (P : PProgram) (C : ℕ) (hC : 2 ≤ C) : ∃ K w₀ : ℕ, ∀ w ≥ w₀,
    ∃ Sim : SimProtocol (P.TR w) (P.TP w),
      Fintype.card Sim.Q ≤ K * P.rho' w * w ^ 2 ∧
      ∀ k ∈ P.adm w, ∀ lab : Fin (P.nPop C w) → Option (Fin (P.TR w)), HasCounts lab k →
        sched (P.nPop C w) {ω | hit Sim.δ (Sim.init lab) (Sim.Correct (P.out w k)) ω = ⊤} = 0 ∧
        ∫⁻ ω, (hit Sim.δ (Sim.init lab) (Sim.Correct (P.out w k)) ω : ℝ≥0∞) ∂(sched (P.nPop C w))
          ≤ ((K * P.nPop C w * (P.nPop C w ^ 2 * w) : ℕ) : ℝ≥0∞) := by
  obtain ⟨L,len⟩ := P.code_len
  obtain ⟨D,w₀,h⟩ := resources P hC
  obtain ⟨w₁,good⟩ := P.good
  let K := factor L + (40+5*D)
  refine ⟨K,max w₀ w₁,?_⟩
  intro w hw
  obtain ⟨room,ram⟩ := h w (by omega)
  have pos : 0 < w := by have := room.width; omega
  let n := P.nPop C w
  let B := slots (P.rho w) (P.TR w) (P.TP w) w
  let r := n-1-B
  let plan := Control.plan (P.code w) pos r (P.rho w) (P.TR w) (P.TP w)
  have cap : B+1+P.TR w*2^(w-1)+P.TP w*2^(w-1) ≤ n := room.memory
  have bound : P.TP w*2^(w-1) ≤ r := by unfold r; omega
  refine ⟨plan.protocol n,?_,?_⟩
  · apply (states _ pos r (len w) room.log).trans
    unfold K PProgram.rho'; gcongr; omega
  intro input admissible lab counts
  obtain ⟨s,done⟩ := complete P input (good w (by omega) input admissible input le_rfl)
  have execution := Control.computeAll pos (P.out w input) s done.enter done.stopped done.reads done.prints
    done.range done.out bound
  have space : B+1+(∑ i, input i) ≤ n := by
    have small := sumBound input (P.adm_lt w input admissible); omega
  have full := plan.time room.many lab (P.out w input) _
    (fun a => Control.boot pos lab a counts space rfl room.fits _ _ execution)
  refine ⟨full.1,full.2.trans ?_⟩
  have vle : P.TP w ≤ n := (Nat.le_mul_of_pos_right _ (by positivity : 0 < (2:ℕ)^(w-1))).trans (by omega)
  have cost := budget pos room.many (show r ≤ n by unfold r; omega) (show B ≤ n by omega) vle
    (done.time.trans ram) (show 40+5*D ≤ K by unfold K; omega)
  exact_mod_cast cost

end PopRAM.Slow

set_option autoImplicit false
namespace PopRAM.Slow
namespace Plan
variable {u v n : ℕ} {C R : Type} [Fintype C] [DecidableEq C] [Fintype R] [DecidableEq R]
    (p : Plan (Fin u) (Fin v) C R)

theorem certificate (hn : 2 ≤ n) (lab : Fin n → Option (Fin u)) (goal : Fin v → ℕ) (k : ℕ)
    (ok : ∀ a, Wins p.go (p.Target goal) k (p.birth (lab a)) (bench a (p.raw ∘ lab))) :
    let sim := p.protocol n
    Work sim.δ (sim.Correct goal) (k+n) (sim.init lab) := by
  let sim := p.protocol n
  have start : sim.init lab = fun i => p.ticket n (lab i) 1 := by
    funext i; unfold SimProtocol.init; cases lab i <;> rfl
  have w : Work sim.δ (sim.Correct goal) (k+n) (sim.init lab) := by
    rw [start]; apply (p.elect lab).start hn k; intro a
    have e : (fun i => p.ticket n (lab i) (if i = a then n else 0)) = showAt ctrl worker a (p.birth (lab a)) (p.raw ∘ lab) := by
      funext i; by_cases h : i = a <;> simp [ticket,h,showAt,show n ≠ 0 by omega]
    rw [e]; exact (ok a).realize (p.implements n) a (p.ready goal a) _ rfl
  exact w
end Plan

theorem reserve (P : PProgram) : Coding.Reserve P := by
  intro C hC
  obtain ⟨L,len⟩ := P.code_len
  obtain ⟨D,w₀,h⟩ := resources P hC
  obtain ⟨w₁,good⟩ := P.good
  let K := factor L + (40+5*D)
  refine ⟨K,max K (max w₀ w₁),?_⟩
  intro w hw
  obtain ⟨room,ram⟩ := h w (by omega)
  have pos : 0 < w := by have := room.width; omega
  let n := P.nPop C w
  let B := slots (P.rho w) (P.TR w) (P.TP w) w
  let r := n-1-B
  let plan := Control.plan (P.code w) pos r (P.rho w) (P.TR w) (P.TP w)
  have cap : B+1+P.TR w*2^(w-1)+P.TP w*2^(w-1) ≤ n := room.memory
  have bound : P.TP w*2^(w-1) ≤ r := by unfold r; omega
  refine ⟨plan.protocol n,?_,?_⟩
  · apply (states _ pos r (len w) room.log).trans
    unfold K PProgram.rho'; gcongr; omega
  intro input admissible lab counts
  obtain ⟨s,done⟩ := complete P input (good w (by omega) input admissible input le_rfl)
  have execution := Control.computeAll pos (P.out w input) s done.enter done.stopped done.reads done.prints
    done.range done.out bound
  have space : B+1+(∑ i, input i) ≤ n := by
    have small := sumBound input (P.adm_lt w input admissible); omega
  have full := plan.certificate room.many lab (P.out w input) _
    (fun a => Control.boot pos lab a counts space rfl room.fits _ _ execution)
  have vle : P.TP w ≤ n := (Nat.le_mul_of_pos_right _ (by positivity : 0 < (2:ℕ)^(w-1))).trans (by omega)
  have cost := budget pos room.many (show r ≤ n by unfold r; omega) (show B ≤ n by omega) vle
    (done.time.trans ram) (show 40+5*D ≤ K by unfold K; omega)
  have power : w ≤ n := by
    have h := room.tokens
    have t : w ≤ P.rho' w * w := Nat.le_mul_of_pos_left _ (by unfold PProgram.rho'; omega)
    unfold n; omega
  have kn : K ≤ n := by omega
  have hn : 2 ≤ n := room.many
  apply full.weaken
  apply le_trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < n*n))
  apply cost.trans
  calc
    _ ≤ n*n*(n^2*n) := by gcongr
    _ = n^5 := by ring
    _ ≤ n^8 := Nat.pow_le_pow_right (by omega) (by omega)

end PopRAM.Slow

set_option autoImplicit false
namespace PopRAM.Release.Bus
open Wire
variable {Q C R : Type} (b : Bus Q C R) {n : ℕ}

def start (leader relay : Bool) (x : Q) : Frame Q C R :=
  ⟨leader,relay,0,⟨0,x⟩,if relay then some b.first else none,none⟩

def startAll (a : Fin n) (A : Finset (Fin n)) (init : Fin n → Q) :=
  fun i => b.start (decide (i=a)) (decide (i ∈ A)) (init i)

theorem secure {a : Fin n} {A : Finset (Fin n)} (mem : a ∈ A) (other : ∃ i, a ≠ i ∧ i ∈ A) (init : Fin n → Q) :
    b.Secure a init (b.startAll a A init) := by
  refine ⟨⟨_,Wire.beginAt b.wire a init _ (fun _ => rfl) ?_⟩,?_,?_,?_,fun _ => le_rfl,Nat.zero_le _,?_⟩
  · intro i; by_cases h : i ∈ A <;> simp [startAll,start,wire,h]
  · simp [startAll,start]
  · simp [startAll,start,mem]
  · simpa [startAll,start] using other
  simp [Sync,startAll,start,b.pos]

theorem solved {a : Fin n} {init : Fin n → Q} {z : Fin n → Frame Q C R}
    (h : b.Secure a init z) (done : ∀ i, b.paid (z i)) :
    (∀ p : Pair n, b.act (z p.1.1) (z p.1.2) = some (z p.1.1,z p.1.2)) ∧
    ∃ w, w 0 = b.first ∧ b.toEngine.script.Replay w 0 b.last init (fun i => (z i).cell.body) :=
  ⟨h.valid.rest done,h.history.result fun i => (done i).1⟩

end PopRAM.Release.Bus

set_option autoImplicit false
namespace PopRAM.Toss.App
open Ballot Meter
variable {n D R : ℕ} {I A : Type} (m : App I A)

/-- Retrospectively fill unopened seats with their eventual initial states.
Only interactions whose endpoints had already opened need to be replayed. -/
def fill (q : Bool) : Desk D R I A → A
  | .inl x => x
  | .inr (i,_) => m.start i q

def validFlag (q : Bool) : Desk D R I A → Prop
  | .inl x => m.lead x = q
  | .inr _ => True

theorem filling (q : Bool) (x y : Desk D R I A) (coin : Bool)
    (endp : m.validFlag q (m.update coin x y)) :
    m.validFlag q x ∧ m.fill q (m.update coin x y) = m.fill q x := by
  rcases x with x|⟨i,t⟩
  · exact ⟨endp,rfl⟩
  unfold update at endp ⊢
  cases e : goSeat coin (Sum.inr t) (m.view y) <;> simp [place,fill,validFlag,e,m.marks] at endp ⊢
  rw [endp]

def fullFlags (z : Fin n → Desk D R I A) (q : Fin n → Bool) := ∀ i, m.validFlag (q i) (z i)

def filled (z : Fin n → Desk D R I A) (q : Fin n → Bool) := fun i => m.fill (q i) (z i)

theorem back (z : Fin n → Desk D R I A) (q : Fin n → Bool) (p : Pair n)
    (endp : m.fullFlags (step m.actPair z p) q) : m.fullFlags z q ∧
    Reachable m.act (m.filled z q) (m.filled (step m.actPair z p) q) := by
  have hx := endp p.1.1; have hy := endp p.1.2
  simp only [step,if_pos rfl,if_neg p.property.symm] at hx hy
  by_cases both : ∃ x y, z p.1.1 = Sum.inl x ∧ z p.1.2 = Sum.inl y
  · obtain ⟨x,y,h,k⟩ := both
    simp [h,k,actPair,validFlag,m.keeps] at hx hy
    constructor
    · intro i; by_cases e : i = p.1.1
      · subst i; rw [h]; exact hx
      by_cases f : i = p.1.2
      · subst i; rw [k]; exact hy
      simpa [step,e,f] using endp i
    apply Relation.ReflTransGen.single; refine ⟨p,?_⟩
    funext i; simp only [step,filled,h,k,actPair,fill]; split_ifs <;> rfl
  have pair : m.actPair (z p.1.1) (z p.1.2) =
      (m.update true (z p.1.1) (z p.1.2),m.update false (z p.1.2) (z p.1.1)) := by
    cases l : z p.1.1 <;> cases r : z p.1.2 <;> first | rfl | exact (both ⟨_,_,l,r⟩).elim
  rw [pair] at hx hy
  have l := m.filling _ _ _ true hx; have r := m.filling _ _ _ false hy
  have site (i) : m.validFlag (q i) (z i) ∧ m.filled (step m.actPair z p) q i = m.filled z q i := by
    simp only [filled,step,pair]; split_ifs <;> subst_vars
    · exact l
    · exact r
    exact ⟨by simpa [step, *] using endp i,rfl⟩
  refine ⟨fun i => (site i).1,?_⟩
  rw [show m.filled (step m.actPair z p) q = m.filled z q from funext fun i => (site i).2]
  exact .refl

end PopRAM.Toss.App

set_option autoImplicit false
namespace PopRAM.Toss.App
open Ballot Meter
variable {n D R : ℕ} {I A : Type} (m : App I A) {lab : Fin n → I} {can : I → Bool}

theorem retrospective {z y : Fin n → Desk D R I A} {q : Fin n → Bool}
    (path : Reachable m.actPair z y) (ok : m.fullFlags y q) : Reachable m.act (m.filled z q) (m.filled y q) := by
  induction path with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨p,rfl⟩ := e; have prev := m.back _ _ p ok; exact (ih prev.1).trans prev.2

theorem realize {Q : Type} {δ : Q → Q → Q × Q} {x y : Fin n → Q} (hn : 2 ≤ n) (path : Reachable δ x y) :
    ∃ ω t, run δ x ω t = y := by
  induction path with
  | refl => exact ⟨fun _ => ⟨(⟨0,by omega⟩,⟨1,by omega⟩),by simp [Fin.ext_iff]⟩,0,rfl⟩
  | tail _ e ih =>
    obtain ⟨p,rfl⟩ := e; obtain ⟨ω,t,rfl⟩ := ih
    let ν := Function.update ω t p
    have same (j) (le : j ≤ t) : run δ x ν j = run δ x ω j := by
      induction j with
      | zero => rfl
      | succ j ih => rw [run,run,ih (by omega),show ν j = ω j from Function.update_of_ne (by omega) _ _]
    exact ⟨ν,t+1,by rw [run,same t le_rfl,show ν t = p from Function.update_self ..]⟩

theorem startFilled (hd : 0 < D) (R) (lab : Fin n → I) (can : I → Bool) (q : Fin n → Bool) :
    m.filled (m.setup D R lab can) q = fun i => m.start (lab i) (q i) := by
  funext i; simp [filled,setup,seats,place,encode,seed,hd,fill]

theorem launched (hd : 0 < D) (hn : 2 ≤ n) (someBlank : ∃ i, can (lab i) = true) {x : Fin n → A}
    (path : Reachable m.actPair (m.setup D R lab can) (Sum.inl ∘ x)) :
    (∃ a, m.lead (x a) = true ∧ can (lab a) = true) ∧ Reachable m.act (fun i => m.start (lab i) (m.lead (x i))) x := by
  constructor
  · obtain ⟨ω,t,e⟩ := realize hn path
    obtain ⟨i,l,y⟩ := always hd R (elig := can ∘ lab) someBlank ω t
    rw [←m.projection D R lab can ω t,e] at l; exact ⟨i,l,y⟩
  have h := m.retrospective (q := m.lead ∘ x) path (fun _ => rfl)
  rw [m.startFilled hd] at h; exact h

end PopRAM.Toss.App

set_option autoImplicit false
namespace PopRAM.Boot
open Release Toss

/-- A controller allocates one bit on each successful request to a blank.
There are no pending writes to memory when its release clock starts. -/
structure Factory (u v : ℕ) (Q C R : Type) where
  bus : Bus Q C R
  width : ℕ
  slots : ℕ
  first : Q
  raw : Option (Fin u) → Q
  memory : ℕ → Q
  report : Q → Option (Fin v)
  idle : ∀ i j x y, bus.act (bus.start false i x) (bus.start false j y) =
    some (bus.start false i x,bus.start false j y)

inductive Stage (Q C R : Type) where
  | load (k : ℕ)
  | work (site : Frame Q C R)
  | broken

structure Place (u : ℕ) (Q C R : Type) where
  label : Option (Fin u)
  boss : Bool
  stage : Stage Q C R

namespace Factory
variable {u v n : ℕ} {Q C R : Type} (f : Factory u v Q C R)

def put (x : Place u Q C R) (s : Stage Q C R) := { x with stage := s }

def hired (k : ℕ) : Stage Q C R := .work (f.bus.start false false (f.memory k))

def new (i : Option (Fin u)) : Stage Q C R := .work (f.bus.start false i.isNone (f.raw i))

def entry (i : Option (Fin u)) (b : Bool) (k : ℕ) : Place u Q C R := ⟨i,b,if b then .load k else f.new i⟩

def offer (k : ℕ) (y : Stage Q C R) : Stage Q C R × Stage Q C R :=
  if k < f.width then (.load (k+1),y) else
  if k < f.width+f.slots then
    match y with
    | .work t => if t.relay ∧ t.fine = 0 ∧ t.cell.epoch = 0 then (.load (k+1),f.hired (k-f.width)) else (.load k,y)
    | _ => (.load k,y)
  else (.work (f.bus.start true true f.first),y)

def partner (s : Stage Q C R) : Stage Q C R :=
  match s with
  | .load k => if k < f.width then .load (k+1) else s
  | _ => s

def deal : Stage Q C R → Stage Q C R → Stage Q C R × Stage Q C R
  | .broken,y => (.broken,y)
  | x,.broken => (x,.broken)
  | .load i,.load j =>
    if i < f.width ∧ j < f.width then (.load (i+1),.load (j+1)) else (.broken,.broken)
  | .load k,.work t => f.offer k (.work t)
  | .work t,.load k => (.work t,f.partner (.load k))
  | .work x,.work y =>
    match f.bus.act x y with
    | some (a,b) => (.work a,.work b)
    | none => (.broken,.broken)

def clash : Stage Q C R → Stage Q C R → Stage Q C R × Stage Q C R
  | .load i,.load j => if i < f.width ∧ j < f.width then (.load (i+1),.load (j+1)) else (.broken,.broken)
  | _,_ => (.broken,.broken)

def act (x y : Place u Q C R) : Place u Q C R × Place u Q C R :=
  let s := if x.boss && y.boss then f.clash x.stage y.stage else f.deal x.stage y.stage
  (put x s.1,put y s.2)

def app : App (Option (Fin u)) (Place u Q C R) where
  start i b := f.entry i b 0
  lead := Place.boss
  act := f.act
  marks _ _ := rfl
  keeps _ _ := ⟨rfl,rfl⟩

def grace : f.app.Grace f.width where
  wait := f.entry
  zero _ _ := rfl
  go := by
    intro i j b c r s a z
    cases b <;> cases c <;> simp [app,act,clash,entry,deal,new,offer,partner,put,a,z,f.idle]

end Factory
end PopRAM.Boot

set_option autoImplicit false
namespace PopRAM.Boot.Factory
open Toss Release Coding
variable {u v n : ℕ} {Q C R : Type} (f : Factory u v Q C R)

abbrev Site (f : Factory u v Q C R) := App.Desk f.width f.width (Option (Fin u)) (Place u Q C R)

def label : f.Site → Option (Fin u)
  | .inl x => x.label
  | .inr (i,_) => i

def out : f.Site → Option (Fin v)
  | .inl ⟨_,_,.work x⟩ => f.report x.cell.body
  | _ => none

def start (i : Option (Fin u)) : f.Site := f.app.place i (Ballot.encode f.width f.width Meter.seed (Ballot.beginVote i.isNone))

theorem origin (i) (q : Ballot.Seat f.width f.width) : f.label (f.app.place i q) = i := by
  cases q <;> rfl

theorem same (coin) (x y : f.Site) : f.label (f.app.update coin x y) = f.label x := by
  rcases x with x|⟨i,q⟩
  · rfl
  exact f.origin _ _

def design : Design u v f.Site where
  start := f.start
  label := f.label
  act := f.app.actPair
  out := f.out
  init _ := f.origin _ _
  carry := by
    intro x y; cases x <;> cases y
    · exact ⟨rfl,rfl⟩
    all_goals simp only [App.actPair,f.same,eq_self_iff_true,and_self]

def post (goal : Fin v → ℕ) (x : Fin n → Place u Q C R) := Silent f.act x ∧
  ∀ j, (Finset.univ.filter fun i => f.out (Sum.inl (x i)) = some j).card = goal j

theorem correct {goal : Fin v → ℕ} {x : Fin n → Place u Q C R} (ok : f.post goal x) :
    Sum.inl ∘ x ∈ f.design.correct goal := by
  refine ⟨?_,ok.2⟩
  intro i j ne
  change (Sum.inl (f.act (x i) (x j)).1,Sum.inl (f.act (x i) (x j)).2) = _
  rw [ok.1 i j ne]; rfl

theorem ready {lab : Fin n → Option (Fin u)} (hd : 0 < f.width) (hn : 2 ≤ n)
    (has : ∃ a, lab a = none) {x : Fin n → Place u Q C R}
    (path : Reachable f.design.act (f.design.start ∘ lab) (Sum.inl ∘ x)) :
    (∃ a, (x a).boss = true ∧ lab a = none) ∧
    Reachable f.act (fun i => f.entry (lab i) (x i).boss 0) x := by
  have e : ∃ a, (lab a).isNone = true := by simpa using has
  obtain ⟨⟨a,b,l⟩,p⟩ := f.app.launched hd hn (can := Option.isNone) (R := f.width) e path
  exact ⟨⟨a,b,by simpa using l⟩,p⟩

end PopRAM.Boot.Factory

set_option autoImplicit false
namespace PopRAM.Boot.Factory
open Release Drift
variable {u v n : ℕ} {Q C R : Type} (f : Factory u v Q C R)

def span := f.width+f.slots+1
def budget := f.bus.limit+f.bus.last

def cost : Stage Q C R → ℕ
  | .load k => f.span-k+f.budget
  | .work t => f.bus.debt t
  | .broken => 0

def clear (x : Fin n → Place u Q C R) := ∀ i, (x i).stage ≠ .broken

def total (x : Fin n → Place u Q C R) := ∑ i, f.cost (x i).stage

open scoped Classical in
noncomputable def fuel (x : Fin n → Place u Q C R) := if clear x then f.total x+1 else 0

theorem cost_le (s : Stage Q C R) : f.cost s ≤ f.span+f.budget := by
  cases s <;> simp [cost,Bus.debt,budget] <;> omega

theorem cap (x : Fin n → Place u Q C R) : f.fuel x ≤ n*(f.span+f.budget)+1 := by
  unfold fuel; split
  · apply Nat.add_le_add_right
    simpa [total] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => f.cost_le (x i).stage)
  exact Nat.zero_le _

theorem rawCost (i j : Bool) (x : Q) : f.cost (.work (f.bus.start i j x)) = f.budget := by
  simp [cost,Bus.debt,Bus.start,budget]

theorem clashLess (x y : Stage Q C R) (live : (f.clash x y).1 ≠ .broken) :
    f.cost (f.clash x y).1 + f.cost (f.clash x y).2 < f.cost x + f.cost y := by
  cases x <;> cases y <;> simp [clash] at live ⊢
  split at live <;> simp_all [cost,span] <;> omega

theorem dealLess (x y : Stage Q C R) :
    f.cost (f.deal x y).1 + f.cost (f.deal x y).2 ≤ f.cost x + f.cost y := by
  cases x <;> cases y <;> simp only [deal]
  · split <;> simp [cost] <;> omega
  · simp only [offer]; split_ifs <;> simp_all [hired,cost,Bus.debt,Bus.start,budget,span] <;> omega
  · exact le_rfl
  · simp only [partner]; split_ifs <;> simp [cost] <;> omega
  · split
    · rename_i x y a b h
      exact Nat.add_le_add (Bus.less h).1 (Bus.less h).2
    simp [cost]
  all_goals exact le_rfl

theorem keep {x : Fin n → Place u Q C R} {p : Pair n} (ok : clear (step f.act x p)) : clear x := by
  intro i bad; apply ok i
  unfold step; split_ifs <;> subst_vars
  · simp [act,put,bad]; split <;> simp [clash,deal]
  · simp [act,put,bad]; split <;> cases (x p.1.1).stage <;> simp [clash,deal]
  exact bad

end PopRAM.Boot.Factory

set_option autoImplicit false
namespace PopRAM.Boot.Factory
open Release Drift
variable {u v n : ℕ} {Q C R : Type} (f : Factory u v Q C R) {x : Fin n → Place u Q C R}

def score (i j : Place u Q C R) := f.cost i.stage + f.cost j.stage

theorem accounting (x : Fin n → Place u Q C R) (p : Pair n) :
    let i := x p.1.1; let j := x p.1.2
    f.total (step f.act x p) + f.score i j = f.total x + f.score (f.act i j).1 (f.act i j).2 :=
  effects f.act x p (fun t => f.cost t.stage)

theorem pairLess (i j : Place u Q C R) (live : (f.act i j).1.stage ≠ .broken) :
    f.score (f.act i j).1 (f.act i j).2 ≤ f.score i j ∧
    (i.boss = true → j.boss = true → f.score (f.act i j).1 (f.act i j).2 < f.score i j) := by
  by_cases e : (i.boss && j.boss) = true
  · simp only [score,act,if_pos e,put] at live ⊢
    have h := f.clashLess _ _ live; exact ⟨h.le,fun _ _ => h⟩
  simp only [score,act,if_neg e,put]
  exact ⟨f.dealLess _ _,fun a b => (e (by rw [a,b]; rfl)).elim⟩

theorem noMore (x : Fin n → Place u Q C R) (p : Pair n) : f.fuel (step f.act x p) ≤ f.fuel x := by
  classical
  by_cases safe : clear (step f.act x p)
  · have h := f.accounting x p; dsimp only at h
    have live := safe p.1.1; simp only [step,if_pos rfl] at live
    have cmp := (f.pairLess _ _ live).1
    rw [fuel,fuel,if_pos safe,if_pos (f.keep safe)]; omega
  simp [fuel,safe]

theorem spend (old : clear x) (p : Pair n) (drop : clear (step f.act x p) →
    f.score (f.act (x p.1.1) (x p.1.2)).1 (f.act (x p.1.1) (x p.1.2)).2 < f.score (x p.1.1) (x p.1.2)) :
    f.fuel (step f.act x p) < f.fuel x := by
  classical
  have h := f.accounting x p; dsimp only at h
  unfold fuel; rw [if_pos old]; split
  · rename_i safe; have := drop safe; omega
  omega

theorem collision (old : clear x) {i j : Fin n} (ne : i ≠ j) (a : (x i).boss = true) (b : (x j).boss = true) :
    ∃ p, f.fuel (step f.act x p) < f.fuel x := by
  let p : Pair n := ⟨(i,j),ne⟩
  refine ⟨p,f.spend old p fun safe => ?_⟩
  have e := safe p.1.1; simp only [step,if_pos rfl] at e
  exact (f.pairLess _ _ e).2 a b

theorem flags (x : Fin n → Place u Q C R) (p : Pair n) (i : Fin n) :
    (step f.act x p i).boss = (x i).boss ∧ (step f.act x p i).label = (x i).label := by
  unfold step; split_ifs <;> subst_vars <;> exact ⟨rfl,rfl⟩

end PopRAM.Boot.Factory

set_option autoImplicit false
namespace PopRAM.Boot.Factory
open Toss Recovery
variable {u v n : ℕ} {Q C R : Type} (f : Factory u v Q C R) {lab : Fin n → Option (Fin u)}

def fresh (lab : Fin n → Option (Fin u)) (a : Fin n) (k : ℕ) := fun i => f.entry (lab i) (decide (i=a)) k

def Single (lab : Fin n → Option (Fin u)) (goal : Fin v → ℕ) := ∀ a, lab a = none →
  ∀ x, Reachable f.act (f.fresh lab a 0) x → clear x → f.post goal x ∨ ∃ p, f.fuel (step f.act x p) < f.fuel x

def target (goal : Fin v → ℕ) : Set (Fin n → f.Site) := f.design.correct goal ∪
    {z | ∃ i x, z i = Sum.inl x ∧ x.stage = .broken}

theorem sound (b : f.design.Book) (none : ∀ x, (Sum.inl x : f.Site) ∈ b.words → x.stage ≠ .broken)
    (goal : Fin v → ℕ) (z : Fin n → f.Site) (fit : ∀ i, z i ∈ b.words) (good : z ∈ f.target goal) :
    z ∈ f.design.correct goal := by
  rcases good with ok|⟨i,x,eq,bad⟩
  · exact ok
  exact False.elim (none x (eq ▸ fit i) bad)

def bound (n : ℕ) := n*(f.span+f.budget)+1

noncomputable def rank (z : Fin n → f.Site) :=
  f.app.fuel (f.bound n) (f.entry none false 0) f.fuel z

theorem limit (z : Fin n → f.Site) : f.rank z + 1 ≤ f.bound n + n*(f.width*(f.width+1)) + 1 := by
  have e : f.app.remaining z ≤ n*(f.width*(f.width+1)) := by
    unfold App.remaining
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      show Ballot.todo (f.app.view (z i)) ≤ f.width*(f.width+1) from Nat.sub_le ..)
  unfold rank App.fuel; split <;> omega

theorem gauge (hd : 0 < f.width) (hn : 2 ≤ n) (has : ∃ a, lab a = none) {goal : Fin v → ℕ}
    (valid : f.Single lab goal) :
    Gauge f.design.act (f.target goal) (Reachable f.design.act (f.design.start ∘ lab)) f.rank := by
  classical
  apply f.app.gauge hn
  intro x path; refine ⟨f.cap _,f.noMore x,?_⟩
  intro miss
  have old : clear x := fun i bad => miss (.inr ⟨i,x i,rfl,bad⟩)
  obtain ⟨⟨a,h,e⟩,trail⟩ := f.ready hd hn has path
  by_cases two : ∃ j, a ≠ j ∧ (x j).boss = true
  · obtain ⟨j,ne,b⟩ := two; exact f.collision old ne h b
  have flags (i) : (x i).boss = decide (i = a) := by
    by_cases eq : i = a
    · subst i; simp [h]
    have no := Bool.eq_false_iff.mpr (fun b => two ⟨i,Ne.symm eq,b⟩); simp [eq,no]
  simp only [flags] at trail
  exact (valid a e x trail old).resolve_left fun ok => miss (.inl (f.correct ok))

end PopRAM.Boot.Factory

set_option autoImplicit false
namespace PopRAM.Boot
open Finset Release
variable {n u : ℕ} {lab : Fin n → Option (Fin u)} {a : Fin n} {p : Fin n → Option ℕ} {m : ℕ}

def available (lab : Fin n → Option (Fin u)) (a : Fin n) (p : Fin n → Option ℕ) :=
  univ.filter fun i => i ≠ a ∧ lab i = none ∧ p i = none

structure Assign (lab : Fin n → Option (Fin u)) (a : Fin n) (m : ℕ) (p : Fin n → Option ℕ) : Prop where
  blank : lab a = none
  used : ∀ i k, p i = some k → i ≠ a ∧ lab i = none ∧ k < m
  unique : ∀ k < m, ∃! i, p i = some k
  left : (available lab a p).card + m = (available lab a (fun _ => none)).card

theorem Assign.empty (h : lab a = none) : Assign lab a 0 (fun _ => none) := by
  exact ⟨h,by simp,by simp,rfl⟩

theorem Assign.add (old : Assign lab a m p) {j} (free : j ∈ available lab a p) :
    Assign lab a (m+1) (Function.update p j (some m)) := by
  obtain ⟨_,ne,b,raw⟩ := mem_filter.mp free
  refine ⟨old.blank,?_,?_,?_⟩
  · intro i k e; by_cases eq : i = j
    · subst i; rw [Function.update_self] at e; exact ⟨ne,b,by have := Option.some.inj e; omega⟩
    rw [Function.update_of_ne eq] at e; obtain ⟨l,r,h⟩ := old.used i k e
    exact ⟨l,r,by omega⟩
  · intro k lt; rcases Nat.lt_succ_iff_lt_or_eq.mp lt with less|rfl
    · obtain ⟨i,h,one⟩ := old.unique k less
      have ij : i ≠ j := by rintro rfl; rw [raw] at h; contradiction
      refine ⟨i,by simp [ij,h],?_⟩
      intro t e; by_cases eq : t = j
      · subst t; rw [Function.update_self] at e; exact (less.ne (Option.some.inj e).symm).elim
      rw [Function.update_of_ne eq] at e; exact one t e
    refine ⟨j,Function.update_self ..,?_⟩
    intro i e; by_contra off; rw [Function.update_of_ne off] at e
    exact lt_irrefl _ (old.used i _ e).2.2
  have sub : available lab a (Function.update p j (some m)) = (available lab a p).erase j := by
    apply Finset.ext; intro i; by_cases eq : i = j <;> simp [available,eq]
  rw [sub,card_erase_of_mem free]; have := old.left; have := card_pos.mpr ⟨_,free⟩; omega

namespace Factory
variable {v : ℕ} {Q C R : Type} (f : Factory u v Q C R)

def body (i : Option (Fin u)) (k : Option ℕ) := k.elim (f.raw i) f.memory

def station (i : Option (Fin u)) (k : Option ℕ) := f.bus.start false (i.isNone && k.isNone) (f.body i k)

def wait (lab : Fin n → Option (Fin u)) (a : Fin n) (p : Fin n → Option ℕ) (k : ℕ) (i : Fin n) : Place u Q C R :=
  if i = a then f.entry (lab i) true k else ⟨lab i,false,.work (f.station (lab i) (p i))⟩

theorem zero (lab : Fin n → Option (Fin u)) (a : Fin n) (k : ℕ) :
    f.fresh lab a k = f.wait lab a (fun _ => none) k := by
  funext i; by_cases e : i = a <;> simp [fresh,wait,entry,e,new,station,body]

end Factory
end PopRAM.Boot

set_option autoImplicit false
namespace PopRAM.Boot.Factory
open Release Finset
variable {n u v : ℕ} {Q C R : Type} (f : Factory u v Q C R)
    {lab : Fin n → Option (Fin u)} {a : Fin n} {p : Fin n → Option ℕ}

abbrev cell (i : Option (Fin u)) (q : Frame Q C R) : Place u Q C R := ⟨i,q.leader,.work q⟩

def pack (lab : Fin n → Option (Fin u)) (z : Fin n → Frame Q C R) := fun i => cell (lab i) (z i)

def init (lab : Fin n → Option (Fin u)) (a : Fin n) (p : Fin n → Option ℕ) (i : Fin n) :=
  if i = a then f.first else f.body (lab i) (p i)

def fleet (lab : Fin n → Option (Fin u)) (a : Fin n) (p : Fin n → Option ℕ) :=
  f.bus.startAll a (insert a (available lab a p)) (f.init lab a p)

theorem firstSite : f.fleet lab a p a = f.bus.start true true f.first := by
  simp [fleet,Bus.startAll,init]

theorem otherSite {i} (ne : i ≠ a) : f.fleet lab a p i = f.station (lab i) (p i) := by
  simp [fleet,Bus.startAll,init,available,ne,station]; cases lab i <;> cases p i <;> simp

def floorAt (lab : Fin n → Option (Fin u)) (a : Fin n) (p : Fin n → Option ℕ) (k : ℕ) :=
  if k < f.span then f.wait lab a p k else pack lab (f.fleet lab a p)

theorem leaderAt (lab : Fin n → Option (Fin u)) (a : Fin n) (p : Fin n → Option ℕ) (k) :
    f.floorAt lab a p k a = if k < f.span then f.entry (lab a) true k else cell (lab a) (f.bus.start true true f.first) := by
  unfold floorAt; split <;> simp [wait,pack,firstSite]

theorem workerAt {i : Fin n} (ne : i ≠ a) (k : ℕ) : f.floorAt lab a p k i = cell (lab i) (f.station (lab i) (p i)) := by
  unfold floorAt; split <;> simp [wait,pack,otherSite,ne,station,cell,Bus.start]

theorem quiet (i j : Option (Fin u)) (l r : Option ℕ) :
    f.act (cell i (f.station i l)) (cell j (f.station j r)) = (cell i (f.station i l),cell j (f.station j r)) := by
  simp [act,cell,put,station,deal,f.idle,show ∀ c q, (f.bus.start false c q).leader = false from fun _ _ => rfl]

theorem waitCost (lab : Fin n → Option (Fin u)) (a : Fin n) (p : Fin n → Option ℕ) (k) (le : k ≤ f.span) :
    f.total (f.floorAt lab a p k) = n*f.budget+(f.span-k) := by
  have eq (i) : f.cost (f.floorAt lab a p k i).stage = f.budget + (if i = a then f.span-k else 0) := by
    by_cases e : i = a
    · subst i; rw [f.leaderAt]; split
      · simp [cost,entry,Nat.add_comm]
      rename_i no; rw [if_pos rfl,Nat.sub_eq_zero_of_le (by omega),Nat.add_zero]; exact f.rawCost ..
    rw [f.workerAt e,if_neg e,Nat.add_zero]; exact f.rawCost ..
  unfold total; simp only [eq,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    sum_ite_eq',mem_univ,if_true]

end PopRAM.Boot.Factory

set_option autoImplicit false
namespace PopRAM.Boot.Factory
open Release Finset
variable {n u v : ℕ} {Q C R : Type} (f : Factory u v Q C R)
    {lab : Fin n → Option (Fin u)} {a : Fin n} {p : Fin n → Option ℕ} {k : ℕ}

theorem flipAt (le : k < f.span) (j : Fin n) (ne : j ≠ a) (free : j ∈ available lab a p) :
    let fresh := if f.width ≤ k ∧ k < f.width+f.slots then Function.update p j (some (k-f.width)) else p
    f.act (f.floorAt lab a p k a) (f.floorAt lab a p k j) =
      (f.floorAt lab a fresh (k+1) a,f.floorAt lab a fresh (k+1) j) := by
  obtain ⟨_,_,b,r⟩ := mem_filter.mp free
  dsimp only; rw [f.leaderAt,if_pos le,f.workerAt ne,f.leaderAt,f.workerAt ne]
  unfold span at *
  by_cases early : k < f.width
  · simp [early,not_le.mpr early,show k+1 < f.width+f.slots+1 by omega,entry,act,deal,offer,cell,station,Bus.start,put]
  by_cases take : k < f.width+f.slots
  · simp [early,le_of_not_gt early,take,entry,act,deal,offer,cell,station,Bus.start,put,r,b,hired,body]
  simp [early,take,show ¬k+1 < f.width+f.slots+1 by omega,entry,act,deal,offer,cell,station,Bus.start,put]

theorem skipAt (le : k < f.span) (j : Fin n) (ne : j ≠ a) (busy : j ∉ available lab a p) :
    let t := if f.width ≤ k ∧ k < f.width+f.slots then k else k+1
    f.act (f.floorAt lab a p k a) (f.floorAt lab a p k j) =
      (f.floorAt lab a p t a,f.floorAt lab a p t j) := by
  dsimp only; rw [f.leaderAt,if_pos le,f.workerAt ne,f.leaderAt,f.workerAt ne]
  have off : ((lab j).isNone && (p j).isNone) = false := by
    apply Bool.eq_false_iff.mpr; intro e; apply busy; simpa [available,ne] using e
  unfold span at *
  by_cases early : k < f.width
  · simp [early,not_le.mpr early,show k+1 < f.width+f.slots+1 by omega,entry,act,deal,offer,cell,station,Bus.start,put]
  by_cases take : k < f.width+f.slots
  · simp [early,le_of_not_gt early,take,entry,act,deal,offer,cell,station,Bus.start,put,off,le]
  simp [early,take,show ¬k+1 < f.width+f.slots+1 by omega,entry,act,deal,offer,cell,station,Bus.start,put]

theorem secondAt (le : k < f.span) (j : Fin n) (ne : j ≠ a) :
    let t := if k < f.width then k+1 else k
    f.act (f.floorAt lab a p k j) (f.floorAt lab a p k a) =
      (f.floorAt lab a p t j,f.floorAt lab a p t a) := by
  dsimp only; rw [f.leaderAt,if_pos le,f.workerAt ne,f.workerAt ne,f.leaderAt]
  by_cases early : k < f.width
  · have small : k+1 < f.span := by unfold span; omega
    simp [early,small,entry,act,deal,partner,cell,station,Bus.start,put]
  simp [early,le,entry,act,deal,partner,cell,station,Bus.start,put]

end PopRAM.Boot.Factory

set_option autoImplicit false
namespace PopRAM.Boot.Factory
open Release Finset
variable {n u v : ℕ} {Q C R : Type} (f : Factory u v Q C R)
    {lab : Fin n → Option (Fin u)} {a : Fin n} {p : Fin n → Option ℕ} {k : ℕ}

def count (k : ℕ) := min (k-f.width) f.slots

theorem count_eq (k) (not : ¬(f.width ≤ k ∧ k < f.width+f.slots)) : f.count (k+1) = f.count k := by
  unfold count; omega

theorem liftPair {x y : Fin n → Place u Q C R} (q : Pair n)
    (onPair : f.act (x q.1.1) (x q.1.2) = (y q.1.1,y q.1.2))
    (off : ∀ i, i ≠ q.1.1 → i ≠ q.1.2 → x i = y i) : step f.act x q = y := by
  funext i; rw [step,onPair]; split_ifs <;> subst_vars <;> first | rfl | apply off <;> assumption

theorem forward (le : k < f.span) (old : Assign lab a (f.count k) p) (q : Pair n) :
    let x := f.floorAt lab a p k
    let y := step f.act x q
    (y = x ∧ ¬ (q.1.1 = a ∧ q.1.2 ∈ available lab a p)) ∨
      ∃ p', Assign lab a (f.count (k+1)) p' ∧ y = f.floorAt lab a p' (k+1) := by
  dsimp only
  obtain ⟨⟨i,j⟩,ne⟩ := q; change i ≠ j at ne; dsimp only
  have off {i t} (h : i ≠ a) : f.floorAt lab a p k i = f.floorAt lab a p t i := by rw [workerAt _ h,workerAt _ h]
  by_cases ia : i = a
  · subst i
    by_cases free : j ∈ available lab a p
    · right; let p' := if f.width ≤ k ∧ k < f.width+f.slots then Function.update p j (some (k-f.width)) else p
      refine ⟨p',?_,f.liftPair _ (f.flipAt le j ne.symm free) ?_⟩
      · unfold p'; split
        · rename_i take
          rw [show f.count (k+1) = (k-f.width)+1 by unfold count; omega]
          rw [show f.count k = k-f.width by unfold count; omega] at old
          exact old.add free
        rename_i no; rwa [f.count_eq k no]
      intro t ha hj; rw [f.workerAt ha,f.workerAt ha]; unfold p'; split <;> simp [hj]
    have e := f.skipAt le j ne.symm free
    by_cases req : f.width ≤ k ∧ k < f.width+f.slots
    · simp only [if_pos req] at e; exact .inl ⟨f.liftPair _ e fun _ _ _ => rfl,by simp [free]⟩
    simp only [if_neg req] at e
    exact .inr ⟨p,by rwa [f.count_eq k req],f.liftPair _ e fun _ h _ => off h⟩
  by_cases ja : j = a
  · subst j; have e := f.secondAt (lab := lab) (p := p) le i ia
    by_cases early : k < f.width
    · simp only [if_pos early] at e
      exact .inr ⟨p,by rwa [f.count_eq k (by omega)],f.liftPair _ e fun _ _ h => off h⟩
    simp only [if_neg early] at e
    exact .inl ⟨f.liftPair _ e fun _ _ _ => rfl,by simp [ia]⟩
  left; refine ⟨f.liftPair _ ?_ fun _ _ _ => rfl,by simp [ia]⟩
  dsimp only; rw [f.workerAt ia,f.workerAt ja,f.quiet]

end PopRAM.Boot.Factory

set_option autoImplicit false
namespace PopRAM.Boot.Factory
open Release Finset
variable {n u v : ℕ} {Q C R : Type} (f : Factory u v Q C R)
    {lab : Fin n → Option (Fin u)} {a : Fin n} {p : Fin n → Option ℕ} {z : Fin n → Frame Q C R}
    {r : Fin n → Q} {i j : Fin n}

theorem busStep (h : f.bus.Secure a r z) (ne : i ≠ j) :
    f.act (pack lab z i) (pack lab z j) =
      match f.bus.act (z i) (z j) with
      | none => (put (pack lab z i) .broken,put (pack lab z j) .broken)
      | some (x,y) => (cell (lab i) x,cell (lab j) y) := by
  have single : ¬((z i).leader && (z j).leader) = true := by
    simp only [Bool.and_eq_true_iff,h.leader]; exact fun e => ne (e.1.trans e.2.symm)
  simp only [act,pack,cell,single,if_false,deal,put]
  cases e : f.bus.act (z i) (z j) with
  | none => rfl
  | some pair =>
    obtain ⟨x,y⟩ := pair
    have facts := Bus.stepFacts e
    simp [facts.1.1,facts.2.1.1]

theorem enabled (h : f.bus.Secure a r z) (q : Pair n) (ok : clear (step f.act (pack lab z) q)) :
    ∃ x y, f.bus.act (z q.1.1) (z q.1.2) = some (x,y) := by
  have safe := ok q.1.1; rw [step,if_pos rfl,f.busStep h q.property] at safe
  cases e : f.bus.act (z q.1.1) (z q.1.2) with
  | none => rw [e] at safe; exact (safe rfl).elim
  | some t => exact ⟨t.1,t.2,rfl⟩

theorem operate (h : f.bus.Secure a r z) (q : Pair n) {x y}
    (ok : f.bus.act (z q.1.1) (z q.1.2) = some (x,y)) :
    step f.act (pack lab z) q = pack lab (Wire.replace z q x y) := by
  apply f.liftPair
  · rw [f.busStep h q.property,ok]; simp [pack,Wire.left,Wire.right]
  intro j l r; simp [pack,Wire.restore _ _ _ _ j l r]

theorem busDrop (h : f.bus.Secure a r z) (bad : ¬∀ i, f.bus.paid (z i)) (lab : Fin n → Option (Fin u)) :
    ∃ q, f.fuel (step f.act (pack lab z) q) < f.fuel (pack lab z) := by
  obtain ⟨q,drop⟩ := h.valid.progress bad
  refine ⟨q,f.spend (fun _ e => by contradiction) q fun ok => ?_⟩
  obtain ⟨x,y,run⟩ := f.enabled h q ok
  rw [f.busStep h q.property,run]; exact drop x y run

def trustworthy (lab : Fin n → Option (Fin u)) (goal : Fin v → ℕ) :=
  ∀ a p, Assign lab a f.slots p → ∀ w, w 0 = f.bus.first → ∀ y,
    f.bus.toEngine.script.Replay w 0 f.bus.last (f.init lab a p) y →
    ∀ j, (univ.filter fun i => f.report (y i) = some j).card = goal j

theorem busDone {goal} (valid : f.trustworthy lab goal) (ready : Assign lab a f.slots p)
    (h : f.bus.Secure a (f.init lab a p) z) (done : ∀ i, f.bus.paid (z i)) : f.post goal (pack lab z) := by
  obtain ⟨quiet,w,first,path⟩ := f.bus.solved h done
  refine ⟨?_,valid _ _ ready w first _ path⟩
  intro i j ne; have eq : f.bus.act (z i) (z j) = some (z i,z j) := quiet ⟨(i,j),ne⟩
  rw [f.busStep h ne,eq]; rfl

end PopRAM.Boot.Factory

set_option autoImplicit false
namespace PopRAM.Boot.Factory
open Release Finset
variable {n u v : ℕ} {Q C R : Type} (f : Factory u v Q C R)
    {lab : Fin n → Option (Fin u)} {a : Fin n} {p : Fin n → Option ℕ} {k : ℕ}
    {x : Fin n → Place u Q C R}

def room (lab : Fin n → Option (Fin u)) (a : Fin n) :=
  f.slots+1 ≤ (available lab a (fun _ => none)).card

def honest (lab : Fin n → Option (Fin u)) (a : Fin n) (x : Fin n → Place u Q C R) :=
  (∃ k < f.span, ∃ p, Assign lab a (f.count k) p ∧ x = f.floorAt lab a p k) ∨
    ∃ p, Assign lab a f.slots p ∧ ∃ z, f.bus.Secure a (f.init lab a p) z ∧ x = pack lab z

theorem enter (space : f.room lab a) (old : Assign lab a (f.count k) p) (le : k ≤ f.span) :
    f.honest lab a (f.floorAt lab a p k) := by
  rcases le.eq_or_lt with rfl|lt
  · have count : f.count f.span = f.slots := by unfold count span; omega
    rw [count] at old
    have has : 0 < (available lab a p).card := by unfold room at space; have := old.left; omega
    obtain ⟨i,h⟩ := card_pos.mp has
    have ne := (mem_filter.mp h).2.1
    refine .inr ⟨p,old,f.fleet lab a p,?_,by rw [floorAt,if_neg (lt_irrefl _)]⟩
    exact f.bus.secure (mem_insert_self ..) ⟨i,ne.symm,mem_insert_of_mem h⟩ _
  exact .inl ⟨k,lt,p,old,rfl⟩

theorem advance (space : f.room lab a) (h : f.honest lab a x) (q : Pair n) (ok : clear (step f.act x q)) :
    f.honest lab a (step f.act x q) := by
  rcases h with ⟨k,lt,p,old,rfl⟩|⟨p,ready,z,sec,rfl⟩
  · rcases f.forward lt old q with ⟨same,_⟩|⟨p',next,eq⟩
    · rw [same]; exact f.enter space old lt.le
    rw [eq]; exact f.enter space next lt
  obtain ⟨s,t,e⟩ := f.enabled sec q ok
  exact .inr ⟨p,ready,_,sec.tick q e,f.operate sec q e⟩

theorem legal (space : f.room lab a) (blank : lab a = none) (path : Reachable f.act (f.fresh lab a 0) x)
    (old : clear x) : f.honest lab a x := by
  induction path with
  | refl =>
    have le : 0 < f.span := Nat.succ_pos _
    rw [f.zero]; exact .inl ⟨0,le,fun _ => none,by simpa [count] using Assign.empty blank,by rw [floorAt,if_pos le]⟩
  | tail _ e ih => obtain ⟨p,rfl⟩ := e; exact f.advance space (ih (f.keep old)) p old

theorem single {goal : Fin v → ℕ} (space : ∀ a, lab a = none → f.room lab a)
    (valid : f.trustworthy lab goal) : f.Single lab goal := by
  intro a blank x path ok
  have supply := space a blank
  rcases f.legal supply blank path ok with ⟨k,lt,p,old,rfl⟩|⟨p,ready,z,sec,rfl⟩
  · have has : 0 < (available lab a p).card := by
      have c : f.count k ≤ f.slots := min_le_right ..
      have := old.left; unfold room at supply; omega
    obtain ⟨j,free⟩ := card_pos.mp has
    let q : Pair n := ⟨(a,j),(mem_filter.mp free).2.1.symm⟩
    rcases f.forward lt old q with ⟨_,no⟩|⟨r,_,eq⟩
    · exact (no ⟨rfl,free⟩).elim
    right; refine ⟨q,?_⟩; rw [eq]; unfold fuel; rw [if_pos ok]
    split
    · rw [f.waitCost _ _ _ _ lt,f.waitCost _ _ _ _ lt.le]; omega
    omega
  by_cases done : ∀ i, f.bus.paid (z i)
  · exact .inl (f.busDone valid ready sec done)
  exact .inr (f.busDrop sec done lab)

end PopRAM.Boot.Factory

set_option autoImplicit false
namespace PopRAM.Boot.Factory
open Release Finset Backbone
variable {n u v B H s : ℕ} {Q C R : Type} (f : Factory u v Q C R)
    {lab : Fin n → Option (Fin u)} {a : Fin n} {p : Fin n → Option ℕ} {k : ℕ} {ω : ℕ → Pair n}

open scoped Classical in
noncomputable def mask (x : Fin n → f.Site) : Finset (Fin n) := univ.filter fun i =>
  match x i with
  | .inl ⟨_,_,.work t⟩ => t.relay = true
  | _ => False

def config (lab : Fin n → Option (Fin u)) (ω : ℕ → Pair n) := run f.design.act (f.design.start ∘ lab) ω

theorem current (le : k < f.span) : f.mask (Sum.inl ∘ f.floorAt lab a p k) = available lab a p := by
  classical
  apply Finset.ext; intro i; rw [mask,mem_filter,available,mem_filter]
  by_cases eq : i = a
  · subst i; simp [floorAt,le,wait,entry]
  simp [workerAt,eq,cell,station,Bus.start]

theorem full {z : Fin n → Frame Q C R} : f.mask (Sum.inl ∘ pack lab z) = univ.filter (fun i => (z i).relay = true) := by
  classical
  apply Finset.ext; intro i; rw [mask,mem_filter,mem_filter]; rfl

theorem push {x : Fin n → Place u Q C R} (eq : f.config lab ω s = Sum.inl ∘ x) :
    f.config lab ω (s+1) = Sum.inl ∘ step f.act x (ω s) := by
  unfold config at *; rw [run,eq]; exact f.app.drive _ _

def enough (lab : Fin n → Option (Fin u)) (a : Fin n) := n + 2*f.slots ≤ 2*(available lab a (fun _ => none)).card

theorem dense (room : f.enough lab a) (old : Assign lab a (f.count k) p) : n ≤ 2*(available lab a p).card := by
  have c : f.count k ≤ f.slots := min_le_right ..
  unfold enough at room; have := old.left; omega

theorem touch (space : f.enough lab a) (good : Network f.design.act (f.design.start ∘ lab) f.mask ω B H)
    (le : k < f.span) (old : Assign lab a (f.count k) p) (atS : f.config lab ω s = Sum.inl ∘ f.floorAt lab a p k)
    (hs : s ≤ H) : ∃ t, s ≤ t ∧ t < s+B ∧ (ω t).1.1 = a ∧ (ω t).1.2 ∈ available lab a p := by
  have eq : f.mask (f.config lab ω s) = available lab a p := by rw [atS,f.current le]
  have h := good s hs; unfold config at eq; dsimp only at h; rw [eq] at h
  obtain ⟨j,l,u,v⟩ := (h (f.dense space old) a).2
  exact ⟨s+j,by omega,by omega,u,v⟩

end PopRAM.Boot.Factory

set_option autoImplicit false
namespace PopRAM.Boot.Factory
open Release Finset Backbone
variable {n u v B H s : ℕ} {Q C R : Type} (f : Factory u v Q C R)
    {lab : Fin n → Option (Fin u)} {a : Fin n} {p : Fin n → Option ℕ} {k : ℕ} {ω : ℕ → Pair n}

theorem next (space : f.enough lab a) (good : Network f.design.act (f.design.start ∘ lab) f.mask ω B H)
    (le : k < f.span) (old : Assign lab a (f.count k) p) (atS : f.config lab ω s = Sum.inl ∘ f.floorAt lab a p k)
    (hs : s ≤ H) : ∃ t, s < t ∧ t ≤ s+B ∧
      (∀ r, s ≤ r → r < t → f.config lab ω r = f.config lab ω s) ∧
      ∃ p', Assign lab a (f.count (k+1)) p' ∧ f.config lab ω t = Sum.inl ∘ f.floorAt lab a p' (k+1) := by
  obtain ⟨t,lo,hi,act,free⟩ := f.touch space good le old atS hs
  classical
  have gone : ∃ j, s ≤ j ∧ (f.config lab ω (j+1) ≠ f.config lab ω s ∨
      ((ω j).1.1 = a ∧ (ω j).1.2 ∈ available lab a p)) := ⟨t,lo,.inr ⟨act,free⟩⟩
  let j := Nat.find gone
  have l : s ≤ j := (Nat.find_spec gone).1
  have h : j ≤ t := Nat.find_min' gone ⟨lo,.inr ⟨act,free⟩⟩
  have stay (r) (start : s ≤ r) (stop : r ≤ j) : f.config lab ω r = f.config lab ω s := by
    induction r,start using Nat.le_induction with
    | base => rfl
    | succ r lo _ => exact of_not_not fun ne => Nat.find_min gone (show r < j by omega) ⟨lo,.inl ne⟩
  have e := f.push ((stay j l le_rfl).trans atS)
  rcases f.forward le old (ω j) with ⟨eq,miss⟩|⟨p',asgn,eq⟩
  · have neq := (Nat.find_spec gone).2.resolve_right miss
    exact (neq (e.trans ((congrArg (fun y => (Sum.inl ∘ y : Fin n → f.Site)) eq).trans atS.symm))).elim
  exact ⟨j+1,by omega,by omega,fun i lo hi => stay i lo (by omega),p',asgn,by rw [e,eq]⟩

end PopRAM.Boot.Factory

set_option autoImplicit false
namespace PopRAM.Boot.Factory
open Release Finset Backbone Toss
variable {n u v B H s : ℕ} {Q C R : Type} (f : Factory u v Q C R)
    {lab : Fin n → Option (Fin u)} {a : Fin n} {p : Fin n → Option ℕ} {k : ℕ} {ω : ℕ → Pair n}

def building (lab : Fin n → Option (Fin u)) (a : Fin n) (x : Fin n → f.Site) :=
  ∃ k < f.span, ∃ p, Assign lab a (f.count k) p ∧ x = Sum.inl ∘ f.floorAt lab a p k

theorem cut (space : f.enough lab a) (good : Network f.design.act (f.design.start ∘ lab) f.mask ω B H)
    (le : k ≤ f.span) (old : Assign lab a (f.count k) p) (atS : f.config lab ω s = Sum.inl ∘ f.floorAt lab a p k)
    (hs : s+(f.span-k)*B ≤ H) : ∃ t, s ≤ t ∧ t ≤ s+(f.span-k)*B ∧
      (∀ r, s ≤ r → r < t → f.building lab a (f.config lab ω r)) ∧
      ∃ p', Assign lab a f.slots p' ∧ f.config lab ω t = Sum.inl ∘ pack lab (f.fleet lab a p') := by
  induction le using Nat.decreasingInduction generalizing p s with
  | self =>
    rw [show f.count f.span = f.slots by unfold count span; omega] at old
    rw [floorAt,if_neg (lt_irrefl _)] at atS
    exact ⟨s,le_rfl,by omega,fun r l h => by omega,p,old,atS⟩
  | of_succ k lt ih =>
    obtain ⟨j,lo,hi,stay,q,next,eq⟩ := f.next space good lt old atS (by omega)
    have add : (f.span-k)*B = (f.span-(k+1))*B+B := by
      rw [show f.span-k = f.span-(k+1)+1 by omega,Nat.succ_mul]
    obtain ⟨t,l,h,during,done⟩ := ih next eq (by omega)
    refine ⟨t,by omega,by omega,?_,done⟩
    intro r lr hr; rcases lt_or_ge r j with early|late
    · exact ⟨k,lt,p,old,(stay r lr early).trans atS⟩
    exact during r late hr

def young (lab : Fin n → Option (Fin u)) (x : Fin n → f.Site) :=
  ∀ i, (∃ y, x i = Sum.inr (lab i,y)) ∨ ∃ b k, k < f.width ∧ x i = Sum.inl (f.entry (lab i) b k)

theorem handoff (hd : 0 < f.width) (hn : 2 ≤ n) (has : ∃ i, lab i = none)
    (g : Meter.Reliable ω f.width f.width B H) (cost : n*(f.width*(f.width+1))+B ≤ H) :
    ∃ t ≤ n*(f.width*(f.width+1))+B, (∀ r ≤ t, f.young lab (f.config lab ω r)) ∧
      ∃ a k, lab a = none ∧ k < f.width ∧ f.config lab ω t = Sum.inl ∘ f.fresh lab a k := by
  have has' : ∃ i, (lab i).isNone = true := by simpa using has
  obtain ⟨t,le,young,a,b,endp⟩ := f.grace.launch hd hn (can := Option.isNone) has' g cost
  refine ⟨t,le,?_,?_⟩
  · intro r lr i; obtain ⟨k,lt,y⟩ := young r lr i
    unfold App.Grace.Young at y; split at y
    · obtain ⟨l,h,eq⟩ := y; exact .inr ⟨_,l,h.trans_lt lt,eq⟩
    exact .inl ⟨_,y⟩
  obtain ⟨k,lt,e⟩ := endp a
  refine ⟨a,k,by simpa using b,lt,?_⟩
  funext i; by_cases eq : i = a
  · subst i; exact e
  obtain ⟨j,_,h⟩ := endp i
  change f.config lab ω t i = Sum.inl (f.entry (lab i) (decide (i=a)) j) at h
  simp only [Function.comp_apply,fresh,entry,decide_eq_false eq,if_false,Bool.false_eq_true] at h ⊢; exact h

end PopRAM.Boot.Factory

set_option autoImplicit false
namespace PopRAM.Boot.Factory
open Release Finset Backbone Toss
variable {n u v B H : ℕ} {Q C R : Type} (f : Factory u v Q C R)
    {lab : Fin n → Option (Fin u)} {ω : ℕ → Pair n}

def deadline (n B : ℕ) := n*(f.width*(f.width+1))+B+f.span*B

theorem startup (hd : 0 < f.width) (hn : 2 ≤ n) (has : ∃ i, lab i = none)
    (space : ∀ a, lab a = none → f.enough lab a)
    (g : Meter.Reliable ω f.width f.width B H) (cost : f.deadline n B ≤ H)
    (good : Network f.design.act (f.design.start ∘ lab) f.mask ω B H) :
    ∃ a t, lab a = none ∧ t ≤ f.deadline n B ∧
      (∀ r < t, f.young lab (f.config lab ω r) ∨ f.building lab a (f.config lab ω r)) ∧
      ∃ p, Assign lab a f.slots p ∧ f.config lab ω t = Sum.inl ∘ pack lab (f.fleet lab a p) := by
  unfold deadline at *
  obtain ⟨s,h,young,a,k,b,l,e⟩ := f.handoff hd hn has g (by omega)
  have lt : k < f.span := by unfold span; omega
  have old : Assign lab a (f.count k) (fun _ => none) := by
    rw [show f.count k = 0 by unfold count; omega]; exact Assign.empty b
  have start : f.config lab ω s = Sum.inl ∘ f.floorAt lab a (fun _ => none) k := by rw [e,f.zero,floorAt,if_pos lt]
  have dur := Nat.mul_le_mul_right B (Nat.sub_le f.span k)
  obtain ⟨t,lo,hi,during,done⟩ := f.cut (space a b) good lt.le old start (by omega)
  exact ⟨a,t,b,by omega,fun i il => (le_total i s).imp (young i) (fun l => during i l il),done⟩

theorem stock (lab : Fin n → Option (Fin u)) (a : Fin n) (hn : 2 ≤ n) (space : f.enough lab a) : f.room lab a := by
  unfold room; unfold enough at space; omega

end PopRAM.Boot.Factory

set_option autoImplicit false
namespace PopRAM.Calendar
open Finset
variable {n : ℕ} (A : Finset (Fin n)) (a : Fin n)

def advance (z : Fin n → ℕ) (p : Pair n) (i : Fin n) :=
  if p.1.1 ∈ A ∧ p.1.2 ∈ A then
    if i = p.1.1 ∧ i = a then max (z i) (z p.1.2 + 1)
    else if i = p.1.2 then max (z p.1.1) (z i) else z i
  else z i

def ideal (ω : ℕ → Pair n) : ℕ → Fin n → ℕ
  | 0 => fun _ => 0
  | t+1 => advance A a (ideal ω t) (ω t)

theorem ticks (z : Fin n → ℕ) (p : Pair n) (i) : z i ≤ advance A a z p i := by
  unfold advance; split_ifs <;> omega

theorem peak (z : Fin n → ℕ) (p : Pair n) (top : ∀ i, z i ≤ z a) (i) :
    advance A a z p i ≤ advance A a z p a := by
  by_cases e : i = a
  · rw [e]
  apply le_trans _ (ticks A a z p a)
  have := top i; have := top p.1.1; simp [advance,e]; split_ifs <;> omega

theorem idealClock (ha : a ∈ A) (ω : ℕ → Pair n) (T : ℕ) : Segment ω A a (ideal A a ω) T := by
  constructor
  · exact ha
  · intro t ht; clear ht; induction t with
    | zero => exact fun _ => le_rfl
    | succ t ih => exact peak A a _ _ ih
  · intro t _ i; exact ticks A a _ _ i
  · intro t _ i; rw [ideal]; unfold advance; split_ifs <;> simp_all <;> omega
  · intro t _ l r; rw [ideal]; simp [advance,l,r,(ω t).property.symm]
  intro t _ l r; rw [ideal]; simp [advance,l,r,ha]

end PopRAM.Calendar

set_option autoImplicit false
namespace PopRAM.Release.Bus
open Wire Calendar Finset
variable {Q C R : Type} {b : Bus Q C R} {n : ℕ} {a : Fin n} {A : Finset (Fin n)}
    {z : Fin n → Frame Q C R} {x : Fin n → ℕ} {u v : Frame Q C R}

structure Tracks (b : Bus Q C R) (A : Finset (Fin n)) (a : Fin n) (x : Fin n → ℕ) (z : Fin n → Frame Q C R) : Prop where
  role : ∀ i, (z i).leader = true ↔ i = a
  relay : ∀ i, (z i).relay = true ↔ i ∈ A
  fine : ∀ i, (z i).fine = min b.limit (x i)

theorem initial (b : Bus Q C R) (a : Fin n) (A : Finset (Fin n)) (init : Fin n → Q) :
    b.Tracks A a (fun _ => 0) (b.startAll a A init) := by
  constructor <;> simp [startAll,start]

theorem Tracks.clock (h : b.Tracks A a x z) (p : Pair n) :
    b.clocks (z p.1.1) (z p.1.2) =
      (min b.limit (advance A a x p p.1.1),min b.limit (advance A a x p p.1.2)) := by
  simp only [clocks,Bool.and_eq_true_iff,h.role,h.relay,h.fine,advance,p.property,p.property.symm]
  unfold limit; split_ifs <;> simp_all <;> omega

theorem Tracks.step (h : b.Tracks A a x z) (p : Pair n) (ok : b.act (z p.1.1) (z p.1.2) = some (u,v)) :
    b.Tracks A a (advance A a x p) (replace z p u v) := by
  obtain ⟨⟨l,r,_⟩,⟨l',r',_⟩,s,t⟩ := stepFacts ok
  rw [h.clock p] at s t
  constructor
  · intro i; by_cases e : i = p.1.1
    · subst i; rw [Wire.left,l,h.role]
    by_cases g : i = p.1.2
    · subst i; rw [Wire.right,l',h.role]
    rw [restore _ _ _ _ _ e g,h.role]
  · intro i; by_cases e : i = p.1.1
    · subst i; rw [Wire.left,r,h.relay]
    by_cases g : i = p.1.2
    · subst i; rw [Wire.right,r',h.relay]
    rw [restore _ _ _ _ _ e g,h.relay]
  intro i; by_cases e : i = p.1.1
  · subst i; rw [Wire.left]; exact s
  by_cases g : i = p.1.2
  · subst i; rw [Wire.right]; exact t
  rw [restore _ _ _ _ _ e g,h.fine]; simp [advance,e,g]

end PopRAM.Release.Bus

set_option autoImplicit false
namespace PopRAM.Release.Bus
open Calendar Wire Finset
variable {n : ℕ} {Q C R : Type} (b : Bus Q C R)

def Live (ω : ℕ → Pair n) (z : ℕ → Fin n → Frame Q C R) (t : ℕ) := ∀ j < t,
  ∃ x y, b.act (z j (ω j).1.1) (z j (ω j).1.2) = some (x,y) ∧ z (j+1) = replace (z j) (ω j) x y

variable {b} {ω : ℕ → Pair n} {z : ℕ → Fin n → Frame Q C R} {T t : ℕ}
    {a : Fin n} {A : Finset (Fin n)} {init : Fin n → Q}

theorem Live.safe (run : b.Live ω z T) (mem : a ∈ A) (other : ∃ i, a ≠ i ∧ i ∈ A)
    (start : z 0 = b.startAll a A init) (t : ℕ) (le : t ≤ T) :
    b.Secure a init (z t) ∧ b.Tracks A a (ideal A a ω t) (z t) := by
  induction t with
  | zero => rw [start]; exact ⟨b.secure mem other _,b.initial ..⟩
  | succ t ih =>
    obtain ⟨x,y,ok,eq⟩ := run t le
    obtain ⟨h,q⟩ := ih (by omega)
    rw [eq]; exact ⟨h.tick _ ok,q.step _ ok⟩

theorem Live.forward (run : b.Live ω z T) (lt : t < T) (i : Fin n) :
    Follows (z t i) (z (t+1) i) ∧ (z t i).fine ≤ (z (t+1) i).fine := by
  obtain ⟨x,y,h,e⟩ := run t lt; rw [e]
  by_cases l : i = (ω t).1.1
  · subst i; rw [Wire.left]; exact ⟨(stepFacts h).1,(clocks_mono h).1⟩
  by_cases r : i = (ω t).1.2
  · subst i; rw [Wire.right]; exact ⟨(stepFacts h).2.1,(clocks_mono h).2⟩
  rw [restore _ _ _ _ _ l r]; exact ⟨⟨rfl,rfl,le_rfl⟩,le_rfl⟩

theorem Live.settled (run : b.Live ω z T) (lt : t < T) (h : b.Valid (z (t+1)) a) (i)
    (ok : b.paid (z t i)) : b.paid (z (t+1) i) := by
  obtain ⟨⟨_,same,up⟩,fine⟩ := run.forward lt i
  exact ⟨le_antisymm (h.bounded i).2 (ok.1.symm.trans_le up),fun r =>
    le_antisymm (h.bounded i).1 ((ok.2 (same.symm.trans r)).symm.trans_le fine)⟩

end PopRAM.Release.Bus

set_option autoImplicit false
namespace PopRAM.Release.Bus
open Calendar Wire Finset
variable {n : ℕ} {Q C R : Type} {b : Bus Q C R} {ω : ℕ → Pair n}
    {z : ℕ → Fin n → Frame Q C R} {T t s B : ℕ} {a : Fin n} {A : Finset (Fin n)} {init : Fin n → Q}

structure Line (b : Bus Q C R) (ω : ℕ → Pair n) (A : Finset (Fin n)) (a : Fin n) (init : Fin n → Q)
    (z : ℕ → Fin n → Frame Q C R) (T : ℕ) : Prop where
  path : b.Live ω z T
  mem : a ∈ A
  other : ∃ i, a ≠ i ∧ i ∈ A
  start : z 0 = b.startAll a A init

namespace Line
variable (line : b.Line ω A a init z T)
include line

theorem secure (le : t ≤ T) : b.Secure a init (z t) := (line.path.safe line.mem line.other line.start t le).1

theorem tracks (le : t ≤ T) : b.Tracks A a (ideal A a ω t) (z t) := (line.path.safe line.mem line.other line.start t le).2

theorem persist (lo : s ≤ t) (hi : t ≤ T) {i} (paid : b.paid (z s i)) : b.paid (z t i) := by
  induction t,lo using Nat.le_induction with
  | base => exact paid
  | succ t lo ih => exact line.path.settled hi (line.secure hi).valid i (ih (by omega))

theorem transmit (lt : t < T) (l : (ω t).1.1 ∈ A) (r : (ω t).1.2 ∈ A)
    (done : b.paid (z t (ω t).1.1)) : b.paid (z (t+1) (ω t).1.2) := by
  have c := line.tracks lt.le
  have h := line.secure lt.le
  have x := (c.relay _).mpr l
  have y := (c.relay _).mpr r
  have e := done.2 x
  obtain ⟨u,v,ok,eq⟩ := line.path t lt
  have hi := (line.secure (show t+1 ≤ T from lt)).valid.bounded (ω t).1.2
  rw [eq,Wire.right] at hi ⊢
  constructor
  · rcases (h.valid.bounded (ω t).1.2).2.eq_or_lt with endp|late
    · exact hi.2.antisymm (endp.symm.trans_le (stepFacts ok).2.1.2.2)
    have free : (z t (ω t).1.2).leader = false := by
      apply Bool.eq_false_iff.mpr; intro lead
      rw [(c.role _).mp lead] at late
      exact late.ne (h.valid.complete (h.cap.antisymm (e.symm.trans_le (h.top _))))
    exact lastPush ok x free y done.1 late
  intro _; apply hi.1.antisymm
  rw [(stepFacts ok).2.2.2]; simp [clocks,x,y,e]

theorem collect (lt : t < T) (l : (ω t).1.1 ∉ A) (r : (ω t).1.2 ∈ A)
    (done : b.paid (z t (ω t).1.2)) : b.paid (z (t+1) (ω t).1.1) := by
  have c := line.tracks lt.le
  have x := Bool.eq_false_iff.mpr (mt (c.relay _).mp l)
  have y := (c.relay _).mpr r
  have free : (z t (ω t).1.1).leader = false := by
    apply Bool.eq_false_iff.mpr; intro lead; exact l ((c.role _).mp lead |>.symm ▸ line.mem)
  refine ⟨?_,fun on => (l (((line.tracks lt).relay _).mp on)).elim⟩
  have h := (line.secure lt).valid.bounded (ω t).1.1
  obtain ⟨u,v,ok,eq⟩ := line.path t lt
  rw [eq,Wire.left] at h ⊢
  rcases ((line.secure lt.le).valid.bounded (ω t).1.1).2.eq_or_lt with e|late
  · exact h.2.antisymm (e.symm.trans_le (stepFacts ok).1.2.2)
  exact lastPull ok free x y done.1 late

end Line
end PopRAM.Release.Bus

set_option autoImplicit false
namespace PopRAM.Release.Bus
open Calendar Wire Finset
variable {n : ℕ} {Q C R : Type} {b : Bus Q C R} {ω : ℕ → Pair n}
    {z : ℕ → Fin n → Frame Q C R} {T t s B H : ℕ} {a : Fin n} {A : Finset (Fin n)} {init : Fin n → Q}

def duration (b : Bus Q C R) (B : ℕ) := b.limit*(2*B)+2*B

namespace Line
variable (line : b.Line ω A a init z T)
include line

theorem leaderPaid (g : Strong A ω B H) (hs : b.limit*(2*B) ≤ H) (cap : b.limit*(2*B) ≤ T) :
    b.paid (z (b.limit*(2*B)) a) := by
  have due := (idealClock A a line.mem ω T).due (s := 0) g b.limit (by omega) (by omega)
  simp only [ideal,zero_add] at due
  have endp := (line.tracks cap).fine a
  rw [min_eq_left due] at endp
  exact ⟨(line.secure cap).valid.complete endp,fun _ => endp⟩

theorem finish (g : Strong A ω B H) (hs : b.duration B ≤ H) (cap : b.duration B ≤ T) :
    ∀ i, b.paid (z (b.duration B) i) := by
  unfold duration at *
  let s := b.limit*(2*B)
  have on : s+2*B ≤ T := cap
  have net : s+2*B ≤ H := hs
  have start : b.paid (z s a) := line.leaderPaid g (by omega) (by omega)
  have first : ∀ i ∈ A, b.paid (z (s+B) i) := by
    apply g.push (P := fun t i => b.paid (z t i)) (a := a) (by omega) start
    · intro t lo hi i ok; exact line.persist (by omega) (by omega) ok
    intro t lo hi l r ok; rw [insert_eq_of_mem line.mem] at l r
    exact line.transmit (by omega) l r ok
  intro i
  change b.paid (z (s+2*B) i)
  by_cases e : i ∈ A
  · exact line.persist (by omega) on (first _ e)
  obtain ⟨t,lo,hi,eq,r⟩ := g.touch (show s+B ≤ H by omega) i
  rw [←eq] at e ⊢
  have heard := line.persist lo (by omega) (first _ r)
  exact line.persist (by omega) on (line.collect (by omega) e r heard)

theorem epoch (le : t ≤ T) (k : ℕ) (bound : k ≤ b.last) :
    k ≤ (z t a).cell.epoch ↔ k*b.stride ≤ ideal A a ω t a := by
  have h := (line.secure le).sync
  have c := (line.tracks le).fine a
  have hi : k*b.stride ≤ b.limit := Nat.mul_le_mul_right _ bound
  constructor
  · intro ok; exact (Nat.mul_le_mul_right b.stride ok).trans (h.1.trans (c.trans_le (min_le_right ..)))
  intro ok; by_contra! lt
  have m := Nat.mul_le_mul_right b.stride (show (z t a).cell.epoch+1 ≤ k from lt)
  exact (not_lt_of_ge ((le_min hi ok).trans_eq c.symm)) (h.2.trans_le m)

end Line
end PopRAM.Release.Bus

set_option autoImplicit false
namespace PopRAM.Boot.Factory
open Release Calendar Finset Drift Backbone
variable {n u v s T B H : ℕ} {Q C R : Type} (f : Factory u v Q C R)
    {lab : Fin n → Option (Fin u)} {a : Fin n} {p : Fin n → Option ℕ} {ω : ℕ → Pair n}
    {z : ℕ → Fin n → Frame Q C R}

def hubs (lab : Fin n → Option (Fin u)) (a : Fin n) (p : Fin n → Option ℕ) := insert a (available lab a p)

theorem many (hn : 2 ≤ n) (sp : f.enough lab a) (ok : Assign lab a f.slots p) :
    n ≤ 2*(hubs lab a p).card ∧ ∃ i, a ≠ i ∧ i ∈ hubs lab a p := by
  unfold enough at sp; have := ok.left
  have big : n ≤ 2*(available lab a p).card := by omega
  have l : (available lab a p).card ≤ (hubs lab a p).card := card_le_card (subset_insert ..)
  obtain ⟨i,e⟩ := card_pos.mp (show 0 < (available lab a p).card by omega)
  exact ⟨by omega,i,(mem_filter.mp e).2.1.symm,mem_insert_of_mem e⟩

theorem observed (start : f.config lab ω s = Sum.inl ∘ pack lab (f.fleet lab a p))
    (line : f.bus.Line (suffix s ω) (hubs lab a p) a (f.init lab a p) z T) (t) (le : t ≤ T) :
    f.config lab ω (s+t) = Sum.inl ∘ pack lab (z t) := by
  induction t with
  | zero => rw [line.start]; exact start
  | succ t ih =>
    obtain ⟨x,y,h,e⟩ := line.path t le
    rw [Nat.add_succ,f.push (ih (by omega)),e]
    have next := f.operate (lab := lab) (line.secure (show t ≤ T by omega)) (suffix s ω t) h
    rw [←next]; rfl

theorem network (start : f.config lab ω s = Sum.inl ∘ pack lab (f.fleet lab a p))
    (line : f.bus.Line (suffix s ω) (hubs lab a p) a (f.init lab a p) z T)
    (links : Network f.design.act (f.design.start ∘ lab) f.mask ω B H)
    (size : n ≤ 2*(hubs lab a p).card) (cost : s+T ≤ H) : Strong (hubs lab a p) (suffix s ω) B T := by
  refine Calendar.stable links size ?_ cost
  intro t le; change f.mask (f.config lab ω (s+t)) = _
  rw [f.observed start line t le,f.full]
  ext i; simp [(line.tracks le).relay]

end PopRAM.Boot.Factory

set_option autoImplicit false
namespace PopRAM.Boot.Factory
open Release Calendar Finset Drift Fine
variable {n u v w s T B H r : ℕ} {Q C R : Type} (f : Factory u v Q C R)
    {lab : Fin n → Option (Fin u)} {a : Fin n} {p : Fin n → Option ℕ} {ω : ℕ → Pair n}
    {z : ℕ → Fin n → Frame Q C R} {δ : ℝ} {c : Scale δ}

structure Survey (n : ℕ) where
  hire : (Fin n → f.Site) → Fin n → Recruit.Tag
  load : (Fin n → f.Site) → Fin n → Leveling.Load

def showAt (lab : Fin n → Option (Fin u)) (z : Fin n → Frame Q C R) : Fin n → f.Site := Sum.inl ∘ pack lab z

structure Checked (survey : f.Survey n) (lab : Fin n → Option (Fin u)) (a : Fin n) (p : Fin n → Option ℕ)
    (ω : ℕ → Pair n) (z : ℕ → Fin n → Frame Q C R) (T B r : ℕ) : Prop where
  line : f.bus.Line ω (hubs lab a p) a (f.init lab a p) z T
  links : Strong (hubs lab a p) ω B T
  pace : Limit ω r B T
  hired : ∀ t ≤ T, let d := survey.hire (f.showAt lab (z t));
    Recruit.Plenty d → ∀ i, run Recruit.take d (suffix t ω) B i ≠ .need
  mixed : ∀ t ≤ T, let d := survey.load (f.showAt lab (z t));
    Leveling.Fit d → Leveling.Close (run Leveling.mix d (suffix t ω) B)

theorem checked {survey : f.Survey n} {hn : 8 ≤ n}
    (start : f.config lab ω s = f.showAt lab (f.fleet lab a p))
    (line : f.bus.Line (suffix s ω) (hubs lab a p) a (f.init lab a p) z T)
    (tests : c.Tests hn w H f.design.act (f.design.start ∘ lab) f.mask survey.hire survey.load ω)
    (size : n ≤ 2*(hubs lab a p).card) (cost : s+T ≤ H) :
    f.Checked survey lab a p (suffix s ω) z T (c.block n w) c.r := by
  have same (t) (le : t ≤ T) : run f.design.act (f.design.start ∘ lab) ω (s+t) = f.showAt lab (z t) :=
    f.observed start line t le
  have sub (t) : suffix t (suffix s ω) = suffix (s+t) ω := by funext i; simp [suffix,Nat.add_assoc]
  refine ⟨line,f.network start line tests.links size cost,?_,?_,?_⟩
  · intro j le i
    have eq : shiftBy j (suffix s ω) = shiftBy (s+j) ω := by funext t; simp [shiftBy,suffix,Nat.add_assoc]
    rw [eq]; exact tests.pace (s+j) (by omega) i
  · intro j le; dsimp only; rw [←same j le,sub]
    intro plenty i e; exact tests.copies (s+j) (by omega) plenty ⟨i,e⟩
  intro j le; dsimp only; rw [←same j le,sub]
  intro fit; exact of_not_not (tests.mix (s+j) (by omega) fit)

end PopRAM.Boot.Factory

set_option autoImplicit false
namespace PopRAM.Release.Bus
open Wire
variable {n T : ℕ} {Q C R : Type} {b : Bus Q C R} {ω : ℕ → Pair n}
    {z : ℕ → Fin n → Frame Q C R} {a : Fin n} {A : Finset (Fin n)} {init : Fin n → Q}

theorem Line.extend (h : b.Line ω A a init z T) {x y}
    (ok : b.act (z T (ω T).1.1) (z T (ω T).1.2) = some (x,y)) :
    ∃ z', b.Line ω A a init z' (T+1) := by
  let z' := Function.update z (T+1) (replace (z T) (ω T) x y)
  have e (j) (le : j ≤ T) : z' j = z j := Function.update_of_ne (by omega) ..
  refine ⟨z',?_,h.mem,h.other,(e _ (Nat.zero_le _)).trans h.start⟩
  intro t lt; rw [e t (by omega)]
  rcases Nat.lt_succ_iff_lt_or_eq.mp lt with l|rfl
  · rw [e (t+1) l]; exact h.path t l
  exact ⟨x,y,ok,Function.update_self ..⟩

end PopRAM.Release.Bus
namespace PopRAM.Boot.Factory
open Release Calendar Finset Drift
variable {n u v w s T B H r : ℕ} {Q C R : Type} (f : Factory u v Q C R)
    {lab : Fin n → Option (Fin u)} {a : Fin n} {p : Fin n → Option ℕ} {ω : ℕ → Pair n}
    {z : ℕ → Fin n → Frame Q C R} {δ : ℝ} {c : Scale δ}

def unblocked (survey : f.Survey n) (lab : Fin n → Option (Fin u)) (B r : ℕ) :=
  ∀ a p, Assign lab a f.slots p → ∀ ω z t, t < f.bus.duration B → f.Checked survey lab a p ω z t B r →
    ∃ x y, f.bus.act (z t (ω t).1.1) (z t (ω t).1.2) = some (x,y)

theorem extend {survey : f.Survey n} {hn : 8 ≤ n}
    (start : f.config lab ω s = f.showAt lab (f.fleet lab a p))
    (tests : c.Tests hn w H f.design.act (f.design.start ∘ lab) f.mask survey.hire survey.load ω)
    (supply : f.enough lab a) (ok : Assign lab a f.slots p)
    (safe : f.unblocked survey lab (c.block n w) c.r)
    (cost : s+T ≤ H) (due : T ≤ f.bus.duration (c.block n w)) :
    ∃ z, f.Checked survey lab a p (suffix s ω) z T (c.block n w) c.r := by
  obtain ⟨size,other⟩ := f.many (by omega) supply ok
  suffices ∃ z, f.bus.Line (suffix s ω) (hubs lab a p) a (f.init lab a p) z T by
    obtain ⟨z,line⟩ := this; exact ⟨z,f.checked start line tests size cost⟩
  induction T with
  | zero => exact ⟨fun _ => f.fleet lab a p,fun t lt => (Nat.not_lt_zero _ lt).elim,mem_insert_self ..,other,rfl⟩
  | succ t ih =>
    obtain ⟨z,line⟩ := ih (by omega) (by omega)
    obtain ⟨x,y,next⟩ := safe a p ok _ z t due (f.checked start line tests size (by omega))
    exact line.extend next

end PopRAM.Boot.Factory

set_option autoImplicit false
namespace PopRAM.Boot.Factory
open Release Toss Coding
variable {n u v : ℕ} {Q C R D : Type} (f : Factory u v Q C R)

abbrev Letters (D : Type) := (Option (Fin u) × Ballot.Seat f.width f.width) ⊕
  (Option (Fin u) × Fin f.span) ⊕ Fin f.slots ⊕ D

def decode (read : D → Option (Fin u) × Frame Q C R) : f.Letters D → f.Site
  | .inl (i,x) => f.app.place i x
  | .inr (.inl (i,k)) => .inl (f.entry i true k.val)
  | .inr (.inr (.inl k)) => .inl (cell none (f.station none (some k.val)))
  | .inr (.inr (.inr d)) => .inl (cell (read d).1 (read d).2)

variable (read : D → Option (Fin u) × Frame Q C R)

theorem seed (i) : ∃ d, f.decode read d = f.design.start i :=
  ⟨.inl (i,Ballot.encode f.width f.width Meter.seed (Ballot.beginVote i.isNone)),rfl⟩

variable [Fintype D]

noncomputable def book := Design.image (d := f.design) (f.decode read) (f.seed read)

theorem member {X : Type} {design : Design u v X} (code : D → X) (init : ∀ i, ∃ d, code d = design.start i) (x : X) :
    x ∈ (Design.image (d := design) code init).words ↔ ∃ d, code d = x := by
  classical
  simp [Design.image]

theorem fits (x : f.Site) (d) (eq : f.decode read d = x) : x ∈ (f.book read).words := by
  classical
  exact (member (design := f.design) _ (f.seed read) x).mpr ⟨d,eq⟩

theorem clean (x) (inBook : (Sum.inl x : f.Site) ∈ (f.book read).words) : x.stage ≠ .broken := by
  classical
  obtain ⟨d,e⟩ := (member (design := f.design) _ (f.seed read) _).mp inBook
  rcases d with ⟨i,b|q⟩|⟨i,k⟩|k|d
  · cases b <;> simp [decode,App.place,app] at e <;> subst x <;> simp [entry,new]
  · simp [decode,App.place] at e
  all_goals simp only [decode,Sum.inl.injEq] at e; subst x; simp [entry,cell]

theorem capacity : Fintype.card (f.book read).protocol.Q ≤ u+1+
    ((u+1)*(2+(f.width+1)*(f.width*Fintype.card Ballot)) + ((u+1)*f.span+(f.slots+Fintype.card D))) := by
  apply le_trans (Design.size (d := f.design) (f.decode read) (f.seed read))
  simp [Letters,Ballot.Seat]

theorem fitsEntry (i b k) (le : k < f.span) : (Sum.inl (f.entry i b k) : f.Site) ∈ (f.book read).words := by
  cases b
  · exact f.fits read _ (.inl (i,.inl false)) rfl
  exact f.fits read _ (.inr (.inl (i,⟨k,le⟩))) rfl

theorem early {lab : Fin n → Option (Fin u)} {a : Fin n} {x : Fin n → f.Site}
    (h : f.young lab x ∨ f.building lab a x) (i) : x i ∈ (f.book read).words := by
  rcases h with before|⟨k,le,p,old,rfl⟩
  · rcases before i with ⟨y,eq⟩|⟨b,k,lt,eq⟩
    · exact f.fits read _ (.inl (lab i,.inr y)) eq.symm
    rw [eq]; exact f.fitsEntry read _ _ _ (by unfold span; omega)
  rw [Function.comp_apply]
  by_cases ia : i = a
  · subst i; rw [f.leaderAt,if_pos le]; exact f.fitsEntry read _ _ _ le
  rw [f.workerAt ia]; cases e : p i with
  | none => exact f.fits read _ (.inl (lab i,.inl false)) (by simp [decode,App.place,app,entry,new,cell,station,body,Bus.start])
  | some j =>
    obtain ⟨_,blank,lt⟩ := old.used _ _ e
    rw [blank]; exact f.fits read _ (.inr (.inr (.inl ⟨j,lt.trans_le (min_le_right ..)⟩))) rfl

end PopRAM.Boot.Factory

set_option autoImplicit false
namespace PopRAM.Boot.Factory
open Release Calendar Finset Drift
variable {n u v w H : ℕ} {Q C R D : Type} (f : Factory u v Q C R)
    {lab : Fin n → Option (Fin u)} {goal : Fin v → ℕ} {ω : ℕ → Pair n}
    {δ η : ℝ} {c : Scale δ} {survey : f.Survey n} {read : D → Option (Fin u) × Frame Q C R}

def covered (survey : f.Survey n) (read : D → Option (Fin u) × Frame Q C R)
    (lab : Fin n → Option (Fin u)) (B r : ℕ) := ∀ a p, Assign lab a f.slots p →
    ∀ ω z, f.Checked survey lab a p ω z (f.bus.duration B) B r → ∀ t ≤ f.bus.duration B, ∀ i,
      ∃ d, read d = (lab i,z t i)

def time (n B : ℕ) := f.deadline n B + f.bus.duration B

variable [Fintype D]

theorem timely {hn : 8 ≤ n} (hd : 0 < f.width) (width : f.width = c.width w)
    (has : ∃ i, lab i = none) (space : ∀ a, lab a = none → f.enough lab a)
    (valid : f.trustworthy lab goal) (safe : f.unblocked survey lab (c.block n w) c.r)
    (fit : f.covered survey read lab (c.block n w) c.r)
    (cost : f.time n (c.block n w) ≤ H)
    (tests : c.Tests hn w H f.design.act (f.design.start ∘ lab) f.mask survey.hire survey.load ω) :
    (f.book read).timely lab goal H ω := by
  unfold time at cost
  have g := tests.vote; rw [←width] at g
  obtain ⟨a,s,blank,lo,early,p,ok,start⟩ := f.startup hd (by omega) has space g (by omega) tests.links
  let T := f.bus.duration (c.block n w)
  have cap : s+T ≤ H := by unfold T; omega
  obtain ⟨z,h⟩ := f.extend start tests (space a blank) ok safe cap le_rfl
  have done := h.line.finish h.links le_rfl le_rfl
  refine ⟨s+T,cap,?_,?_⟩
  · change f.config lab ω (s+T) ∈ _
    rw [f.observed start h.line T le_rfl]
    exact f.correct (f.busDone valid ok (h.line.secure le_rfl) done)
  intro t ht i; change f.config lab ω t i ∈ _
  rcases lt_or_ge t s with l|l
  · exact f.early read (early t l) i
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  have le : j ≤ T := by omega
  rw [f.observed start h.line j le]
  obtain ⟨d,e⟩ := fit _ _ ok _ z h j le i
  exact f.fits read _ (.inr (.inr (.inr d))) (by simp [decode,e,pack])

noncomputable def contract (c : Scale (η+11)) (survey : f.Survey n) (read : D → Option (Fin u) × Frame Q C R)
    (hn : 144 ≤ n) (size : Scale.Sized n w) (horizon : H+1 ≤ n^7)
    (hd : 0 < f.width) (width : f.width = c.width w)
    (has : ∃ i, lab i = none) (space : ∀ a, lab a = none → f.enough lab a)
    (valid : f.trustworthy lab goal) (safe : f.unblocked survey lab (c.block n w) c.r)
    (fit : f.covered survey read lab (c.block n w) c.r)
    (cost : f.time n (c.block n w) ≤ H) (budget : f.bound n + n*(f.width*(f.width+1)) + 1 ≤ n^8) :
    (f.book read).Contract lab goal w H (n^8) η where
  large := hn
  size := size
  horizon := horizon
  scale := c
  mask := f.mask
  hire := survey.hire
  load := survey.load
  timely := fun _ => f.timely hd width has space valid safe fit cost
  invariant := Reachable f.design.act (f.design.start ∘ lab)
  start := .refl
  rank := f.rank
  cap := (f.limit _).trans budget
  success := f.target goal
  terminal := f.sound (f.book read) (f.clean read) goal
  drift := f.gauge hd (by omega) has (f.single (fun i e => f.stock lab i (by omega) (space i e)) valid)

end PopRAM.Boot.Factory

set_option autoImplicit false
namespace PopRAM.Boot
open Finset Slow
variable {n u v m w b c : ℕ}

def blanks (lab : Fin n → Option (Fin u)) := univ.filter fun i => lab i = none

theorem population {lab : Fin n → Option (Fin u)} {k : Fin u → ℕ} (h : HasCounts lab k) :
    (blanks lab).card + ∑ i, k i = n := by
  have all : (∑ i, (labels lab).count i) = n := by
    rw [Multiset.sum_count_eq_card (by simp),labels,Multiset.card_map]; simp
  rw [Fintype.sum_option] at all
  simp_rw [counts lab k h] at all
  have eq : (labels lab).count none = (blanks lab).card := by
    rw [labels,Multiset.count_eq_card_filter_eq,Multiset.filter_map,Multiset.card_map]
    have e : univ.filter ((none = ·) ∘ lab) = blanks lab := by ext; simp [blanks,eq_comm]
    exact congrArg Finset.card e
  rwa [eq] at all

theorem vacancy {lab : Fin n → Option (Fin u)} {a : Fin n} (blank : lab a = none) :
    (available lab a (fun _ => none)).card + 1 = (blanks lab).card := by
  have e : available lab a (fun _ => none) = (blanks lab).erase a := by ext; simp [available,blanks]
  rw [e]; exact card_erase_add_one (by simp [blanks,blank])

theorem supply (P : PProgram) (hc : 2 ≤ c) (cap : b+1 ≤ P.rho' w * w)
    {k : Fin (P.TR w) → ℕ} (ok : k ∈ P.adm w)
    {lab : Fin (P.nPop c w) → Option (Fin (P.TR w))} (count : HasCounts lab k) :
    P.nPop c w + 2*b + 2 + 2*(P.TP w * 2^(w-1)) ≤ 2*(blanks lab).card := by
  have small := sumBound k (P.adm_lt w k ok)
  have all := population count
  have price : 2 * ((P.TR w + P.TP w + 1) * 2^w + P.rho' w * w) ≤ P.nPop c w := Nat.mul_le_mul_right _ hc
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le w 1)
  have e : P.TR w*2^(w-1) + P.TP w*2^(w-1) ≤ (P.TR w + P.TP w + 1)*2^w := by
    rw [←Nat.add_mul]; exact Nat.mul_le_mul (Nat.le_succ _) le
  omega

namespace Factory
variable {Q C R : Type} (P : PProgram) (f : Factory (P.TR w) (P.TP w) Q C R)

theorem provision (hc : 2 ≤ c) (cap : f.slots+1 ≤ P.rho' w*w) {k : Fin (P.TR w) → ℕ} (ok : k ∈ P.adm w)
    {lab : Fin (P.nPop c w) → Option (Fin (P.TR w))} (count : HasCounts lab k) :
    (∃ i, lab i = none) ∧ ∀ a, lab a = none → f.enough lab a := by
  have e := supply P hc cap ok count
  obtain ⟨i,mem⟩ := card_pos.mp (show 0 < (blanks lab).card by omega)
  exact ⟨⟨i,(mem_filter.mp mem).2⟩,fun a ha => by have := vacancy ha; unfold enough; omega⟩

end Factory
end PopRAM.Boot

set_option autoImplicit false
namespace PopRAM.Boot.Factory
open Calendar
variable {n u v w B S d m : ℕ} {Q C R : Type} (f : Factory u v Q C R)

theorem inside (hn : 2 ≤ n) (big : n ≤ B) :
    f.bound n + n*(f.width*(f.width+1)) + 1 ≤ f.time n B := by
  have e : f.bus.last ≤ f.bus.limit := Nat.le_mul_of_pos_right _ f.bus.pos
  have slot := Nat.mul_le_mul_left f.span big
  have bus := Nat.mul_le_mul_left f.bus.limit big
  have mem := Nat.mul_le_mul_right n e
  unfold time bound deadline budget Release.Bus.duration
  nlinarith

theorem costTime (hn : 2 ≤ n) (hw : 1 ≤ w) (pos : 1 ≤ S) (width : f.width ≤ m*w)
    (slots : f.slots ≤ m*w*S) (limit : f.bus.limit ≤ m*w*S) (block : B ≤ m*n*w) :
    f.time n B + 1 ≤ (5*m*m+5*m+1)*n*w^2*S := by
  have big := Nat.le_mul_of_pos_right (m*w) pos
  have len : f.span ≤ (2*m+1)*w*S := by
    have h : 1 ≤ w*S := Nat.mul_pos hw pos
    unfold span; nlinarith
  have ticks : f.width+1 ≤ (m+1)*w*S := by
    have h : 1 ≤ w*S := Nat.mul_pos hw pos
    nlinarith
  have keep : m*n*w ≤ m*n*w^2*S := by
    rw [pow_two,←mul_assoc (m*n) w w]; exact (Nat.le_mul_of_pos_right _ hw).trans (Nat.le_mul_of_pos_right _ pos)
  have one : 1 ≤ n*w^2*S := Nat.mul_pos (Nat.mul_pos (by omega) (pow_pos hw _)) pos
  unfold time deadline Release.Bus.duration
  calc
    _ ≤ n*(m*w*((m+1)*w*S)) + m*n*w^2*S + (2*m+1)*w*S*(m*n*w) +
        (m*w*S*(2*(m*n*w))+2*(m*n*w^2*S)) + n*w^2*S := by
          have e := block.trans keep; gcongr
    _ = _ := by ring

theorem small {P : PProgram} {K A H : ℕ} (hw : 0 < w) (hn : 2 ≤ n)
    (low : w ≤ n) (high : P.T w ≤ A*n) (large : K*A ≤ n) (e : H+1 ≤ K*n*w^2*P.S w) :
    H+1 ≤ n^7 := by
  have s : P.S w ≤ A*n*w := by
    apply le_trans _ (Nat.mul_le_mul_right _ high); unfold PProgram.T PProgram.S
    nlinarith [Nat.le_mul_of_pos_right (P.TRAM w) hw,Nat.le_mul_of_pos_right (P.TP w) hw]
  calc
    H+1 ≤ K*n*w^2*P.S w := e
    _ ≤ K*n*n^2*(A*n*n) := by gcongr; exact s.trans (Nat.mul_le_mul_left _ low)
    _ = (K*A)*n^5 := by ring
    _ ≤ n^2*n^5 := Nat.mul_le_mul_right _ (large.trans (Nat.le_self_pow (by decide) n))
    _ = n^7 := by ring

end PopRAM.Boot.Factory

set_option autoImplicit false
namespace PopRAM.Boot.Factory
open Toss Calendar Release
variable {u v w S m ρ : ℕ} {Q C R D : Type} [Fintype D] (f : Factory u v Q C R)

def alphabet (m : ℕ) := 6 + m*m*Fintype.card Ballot + m*Fintype.card Ballot + 3*m

theorem price (read : D → Option (Fin u) × Frame Q C R) (hw : 1 ≤ w) (hs : 1 ≤ S)
    (labels : u+1 ≤ ρ) (short : u+1 ≤ S) (width : f.width ≤ m*w)
    (slots : f.slots ≤ ρ*w) (size : Fintype.card D ≤ m*(ρ+w)*w*S) :
    Fintype.card (f.book read).protocol.Q ≤ alphabet m*(ρ+w)*w*S := by
  let Z := (ρ+w)*w*S
  let p := Fintype.card Ballot
  have tick : f.width+1 ≤ (m+1)*w := by nlinarith
  have base : ρ*w ≤ Z := (Nat.mul_le_mul_right _ (Nat.le_add_right ρ w)).trans (Nat.le_mul_of_pos_right _ hs)
  have l : u+1 ≤ Z := labels.trans ((Nat.le_mul_of_pos_right _ hw).trans base)
  have e : (u+1)*((f.width+1)*(f.width*p)) ≤ (m+1)*m*p*Z := by
    calc
      _ ≤ S*((m+1)*(ρ+w)*(m*w*p)) := by
        have b := tick.trans (Nat.mul_le_mul_left (m+1) (Nat.le_add_left w ρ)); gcongr
      _ = _ := by unfold Z; ring
  have span : f.span ≤ (m+2)*(ρ+w)*w := by
    have h := Nat.le_mul_of_pos_left w (show 0<ρ+w by omega)
    have s := Nat.mul_le_mul_right w (Nat.le_add_right ρ w)
    unfold span; nlinarith [Nat.mul_le_mul_left m h]
  have held : (u+1)*f.span ≤ (m+2)*Z := (Nat.mul_le_mul short span).trans_eq (by unfold Z; ring)
  have d : Fintype.card D ≤ m*Z := by simpa [Z,mul_assoc] using size
  apply (f.capacity read).trans
  change u+1+((u+1)*(2+(f.width+1)*(f.width*p)) + ((u+1)*f.span+(f.slots+Fintype.card D))) ≤ _
  rw [Nat.mul_add (u+1) 2]
  calc
    _ ≤ Z + (Z*2+(m+1)*m*p*Z + ((m+2)*Z+(Z+m*Z))) := by
      have a := slots.trans base; gcongr
    _ = (6+m*m*p+m*p+2*m)*Z := by ring
    _ ≤ alphabet m*(ρ+w)*w*S := by
      unfold Z alphabet p; simp only [←mul_assoc]; gcongr; omega

end PopRAM.Boot.Factory

set_option autoImplicit false
namespace PopRAM.Boot
open Calendar Coding

/-- The release program chooses neither the labelling nor the input. The last
three fields are semantic checks: terminal replay, progress on timely prefixes,
and finite code coverage for the timely computation. -/
structure Blueprint (P : PProgram) (c w m : ℕ) {δ : ℝ} (scale : Scale δ) where
  Q : Type
  C : Type
  R : Type
  D : Type
  [finite : Fintype D]
  f : Factory (P.TR w) (P.TP w) Q C R
  survey : f.Survey (P.nPop c w)
  read : D → Option (Fin (P.TR w)) × Release.Frame Q C R
  width : f.width = scale.width w
  memory : f.slots+1 ≤ P.rho' w*w
  duration : f.bus.limit ≤ m*w*P.S w
  states : Fintype.card D ≤ m*(P.rho' w+w)*w*P.S w
  works : ∀ k ∈ P.adm w, ∀ lab : Fin (P.nPop c w) → Option (Fin (P.TR w)), HasCounts lab k →
    f.trustworthy lab (P.out w k) ∧ f.unblocked survey lab (scale.block (P.nPop c w) w) scale.r ∧
    f.covered survey read lab (scale.block (P.nPop c w) w) scale.r

attribute [instance] Blueprint.finite

namespace Blueprint
variable {P : PProgram} {c w m A K N : ℕ} {η : ℝ} {scale : Scale (η+11)}

def uniform (m : ℕ) := Factory.alphabet m + (5*m*m+5*m+1)

theorem kit (b : Blueprint P c w m scale) (hc : 2 ≤ c) (hw : 0 < w) (size : Scale.Sized (P.nPop c w) w)
    (hn : 144 ≤ P.nPop c w) (high : P.T w ≤ A*P.nPop c w) (large : uniform N*A ≤ P.nPop c w)
    (ρ : P.rho' w ≤ N*P.S w) (k : scale.K ≤ N) (l : scale.L ≤ N) (j : m ≤ N) :
    Nonempty (Kit P c w (uniform N) η) := by
  let n := P.nPop c w
  let f := b.f
  let B := scale.block n w
  have pos : 1 ≤ P.S w := by unfold PProgram.S; have := P.tram_pos w; omega
  have n2 : 2 ≤ n := by unfold n; omega
  have hd : 0 < f.width := by rw [show f.width = _ from b.width]; exact Nat.mul_pos scale.positive.2.1 hw
  have width : f.width ≤ N*w := b.width.trans_le (Nat.mul_le_mul_right _ l)
  have base : n ≤ B := Nat.le_mul_of_pos_right _ (Nat.mul_pos scale.positive.1 hw)
  have blocks : B ≤ N*n*w := by unfold B Scale.block; rw [←mul_assoc,mul_comm n]; gcongr
  have mem : f.slots ≤ P.rho' w*w := (Nat.le_succ _).trans b.memory
  have slots : f.slots ≤ N*w*P.S w := mem.trans ((Nat.mul_le_mul_right _ ρ).trans_eq (by ring))
  have duration : f.bus.limit ≤ N*w*P.S w := b.duration.trans (by gcongr)
  have time : f.time n B + 1 ≤ uniform N*n*w^2*P.S w :=
    (f.costTime n2 hw pos width slots duration blocks).trans (by gcongr; exact Nat.le_add_left _ _)
  have states : Fintype.card b.D ≤ N*(P.rho' w+w)*w*P.S w := b.states.trans (by gcongr)
  have short : P.TR w+1 ≤ P.S w := by
    have := Nat.le_mul_of_pos_right (P.TR w) hw; have := P.tram_pos w; unfold PProgram.S; omega
  have card := f.price b.read hw pos (show P.TR w+1 ≤ P.rho' w by unfold PProgram.rho'; omega) short width mem states
  have horizon := Factory.small hw n2 ((Nat.lt_two_pow_self (n := w)).le.trans size.low) high large time
  refine ⟨f.Site,f.design,f.book b.read,card.trans (by gcongr; exact Nat.le_add_right _ _),_,time,?_⟩
  intro input ok lab count
  obtain ⟨has,space⟩ := Factory.provision P f hc b.memory ok count
  obtain ⟨valid,safe,fit⟩ := b.works input ok lab count
  have cap := f.inside n2 base
  have small : n^7 ≤ n^8 := Nat.pow_le_pow_right (by omega) (by decide)
  exact ⟨f.contract scale b.survey b.read hn size horizon hd b.width has space valid safe fit le_rfl
    (cap.trans ((Nat.le_succ _).trans (horizon.trans small)))⟩

end Blueprint
end PopRAM.Boot

set_option autoImplicit false
namespace PopRAM.Boot
open Calendar Coding

/-- What remains to be supplied by the RAM interpreter. -/
def Ready (P : PProgram) := ∀ c : ℕ, 2 ≤ c → ∀ η : ℝ, 0 < η → ∀ scale : Scale (η+11),
    ∃ m w₀ : ℕ, ∀ w ≥ w₀, Nonempty (Blueprint P c w m scale)

theorem built {P : PProgram} (h : Ready P) : Built P := by
  intro c hc η pos
  obtain ⟨scale⟩ := choose (η+11) (by linarith)
  obtain ⟨m,w₀,make⟩ := h c hc η pos scale
  obtain ⟨A,w₁,enough⟩ := Slow.resources P hc
  obtain ⟨d,base⟩ := P.rho_le
  let N := m+scale.L+scale.K+d+5
  refine ⟨Blueprint.uniform N,w₀+w₁+144+Blueprint.uniform N*A,?_⟩
  intro w hw
  obtain ⟨b⟩ := make w (by omega)
  obtain ⟨room,high⟩ := enough w (by omega)
  have width := room.width
  have low : 2^w ≤ P.nPop c w := by
    apply (Nat.le_mul_of_pos_left _ (show 0 < P.TR w+P.TP w+1 by omega)).trans
    exact (Nat.le_add_right _ (P.rho' w*w)).trans (Nat.le_mul_of_pos_left _ (by omega))
  have le : w ≤ 2^w := Nat.lt_two_pow_self.le
  have size : Scale.Sized (P.nPop c w) w := ⟨by omega,low,room.fits⟩
  have ρ : P.rho' w ≤ N*P.S w := by
    have e := Nat.le_mul_of_pos_right (P.TR w) (show 0 < w by omega)
    have enough : P.TR w + P.TRAM w + P.TP w ≤ P.S w := by unfold PProgram.S; omega
    have cost := (base w).trans (Nat.mul_le_mul_left d enough)
    have pos := P.tram_pos w
    have pad : P.TR w + P.TP w + 4 ≤ 5*P.S w := by omega
    calc
      _ ≤ (d+5)*P.S w := by unfold PProgram.rho'; rw [Nat.add_mul]; omega
      _ ≤ N*P.S w := Nat.mul_le_mul_right _ (by unfold N; omega)
  exact Blueprint.kit b hc (by omega) size (by omega) high (by omega : Blueprint.uniform N*A ≤ P.nPop c w)
    ρ (by unfold N; omega) (by unfold N; omega) (by unfold N; omega)

end PopRAM.Boot

set_option autoImplicit false
namespace PopRAM.Release.Bus.Line
open Calendar Finset
variable {n : ℕ} {Q C R : Type} {b : Bus Q C R} {ω : ℕ → Pair n}
    {z : ℕ → Fin n → Frame Q C R} {T t s B r k j : ℕ} {a : Fin n} {A : Finset (Fin n)} {init : Fin n → Q}
    (line : b.Line ω A a init z T)
include line

theorem rise (lo : s ≤ t) (hi : t ≤ T) (i) : (z s i).cell.epoch ≤ (z t i).cell.epoch := by
  induction t,lo using Nat.le_induction with
  | base => exact le_rfl
  | succ t lo ih => exact (ih (by omega)).trans (line.path.forward hi i).1.2.2

theorem onset (le : t ≤ T) (atT : (z t a).cell.epoch = j) :
    ∃ s ≤ t, Began (ideal A a ω) a b.stride j s ∧ ∀ u, s ≤ u → u ≤ t → (z u a).cell.epoch = j := by
  have seg := idealClock A a line.mem ω T
  have bound : j ≤ b.last := atT.symm.trans_le ((line.secure le).valid.bounded _).2
  have h : ∃ x, j*b.stride ≤ ideal A a ω x a := ⟨t,(line.epoch le j bound).mp atT.ge⟩
  let s := Nat.find h
  have hi : s ≤ t := Nat.find_min' h ((line.epoch le j bound).mp atT.ge)
  have low : j*b.stride ≤ ideal A a ω s a := Nat.find_spec h
  have before (u) (lt : u < s) : ideal A a ω u a < j*b.stride := lt_of_not_ge (Nat.find_min h lt)
  refine ⟨s,hi,⟨le_antisymm ?_ low,before⟩,?_⟩
  · cases e : s with
    | zero => exact Nat.zero_le _
    | succ x => have one := seg.one x (by omega); have := before x (by omega); omega
  intro u l q
  exact le_antisymm ((line.rise q le a).trans_eq atT)
    (((line.epoch (hi.trans le) _ bound).mpr low).trans (line.rise l (q.trans le) a))

theorem slack (limit : Limit ω r B T) (start : Began (ideal A a ω) a b.stride j s)
    (enough : k*r < b.stride) (lo : s ≤ t) (hi : t ≤ T) (len : t ≤ s+k*B) :
    (z t a).cell.epoch ≤ j := by
  by_contra! bad
  have bound := bad.trans_le ((line.secure hi).valid.bounded a).2
  have fast := (line.epoch hi (j+1) bound).mp bad
  exact (not_lt_of_ge fast) ((idealClock A a line.mem ω T).slack limit start enough lo hi hi len).2

theorem top (le : t ≤ T) (i) : (z t i).cell.epoch ≤ (z t a).cell.epoch := by
  obtain ⟨_,record⟩ := (line.secure le).history; exact record.top i

end PopRAM.Release.Bus.Line

set_option autoImplicit false
namespace PopRAM.Release.Bus
open Wire
variable {Q C R : Type} {b : Bus Q C R} {x y u v : Frame Q C R} {k : ℕ}

theorem passed {x y : Node Q} {c : C} (h : b.toEngine.visit x k c = some y) : k < b.due y ∧ b.due x ≤ b.due y := by
  unfold Engine.visit at h; split at h
  · rename_i early; cases h; exact ⟨early,le_rfl⟩
  split at h
  · rename_i on; obtain ⟨t,_,rfl⟩ := Option.map_eq_some_iff.mp h
    have l : k < b.due ⟨k,t⟩ := b.later ⟨k,t⟩
    exact ⟨l,on.symm.trans_le l.le⟩
  contradiction

def Steady (b : Bus Q C R) := ∀ k x y,
  b.due ⟨k,x⟩ ≤ b.due ⟨k,(b.pair k x y).1⟩ ∧ b.due ⟨k,y⟩ ≤ b.due ⟨k,(b.pair k x y).2⟩

theorem ChangeDue (steady : b.Steady) (h : b.wire.Change x y u v) :
    b.due x.cell ≤ b.due u.cell ∧ b.due y.cell ≤ b.due v.cell := by
  have quiet {i j} (e : b.wire.Quiet i j) : b.due i.cell ≤ b.due j.cell :=
    (congrArg b.due (show j.cell = i.cell from e.1)).symm.le
  cases h with
  | quiet l r => exact ⟨quiet l,quiet r⟩
  | publish _ _ h _ q => exact ⟨(passed (b.wire.listen _ _ _ _ h)).2,quiet q⟩
  | push _ _ h q => exact ⟨quiet q,(passed (b.wire.listen _ _ _ _ h)).2⟩
  | pull _ _ h q => exact ⟨(passed (b.wire.listen _ _ _ _ h)).2,quiet q⟩
  | meet l r e g _ =>
    simp only [wire] at l r e g
    rw [e,g]; convert steady x.cell.epoch x.cell.body y.cell.body using 2 <;> simp [l,r] <;> rw [←r]

theorem nextDue (steady : b.Steady) (h : b.act x y = some (u,v)) :
    b.due x.cell ≤ b.due u.cell ∧ b.due y.cell ≤ b.due v.cell := by
  obtain ⟨⟨s,t⟩,e,eq⟩ := Option.map_eq_some_iff.mp h; cases eq
  exact ChangeDue (u := s) (v := t) steady (b.lawful e)

theorem relayMeet (h : b.act x y = some (u,v)) (p : x.relay = true) (q : y.relay = true)
    (free : y.leader = false) (late : y.cell.epoch < x.cell.epoch) (same : u.cell.epoch = x.cell.epoch) :
    x.cell.epoch < b.due v.cell := by
  obtain ⟨⟨s,t⟩,e,eq⟩ := Option.map_eq_some_iff.mp h; cases eq
  change s.cell.epoch = _ at same
  simp only [route,p,q,free,Bool.not_false,Bool.and_false,Bool.false_eq_true,late,true_and,
    show ¬(x.cell.epoch = b.last ∧ y.cell.epoch = b.last) by omega,if_false,if_true] at e
  split at e
  · obtain ⟨z,_,o⟩ := Option.bind_eq_some_iff.mp e; split at o
    · cases o; omega
    contradiction
  obtain ⟨c,_,o⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨z,send,eq⟩ := Option.map_eq_some_iff.mp o; cases eq
  exact (passed (b.wire.listen _ _ _ _ send)).1

theorem passiveMeet (h : b.act x y = some (u,v)) (p : x.relay = false) (q : y.relay = true)
    (free : x.leader = false) (late : x.cell.epoch < y.cell.epoch) : y.cell.epoch < b.due u.cell := by
  obtain ⟨⟨s,t⟩,e,eq⟩ := Option.map_eq_some_iff.mp h; cases eq
  simp only [route,p,q,free,Bool.not_false,Bool.false_and,Bool.false_eq_true,late,true_and,false_and,
    show ¬(x.cell.epoch = b.last ∧ y.cell.epoch = b.last) by omega,if_false,if_true] at e
  obtain ⟨c,_,o⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨z,send,eq⟩ := Option.map_eq_some_iff.mp o; cases eq
  exact (passed (b.wire.listen _ _ _ _ send)).1

end PopRAM.Release.Bus

set_option autoImplicit false
namespace PopRAM.Release.Bus.Line
open Calendar Wire Finset
variable {n : ℕ} {Q C R : Type} {b : Bus Q C R} {ω : ℕ → Pair n}
    {z : ℕ → Fin n → Frame Q C R} {T t s B j : ℕ} {a : Fin n} {A : Finset (Fin n)} {init : Fin n → Q}
    (line : b.Line ω A a init z T)
include line

theorem later (steady : b.Steady) (lo : s ≤ t) (hi : t ≤ T) (i) : b.due (z s i).cell ≤ b.due (z t i).cell := by
  induction t,lo using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ prev =>
    apply (prev (by omega)).trans
    obtain ⟨u,v,h,e⟩ := line.path t hi; rw [e]
    by_cases l : i = (ω t).1.1
    · subst i; rw [Wire.left]; exact (nextDue steady h).1
    by_cases r : i = (ω t).1.2
    · subst i; rw [Wire.right]; exact (nextDue steady h).2
    rw [restore _ _ _ _ _ l r]

theorem wave (lt : t < T) (old : (z t a).cell.epoch = j) (new : (z (t+1) a).cell.epoch = j)
    (l : (ω t).1.1 ∈ A) (r : (ω t).1.2 ∈ A) (got : j ≤ (z t (ω t).1.1).cell.epoch)
    (eager : b.due (z (t+1) (ω t).1.2).cell ≤ (z (t+1) (ω t).1.2).cell.epoch+1) :
    j ≤ (z (t+1) (ω t).1.2).cell.epoch := by
  have c := line.tracks lt.le
  by_cases late : (z t (ω t).1.2).cell.epoch < j
  · have free : (z t (ω t).1.2).leader = false := by
      apply Bool.eq_false_iff.mpr; intro lead; rw [(c.role _).mp lead,old] at late; omega
    have fixed : (z (t+1) (ω t).1.1).cell.epoch = (z t (ω t).1.1).cell.epoch :=
      le_antisymm (((line.top lt _).trans_eq new).trans got) (line.path.forward lt _).1.2.2
    obtain ⟨u,v,h,e⟩ := line.path t lt
    rw [e,Wire.left] at fixed; rw [e,Wire.right] at eager ⊢
    have := relayMeet h ((c.relay _).mpr l) ((c.relay _).mpr r) free (late.trans_le got) fixed
    omega
  exact (le_of_not_gt late).trans (line.path.forward lt _).1.2.2

theorem pickup (lt : t < T) (l : (ω t).1.1 ∉ A) (r : (ω t).1.2 ∈ A)
    (got : j ≤ (z t (ω t).1.2).cell.epoch) : j < b.due (z (t+1) (ω t).1.1).cell := by
  have c := line.tracks lt.le
  have free : (z t (ω t).1.1).leader = false := by
    apply Bool.eq_false_iff.mpr; intro lead; apply l; rw [(c.role _).mp lead]; exact line.mem
  by_cases late : (z t (ω t).1.1).cell.epoch < j
  · obtain ⟨u,v,h,e⟩ := line.path t lt; rw [e,Wire.left]
    exact got.trans_lt (passiveMeet h (Bool.eq_false_iff.mpr (mt (c.relay _).mp l)) ((c.relay _).mpr r) free (late.trans_le got))
  exact ((le_of_not_gt late).trans (line.path.forward lt _).1.2.2).trans_lt (b.later _)

end PopRAM.Release.Bus.Line

set_option autoImplicit false
namespace PopRAM.Release.Bus.Line
open Calendar Wire Finset
variable {n : ℕ} {Q C R : Type} {b : Bus Q C R} {ω : ℕ → Pair n}
    {z : ℕ → Fin n → Frame Q C R} {T t s B j : ℕ} {a : Fin n} {A : Finset (Fin n)} {init : Fin n → Q}
    (line : b.Line ω A a init z T)
include line

theorem gather (steady : b.Steady) (links : Strong A ω B T) (hi : t ≤ T) (len : s+2*B ≤ t)
    (stage : ∀ u, s ≤ u → u ≤ t → (z u a).cell.epoch = j)
    (eager : ∀ u, s ≤ u → u ≤ s+B → ∀ i ∈ A, b.due (z u i).cell ≤ (z u i).cell.epoch+1) :
    (∀ i ∈ A, (z t i).cell.epoch = j) ∧ ∀ i, j < b.due (z t i).cell := by
  have first : ∀ i ∈ A, j ≤ (z (s+B) i).cell.epoch := by
    apply links.push (P := fun u i => j ≤ (z u i).cell.epoch) (a := a) (by omega) (stage s le_rfl (by omega)).ge
    · intro u l h i p; exact p.trans (line.rise (by omega) (by omega) i)
    intro u l h x y got; rw [insert_eq_of_mem line.mem] at x y
    exact line.wave (by omega) (stage _ l (by omega)) (stage _ (by omega) (by omega)) x y got
      (eager _ (by omega) (by omega) _ y)
  have relays (i) (r : i ∈ A) : (z t i).cell.epoch = j :=
    ((line.top hi i).trans_eq (stage t (by omega) le_rfl)).antisymm ((first _ r).trans (line.rise (by omega) hi i))
  refine ⟨relays,?_⟩; intro i
  by_cases mem : i ∈ A
  · exact (relays i mem).symm.trans_lt (b.later _)
  obtain ⟨u,l,h,eq,r⟩ := links.touch (show s+B ≤ T by omega) i
  rw [←eq] at mem ⊢
  have got := (first _ r).trans (line.rise l (by omega) _)
  exact (line.pickup (by omega) mem r got).trans_le (line.later steady (by omega) hi _)

end PopRAM.Release.Bus.Line

set_option autoImplicit false
namespace PopRAM.Release.Bus
open Wire
variable {Q C R : Type} {b : Bus Q C R} {x y u v : Frame Q C R}

def carries (x : Frame Q C R) := x.relay = true → ∃ c, x.tag = some c

theorem saved (old : carries x) {k c} (h : b.hear x k c = some u) : carries u := by
  cases e : b.toEngine.visit x.cell k c with
  | none => simp [hear,e] at h
  | some a =>
    by_cases eq : a.epoch = k
    · simp [hear,e,eq] at h; subst u; intro on; exact ⟨c,if_pos on⟩
    simp [hear,e,eq] at h; subst u; exact old

theorem dated (hx : carries x) (hy : carries y) (ok : b.act x y = some (u,v)) : carries u ∧ carries v := by
  obtain ⟨⟨s,t⟩,e,eq⟩ := Option.map_eq_some_iff.mp ok; cases eq
  change carries s ∧ carries t
  have left : s.relay = x.relay := (routed e).1.2.1
  have right : t.relay = y.relay := (routed e).2.2.1
  have keep {a d : Frame Q C R} (c : carries a) (r : d.relay = a.relay) (h : d.tag = a.tag) : carries d := by
    unfold carries; rw [r,h]; exact c
  cases b.lawful e with
  | quiet l r => exact ⟨keep hx left l.2,keep hy right r.2⟩
  | publish _ _ h _ q => exact ⟨saved (b := b) hx h,keep hy right q.2⟩
  | push _ _ h q => exact ⟨keep hx left q.2,saved (b := b) hy h⟩
  | pull _ _ h q => exact ⟨saved (b := b) hx h,keep hy right q.2⟩
  | meet _ _ _ _ h => exact ⟨keep hx left h.1,keep hy right h.2⟩

variable {n T t : ℕ} {ω : ℕ → Pair n} {z : ℕ → Fin n → Frame Q C R}
    {a : Fin n} {A : Finset (Fin n)} {init : Fin n → Q}

theorem Line.carries (line : b.Line ω A a init z T) (le : t ≤ T) (i) : Bus.carries (z t i) := by
  induction t generalizing i with
  | zero => rw [line.start]; intro on; exact ⟨b.first,if_pos on⟩
  | succ t ih =>
    obtain ⟨x,y,h,e⟩ := line.path t le
    have yes := dated (ih (by omega) _) (ih (by omega) _) h
    rw [e]; by_cases l : i = (ω t).1.1
    · subst i; rw [Wire.left]; exact yes.1
    by_cases r : i = (ω t).1.2
    · subst i; rw [Wire.right]; exact yes.2
    rw [restore _ _ _ _ _ l r]; exact ih (by omega) _

end PopRAM.Release.Bus

set_option autoImplicit false
namespace PopRAM.Release.Bus
open Wire
variable {Q C R : Type} {b : Bus Q C R} {x y u v : Frame Q C R} {k : ℕ}

def answered (x : Frame Q C R) := ∃ r, x.answer = some r

theorem reviseAt (ok : b.act x y = some (u,v)) :
    (u.cell.epoch = x.cell.epoch → x.cell.epoch < b.last → u.answer = b.listenTo x y) ∧
    (v.cell.epoch = y.cell.epoch → y.cell.epoch < b.last → v.answer = b.listenTo y x) := by
  obtain ⟨⟨s,t⟩,e,eq⟩ := Option.map_eq_some_iff.mp ok; cases eq
  exact ⟨fun a l => if_pos ⟨a,l⟩,fun a l => if_pos ⟨a,l⟩⟩

theorem heardAnswer (b : Bus Q C R) (new : u.answer = b.listenTo x y) (tag : ∃ c, x.tag = some c)
    (heard : answered x ∨ (x.cell.epoch = y.cell.epoch ∧ answered y) ∨
      ∀ c, x.tag = some c → ∃ r, b.query x.cell.epoch c y.cell = some r) : answered u := by
  obtain ⟨c,h⟩ := tag
  unfold answered; rw [new]
  cases a : x.answer with
  | some r => exact ⟨r,by simp [listenTo,h,a]⟩
  | none =>
    have off : ¬answered x := by simp [answered,a]
    rcases heard.resolve_left off with ⟨eq,r,g⟩|ask
    · exact ⟨r,by simp [listenTo,h,a,eq,g]⟩
    obtain ⟨r,g⟩ := ask c h
    by_cases eq : x.cell.epoch = y.cell.epoch
    · cases t : y.answer <;> simp [listenTo,h,a,←eq,t,g]
    exact ⟨r,by simp [listenTo,h,a,eq,g]⟩

namespace Line
variable {n T t s B : ℕ} {ω : ℕ → Pair n} {z : ℕ → Fin n → Frame Q C R}
    {a : Fin n} {A : Finset (Fin n)} {init : Fin n → Q}
    (line : b.Line ω A a init z T)
include line

theorem tag (le : t ≤ T) {i} (mem : i ∈ A) : ∃ c, (z t i).tag = some c :=
  line.carries le i (((line.tracks le).relay _).mpr mem)

theorem keep (lt : t < T) {i} (mem : i ∈ A) (pre : (z t i).cell.epoch < b.last)
    (eq : (z (t+1) i).cell.epoch = (z t i).cell.epoch) (got : answered (z t i)) : answered (z (t+1) i) := by
  obtain ⟨u,v,h,e⟩ := line.path t lt
  rw [e] at eq ⊢
  by_cases l : i = (ω t).1.1
  · subst i; rw [Wire.left] at eq ⊢
    exact heardAnswer b ((reviseAt h).1 eq pre) (line.tag lt.le mem) (.inl got)
  by_cases r : i = (ω t).1.2
  · subst i; rw [Wire.right] at eq ⊢
    exact heardAnswer b ((reviseAt h).2 eq pre) (line.tag lt.le mem) (.inl got)
  rw [restore _ _ _ _ _ l r]; exact got

end Line
end PopRAM.Release.Bus

set_option autoImplicit false
namespace PopRAM.Release.Bus.Line
open Calendar Wire Finset
variable {n T t s B k : ℕ} {Q C R : Type} {b : Bus Q C R} {ω : ℕ → Pair n}
    {z : ℕ → Fin n → Frame Q C R} {a : Fin n} {A : Finset (Fin n)} {init : Fin n → Q}
    (line : b.Line ω A a init z T)
include line

theorem reply (links : Strong A ω B T) (hi : t ≤ T) (len : s+2*B ≤ t) (active : k < b.last)
    (stage : ∀ u, s ≤ u → u ≤ t → ∀ i ∈ A, (z u i).cell.epoch = k)
    (witness : ∃ i, ∀ u, s ≤ u → u < s+B → ∀ j ∈ A, ∀ c, (z u j).tag = some c →
      ∃ r, b.query k c (z u i).cell = some r) : answered (z t a) := by
  obtain ⟨i,w⟩ := witness
  obtain ⟨j,lo,jb,eq,mem⟩ := links.touch (show s ≤ T by omega) i
  let q := (ω j).1.2
  have seed : answered (z (j+1) q) := by
    have same := stage j lo (by omega) q mem
    have post := (stage (j+1) (by omega) (by omega) q mem).trans same.symm
    obtain ⟨u,v,h,e⟩ := line.path j (by omega)
    unfold q at *; rw [e,Wire.right] at post ⊢
    apply heardAnswer b ((reviseAt h).2 post (same.trans_lt active)) (line.tag (by omega) mem)
    right; right; rw [same,eq]; exact w j lo jb _ mem
  have next (u) (l : s ≤ u) (h : u < t) (i) (m : i ∈ A) (yes : answered (z u i)) : answered (z (u+1) i) :=
    line.keep (h.trans_le hi) m ((stage _ l h.le _ m).trans_lt active)
      ((stage _ (by omega) h _ m).trans (stage _ l h.le _ m).symm) yes
  have got : ∀ i ∈ A, i ∈ A ∧ answered (z (j+1+B) i) := by
    apply links.push (P := fun u i => i ∈ A ∧ answered (z u i)) (a := q) (s := j+1) (by omega) ⟨mem,seed⟩
    · intro u l h i yes; exact ⟨yes.1,next u (by omega) (by omega) _ yes.1 yes.2⟩
    · intro u l h x y yes
      rw [insert_eq_of_mem mem] at x y
      have old := stage u (by omega) (by omega) _ y
      have post := (stage (u+1) (by omega) (by omega) _ y).trans old.symm
      obtain ⟨d,f,ok,e⟩ := line.path u (by omega)
      rw [e,Wire.right] at post ⊢
      exact ⟨y,heardAnswer b ((reviseAt ok).2 post (old.trans_lt active)) (line.tag (by omega) y)
        (.inr (.inl ⟨old.trans (stage u (by omega) (by omega) _ x).symm,yes.2⟩))⟩
  have stay (u) (l : j+1+B ≤ u) (h : u ≤ t) : answered (z u a) := by
    induction u,l using Nat.le_induction with
    | base => exact (got _ line.mem).2
    | succ u l ih => exact next u (by omega) h _ line.mem (ih (by omega))
  exact stay t (by omega) le_rfl

end PopRAM.Release.Bus.Line

set_option autoImplicit false
namespace PopRAM.Release.Bus.Line
open Calendar Finset
variable {n T t s B k r : ℕ} {Q C R : Type} {b : Bus Q C R} {ω : ℕ → Pair n}
    {z : ℕ → Fin n → Frame Q C R} {a : Fin n} {A : Finset (Fin n)} {init : Fin n → Q}
    (line : b.Line ω A a init z T)
include line

theorem window (steady : b.Steady) (links : Strong A ω B T) (hi : t ≤ T) (len : s+2*B ≤ t)
    (stage : ∀ u, s ≤ u → u ≤ t → (z u a).cell.epoch = k)
    (eager : ∀ u, s ≤ u → u ≤ s+B → ∀ i ∈ A, b.due (z u i).cell ≤ (z u i).cell.epoch+1) :
    ∀ u, s+2*B ≤ u → u ≤ t → (∀ i ∈ A, (z u i).cell.epoch = k) ∧ ∀ i, k < b.due (z u i).cell := by
  intro u lo h; exact line.gather steady links (h.trans hi) lo (fun j l p => stage j l (p.trans h)) eager

theorem wait (pace : Limit ω r B T) (early : 4*r < b.stride) (lt : t < T)
    (before : (z t a).cell.epoch = k) (after : k < (z (t+1) a).cell.epoch) :
    ∃ s, s+4*B ≤ t ∧ ∀ u, s ≤ u → u ≤ t → (z u a).cell.epoch = k := by
  obtain ⟨s,lo,start,h⟩ := line.onset lt.le before
  exact ⟨s,by by_contra! bad; exact (not_lt_of_ge (line.slack pace start early (by omega) lt (by omega))) after,h⟩

end PopRAM.Release.Bus.Line

set_option autoImplicit false
namespace PopRAM.Release.Bus
variable {Q C R : Type} (b : Bus Q C R)

/-- The ideal release applies to the entire population at publication. This
relation says which logical body an as-yet-unvisited site represents. -/
structure Aligned (k : ℕ) (c : C) (x : Node Q) (v : Q) : Prop where
  cap : x.epoch ≤ k
  ready : k ≤ b.due x
  fresh : x.epoch = k → x.body = v
  pending : x.epoch < k → b.take k c x.body = some v

def view (k : ℕ) (c : C) (x : Node Q) : Q :=
  if x.epoch = k then x.body else (b.take k c x.body).getD x.body

variable {b} {x y : Node Q} {k j : ℕ} {c d : C} {v : Q}
namespace Aligned

theorem current (b : Bus Q C R) (k : ℕ) (c : C) (v : Q) : b.Aligned k c ⟨k,v⟩ v :=
  ⟨le_rfl,(b.later ⟨k,v⟩).le,fun _ => rfl,fun e => (lt_irrefl _ e).elim⟩

theorem read (h : b.Aligned k c x v) : b.view k c x = v := by
  unfold view; split
  · exact h.fresh (by assumption)
  rename_i e; rw [h.pending (lt_of_le_of_ne h.cap e)]; rfl

theorem complete (h : b.Aligned k c x v) (past : k < b.due x) : x.body = v := by
  rcases h.cap.eq_or_lt with e|lt
  · exact h.fresh e
  exact Option.some.inj ((b.sleeps x k lt past c).symm.trans (h.pending lt))

theorem earlier (h : b.Aligned k c x v) (lt : j < k) (d : C) : b.toEngine.visit x j d = some x :=
  if_pos (lt.trans_le h.ready)

theorem can (h : b.Aligned k c x v) (lt : x.epoch < j) (le : j ≤ k) (cmd : j = k → d = c) :
    ∃ y, b.toEngine.visit x j d = some y := by
  rcases le.eq_or_lt with rfl|l
  · have eq := cmd rfl; subst d
    rcases h.ready.eq_or_lt with e|early
    · exact ⟨⟨j,v⟩,by rw [Engine.visit,if_neg (not_lt.mpr e.ge),if_pos e,h.pending lt]; rfl⟩
    exact ⟨x,if_pos early⟩
  exact ⟨x,h.earlier l d⟩

theorem visit (h : b.Aligned k c x v) (le : j ≤ k) (cmd : j = k → d = c)
    (ok : b.toEngine.visit x j d = some y) : b.Aligned k c y v := by
  rcases b.toEngine.visits ok with same|⟨epoch,due,take⟩
  · rwa [same]
  have e : j = k := le.antisymm (h.ready.trans_eq due.symm)
  rw [cmd e,e] at take
  have applied := h.pending ((b.later x).trans_eq (due.symm.trans e))
  have body := Option.some.inj (take.symm.trans applied)
  rw [show y = ⟨k,v⟩ by rw [←epoch.trans e,←body]]
  exact current ..

theorem next (h : b.Aligned k c x v) (past : k < b.due x) {u} (check : b.take (k+1) d v = some u) :
    b.Aligned (k+1) d x u :=
  ⟨h.cap.trans (Nat.le_succ _),past,fun e => (Nat.not_succ_le_self k (e.symm.trans_le h.cap)).elim,
    fun _ => by rw [h.complete past]; exact check⟩

end Aligned
end PopRAM.Release.Bus

set_option autoImplicit false
namespace PopRAM.Release.Bus
variable {Q C R : Type} (b : Bus Q C R)

/-- A reaction is followed by a freeze command which changes no bodies.
Any agent that can actually react must be awake at the following release. -/
structure Spaced : Prop where
  steady : b.Steady
  wake : ∀ j x y, b.pair j x y ≠ (x,y) → b.due ⟨j,x⟩ = j+1 ∧ b.due ⟨j,y⟩ = j+1
  freeze : ∀ j x y, b.pair j x y ≠ (x,y) → ∀ c u, b.take (j+1) c u = some u
  gap : ∀ j x y, b.pair j x y ≠ (x,y) → ∀ u v, b.pair (j+1) u v = (u,v)

def blend (k : ℕ) (x y : Q) :=
  if k = 0 then b.pair k x y else
    let p := b.pair (k-1) x y
    b.pair k p.1 p.2

variable {b} {x y u v : Q} {k j : ℕ} {c : C}

theorem Spaced.live (h : b.Spaced) (on : b.pair k x y ≠ (x,y)) : b.blend k x y = b.pair k x y := by
  unfold blend; split
  · rfl
  have e : b.pair (k-1) x y = (x,y) := by
    by_contra bad; have off := h.gap _ _ _ bad x y
    rw [show k-1+1 = k by omega] at off; contradiction
  rw [e]

theorem Spaced.previous (h : b.Spaced) (on : b.pair j x y ≠ (x,y)) : b.blend (j+1) x y = b.pair j x y := by
  simp [blend,h.gap _ _ _ on]

theorem Spaced.align (h : b.Spaced) (l : b.Aligned k c ⟨j,x⟩ u) (r : b.Aligned k c ⟨j,y⟩ v) :
    ∃ s t, b.Aligned k c ⟨j,(b.pair j x y).1⟩ s ∧ b.Aligned k c ⟨j,(b.pair j x y).2⟩ t ∧
      ((s,t) = (u,v) ∨ (s,t) = b.blend k u v) := by
  by_cases e : b.pair j x y = (x,y)
  · rw [e]; exact ⟨u,v,l,r,.inl rfl⟩
  have bound : k ≤ j+1 := l.ready.trans_eq (h.wake _ _ _ e).1
  rcases (show j ≤ k from l.cap).eq_or_lt with eq|lt
  · subst k; rw [←show x = u from l.fresh rfl,←show y = v from r.fresh rfl]
    exact ⟨_,_,Aligned.current ..,Aligned.current ..,.inr (h.live e).symm⟩
  have eq : k = j+1 := by omega
  subst k
  have same {p q : Q} (a : b.Aligned (j+1) c ⟨j,p⟩ q) : p = q :=
    Option.some.inj ((h.freeze _ _ _ e c p).symm.trans (a.pending lt))
  have idle (p : Q) : b.Aligned (j+1) c ⟨j,p⟩ p :=
    ⟨Nat.le_succ _,b.later ⟨j,p⟩,fun _ => rfl,fun _ => h.freeze _ _ _ e _ _⟩
  rw [←same l,←same r]
  exact ⟨_,_,idle _,idle _,.inr (h.previous e).symm⟩

end PopRAM.Release.Bus

set_option autoImplicit false
namespace PopRAM.Release.Bus
open Calendar Finset
variable {Q C R : Type} (b : Bus Q C R)

def Gate (x y : Frame Q C R) := x.leader = true ∧ x.cell.epoch < b.last ∧
  (x.cell.epoch+1)*b.stride ≤ (b.clocks x y).1

variable {n t T B r k : ℕ} {b} {ω : ℕ → Pair n} {z : ℕ → Fin n → Frame Q C R}
    {a : Fin n} {A : Finset (Fin n)} {init : Fin n → Q}

theorem Line.gate (line : b.Line ω A a init z T) (pace : Limit ω r B T) (early : 4*r < b.stride)
    (le : t ≤ T) (before : (z t a).cell.epoch = k) (go : b.Gate (z t (ω t).1.1) (z t (ω t).1.2)) :
    ∃ s, s+4*B ≤ t ∧ ∀ u, s ≤ u → u ≤ t → (z u a).cell.epoch = k := by
  obtain ⟨s,lo,start,h⟩ := line.onset le before
  obtain ⟨lead,_,due⟩ := go
  have eq := ((line.tracks le).role _).mp lead
  rw [(line.tracks le).clock (ω t)] at due
  change _ ≤ min b.limit (ideal A a ω (t+1) (ω t).1.1) at due
  rw [eq,before] at due
  refine ⟨s,?_,h⟩
  by_contra! bad
  let u := min t (s+3*B)
  have mid : s ≤ u := le_min lo (Nat.le_add_right ..)
  have lt : u ≤ t := min_le_left ..
  have seg := idealClock A a line.mem ω (t+1)
  have old := seg.hold pace 3 mid (by omega) (min_le_right ..) (lt.trans le)
  have step := seg.upper pace (lt.trans (Nat.le_succ _)) le_rfl (by unfold u; omega) (lt.trans le)
  rw [start.1] at old
  have high := due.trans (min_le_right ..)
  rw [Nat.succ_mul] at high; change k*b.stride+b.stride ≤ ideal A a ω t.succ a at high; omega

end PopRAM.Release.Bus

set_option autoImplicit false
namespace PopRAM.Release.Bus
variable {Q C R : Type} (b : Bus Q C R)

structure Site (k : ℕ) (c : C) (x : Frame Q C R) (v : Q) : Prop where
  body : b.Aligned k c x.cell v
  issued : x.cell.epoch = k → ∀ d, x.tag = some d → d = c

variable {b} {x y s t : Frame Q C R} {u v : Q} {k j : ℕ} {c d : C}
namespace Site

theorem quiet (h : b.Site k c x v) (e : b.wire.Quiet x y) : b.Site k c y v := by
  obtain ⟨e,f⟩ := e; simp only [wire] at e f
  exact ⟨by rw [e]; exact h.body,by rw [e,f]; exact h.issued⟩

theorem hear (h : b.Site k c x v) (le : j ≤ k) (cmd : j = k → d = c) (ok : b.hear x j d = some y) :
    b.Site k c y v := by
  refine ⟨h.body.visit le cmd (b.wire.listen _ _ _ _ ok),?_⟩
  intro atY e got
  rcases b.wire.news x j d y ok with miss|⟨eq,f⟩|⟨eq,f⟩
  · change y.tag = none at miss; rw [miss] at got; contradiction
  · change y.cell = x.cell at eq; change y.tag = x.tag at f
    exact h.issued (eq ▸ atY) _ (f.symm.trans got)
  change y.cell.epoch = j at eq; change y.tag = some d at f
  exact (Option.some.inj (got.symm.trans f)).trans (cmd (eq.symm.trans atY))

theorem command (h : b.Site k c x v) (past : k < b.due x.cell) (check : b.take (k+1) d v = some u) :
    b.Site (k+1) d x u := ⟨h.body.next past check,fun eq => False.elim (by have := h.body.cap; omega)⟩

theorem update (h : b.Site k c x v) (f : ℕ) (a : Option R) : b.Site k c (change x f a) v := h.quiet (b.quiet ..)

theorem step (h : b.Site k c x u) (g : b.Site k c y v) (sp : b.Spaced)
    (boss : x.leader = true → x.cell.epoch = k) (move : b.wire.Change x y s t) (cap : s.cell.epoch ≤ k) :
    ∃ a d, b.Site k c s a ∧ b.Site k c t d ∧ ((a,d) = (u,v) ∨ (a,d) = b.blend k u v) := by
  cases move with
  | quiet l r => exact ⟨_,_,h.quiet l,g.quiet r,.inl rfl⟩
  | publish lead _ _ up _ =>
    change s.cell.epoch = x.cell.epoch+1 at up
    have := boss lead; omega
  | push _ sent send other =>
    exact ⟨_,_,h.quiet other,g.hear h.body.cap (fun e => h.issued e _ sent) send,.inl rfl⟩
  | pull _ sent send other =>
    exact ⟨_,_,h.hear g.body.cap (fun e => g.issued e _ sent) send,g.quiet other,.inl rfl⟩
  | meet l r e f tags =>
    simp only [wire] at l r e f tags
    have left := h.body; have right := g.body
    obtain ⟨a,d,ha,hd,pair⟩ := sp.align (x := x.cell.body) (y := y.cell.body) (j := x.cell.epoch) left (by rw [l,←r]; exact right)
    refine ⟨a,d,⟨?_,?_⟩,⟨?_,?_⟩,pair⟩
    · rw [e]; rw [l] at ha; exact ha
    · rw [e,tags.1]; exact fun eq => h.issued (l.trans eq)
    · rw [f]; rw [l] at hd; exact hd
    rw [f,tags.2]; exact fun eq => g.issued (r.trans eq)

end Site
end PopRAM.Release.Bus

set_option autoImplicit false
namespace PopRAM.Release.Bus
open Wire
variable {n : ℕ} {Q C R : Type} (b : Bus Q C R)

def screen (k : ℕ) (c : C) (z : Fin n → Frame Q C R) := fun i => b.view k c (z i).cell

def Visible (k : ℕ) (c : C) (z : Fin n → Frame Q C R) := ∀ i, b.Site k c (z i) (b.screen k c z i)

variable {b} {k : ℕ} {c : C} {z : Fin n → Frame Q C R} {a : Fin n} {A : Finset (Fin n)} {init : Fin n → Q}
    {u v : Frame Q C R}

theorem introScreen {y : Fin n → Q} (site : ∀ i, b.Site k c (z i) (y i)) :
    b.Visible k c z ∧ b.screen k c z = y := by
  have eq : b.screen k c z = y := funext fun i => (site i).body.read
  exact ⟨fun i => by rw [eq]; exact site i,eq⟩

theorem startScreen (b : Bus Q C R) (a : Fin n) (A : Finset (Fin n)) (init : Fin n → Q) :
    b.Visible 0 b.first (b.startAll a A init) ∧ b.screen 0 b.first (b.startAll a A init) = init := by
  apply introScreen; intro i; refine ⟨Aligned.current ..,?_⟩
  simp [startAll,start]

theorem Visible.complete (h : b.Visible k c z) (past : ∀ i, k < b.due (z i).cell) :
    b.screen k c z = fun i => (z i).cell.body := funext fun i => ((h i).body.complete (past i)).symm

theorem Visible.advance (h : b.Visible k c z) (sp : b.Spaced) (p : Pair n)
    (boss : (z p.1.1).leader = true → (z p.1.1).cell.epoch = k)
    (ok : b.act (z p.1.1) (z p.1.2) = some (u,v)) (cap : u.cell.epoch ≤ k) :
    let next := replace z p u v
    b.Visible k c next ∧ (b.screen k c next = b.screen k c z ∨
      b.screen k c next = step (b.blend k) (b.screen k c z) p) := by
  obtain ⟨⟨x,y⟩,e,eq⟩ := Option.map_eq_some_iff.mp ok; cases eq
  obtain ⟨s,t,l,r,action⟩ := (h _).step (h _) sp boss (b.lawful e) cap
  let out := fun i => if i = p.1.1 then s else if i = p.1.2 then t else b.screen k c z i
  dsimp only
  have all : ∀ i, b.Site k c (replace z p (b.revise (z p.1.1) (z p.1.2) x (b.clocks (z p.1.1) (z p.1.2)).1)
      (b.revise (z p.1.2) (z p.1.1) y (b.clocks (z p.1.1) (z p.1.2)).2) i) (out i) := by
    intro i; unfold out; split_ifs <;> subst_vars
    · rw [Wire.left]; exact l.update ..
    · rw [Wire.right]; exact r.update ..
    rename_i a b; rw [restore _ _ _ _ _ a b]; exact h i
  obtain ⟨valid,outcome⟩ := introScreen all
  refine ⟨valid,?_⟩; rw [outcome]
  rcases action with eq|eq
  · left; funext i; unfold out; obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq; split_ifs <;> subst_vars <;> rfl
  right; funext i; rw [step,←eq]

end PopRAM.Release.Bus

set_option autoImplicit false
namespace PopRAM.Release.Bus
open Wire
variable {n : ℕ} {Q C R : Type} {b : Bus Q C R} {x y u v : Frame Q C R} {k : ℕ} {c d : C}

/-- The command at a boundary must be accepted by every logical site,
including the controller itself. -/
def Accepted (b : Bus Q C R) (k : ℕ) (d : C) (x y : Fin n → Q) :=
  ∀ i, b.take (k+1) d (x i) = some (y i)

theorem accept {k : ℕ} (visit : ∃ z, b.toEngine.visit x.cell k c = some z) : ∃ z, b.hear x k c = some z := by
  obtain ⟨z,h⟩ := visit
  by_cases e : z.epoch = k <;> simp [hear,h,e]

theorem Site.permit {s t : Q} (l : b.Site k c x s) (r : b.Site k c y t) (both : ¬(x.leader = true ∧ y.leader = true))
    (tx : carries x) (ty : carries y) (gate : b.Gate x y → ∃ z, b.hear x (x.cell.epoch+1) (b.wire.make x) = some z ∧
        z.cell.epoch = x.cell.epoch+1) : ∃ u v, b.act x y = some (u,v) := by
  suffices ∃ a, b.route x y = some a by
    obtain ⟨⟨u,v⟩,e⟩ := this; unfold act; rw [e]; exact ⟨_,_,rfl⟩
  simp only [route,Bool.and_eq_true,both,if_false]
  split
  · exact ⟨_,rfl⟩
  split
  · rename_i on; obtain ⟨z,h,eq⟩ := gate on; rw [h]; simp [eq]
  split
  · rename_i on
    obtain ⟨d,tag⟩ := tx on.1
    obtain ⟨z,ok⟩ := accept (b := b) (r.body.can on.2.2.2 l.body.cap (fun e => l.issued e d tag))
    rw [tag]; simp [ok]
  split
  · rename_i on
    obtain ⟨d,tag⟩ := ty on.2.1
    obtain ⟨z,ok⟩ := accept (b := b) (l.body.can on.2.2.2 r.body.cap (fun e => r.issued e d tag))
    rw [tag]; simp [ok]
  split <;> exact ⟨_,rfl⟩

theorem release (epoch : x.cell.epoch = k) (eager : b.due x.cell ≤ k+1)
    {q} (check : b.take (k+1) d x.cell.body = some q) :
    ∃ z, b.hear x (k+1) d = some z ∧ z.cell.epoch = k+1 := by
  have due : k+1 = b.due x.cell := by have := b.later x.cell; omega
  have e : b.toEngine.visit x.cell (k+1) d = some ⟨k+1,q⟩ := by
    rw [Engine.visit,if_neg (not_lt.mpr due.ge),if_pos due,check]; rfl
  simp [hear,e]

theorem publish (go : b.Gate x y) (ok : b.act x y = some (u,v)) :
    b.toEngine.visit x.cell (x.cell.epoch+1) (b.wire.make x) = some u.cell ∧
    u.cell.epoch = x.cell.epoch+1 ∧ v.cell = y.cell ∧ u.answer = none ∧
    (∀ d, u.tag = some d → d = b.wire.make x) := by
  obtain ⟨⟨s,t⟩,e,eq⟩ := Option.map_eq_some_iff.mp ok; cases eq
  unfold route at e; split at e
  · contradiction
  split at e
  · rename_i endp; exact (go.2.1.ne endp.1).elim
  unfold Gate at go; rw [if_pos go] at e
  obtain ⟨z,h,res⟩ := Option.bind_eq_some_iff.mp e
  split at res
  · rename_i eq; obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj res).symm
    refine ⟨b.wire.listen _ _ _ _ h,eq,rfl,?_,?_⟩
    · have fresh : s.answer = none := by
        cases i : b.toEngine.visit x.cell (x.cell.epoch+1) (b.wire.make x) with
        | none => simp [hear,i] at h
        | some node =>
          by_cases on : node.epoch = x.cell.epoch+1
          · simp [hear,i,on] at h; rw [←h]
          simp [hear,i,on] at h; subst s; omega
      simp [revise,change,eq,fresh]
    intro d tag; change s.tag = some d at tag
    rcases b.wire.news _ _ _ _ h with miss|⟨same,_⟩|⟨_,g⟩
    · change s.tag = none at miss; rw [miss] at tag; contradiction
    · change s.cell = x.cell at same; rw [same] at eq; omega
    exact Option.some.inj (tag.symm.trans g)
  contradiction

end PopRAM.Release.Bus

set_option autoImplicit false
namespace PopRAM.Release.Bus
open Wire
variable {n : ℕ} {Q C R : Type} {b : Bus Q C R} {k : ℕ} {c : C}
    {z : Fin n → Frame Q C R} {a : Fin n} {init y : Fin n → Q} {u v : Frame Q C R}

theorem Visible.signal (h : b.Visible k c z) (p : Pair n) (go : b.Gate (z p.1.1) (z p.1.2))
    (lead : (z p.1.1).cell.epoch = k) (past : ∀ i, k < b.due (z i).cell)
    (check : b.Accepted k (b.wire.make (z p.1.1)) (b.screen k c z) y)
    (ok : b.act (z p.1.1) (z p.1.2) = some (u,v)) :
    let d := b.wire.make (z p.1.1)
    b.Visible (k+1) d (replace z p u v) ∧ b.screen (k+1) d (replace z p u v) = y := by
  obtain ⟨send,up,same,_,tag⟩ := publish go ok
  have next (i) := (h i).command (past i) (check i)
  apply introScreen; intro i
  by_cases l : i = p.1.1
  · subst i; rw [Wire.left]
    rw [lead] at send up
    exact ⟨(next _).body.visit le_rfl (fun _ => rfl) send,fun _ => tag⟩
  by_cases r : i = p.1.2
  · subst i; rw [Wire.right]
    exact ⟨by rw [same]; exact (next _).body,fun e => by rw [same] at e; have := (h p.1.2).body.cap; omega⟩
  rw [restore _ _ _ _ _ l r]; exact next _

theorem Secure.stationary (h : b.Secure a init z) (p : Pair n)
    (ok : b.act (z p.1.1) (z p.1.2) = some (u,v)) (stop : ¬b.Gate (z p.1.1) (z p.1.2)) :
    (replace z p u v a).cell.epoch = (z a).cell.epoch := by
  by_cases l : a = p.1.1
  · subst a; rw [Wire.left]
    obtain ⟨⟨s,t⟩,e,eq⟩ := Option.map_eq_some_iff.mp ok; cases eq
    have leader := (h.leader p.1.1).mpr rfl
    change s.cell.epoch = _
    unfold route at e; split at e
    · contradiction
    split at e
    · cases e; rfl
    unfold Gate at stop; rw [if_neg stop] at e; split at e
    · obtain ⟨_,_,g⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp g; cases eq; rfl
    split at e
    · rename_i bad; simp [leader] at bad
    split at e <;> cases e <;> rfl
  by_cases r : a = p.1.2
  · subst a; rw [Wire.right]; exact (responder ok ((h.leader _).mpr rfl) (h.top _)).2
  rw [restore _ _ _ _ _ l r]

theorem Secure.unique (h : b.Secure a init z) (p : Pair n) :
    ¬((z p.1.1).leader = true ∧ (z p.1.2).leader = true) := by
  rw [h.leader,h.leader]; exact fun e => p.property (e.1.trans e.2.symm)

end PopRAM.Release.Bus

set_option autoImplicit false
namespace PopRAM.Release.Bus
open Wire
variable {Q C R : Type} (b : Bus Q C R)

/-- Only passive memory may sleep, and memory never participates in pair reactions. -/
def Dormant := ∀ (x : Node Q) k, x.epoch < k → k < b.due x → ∀ j y,
    b.pair j x.body y = (x.body,y) ∧ b.pair j y x.body = (y,x.body)

variable {b} {x y u v : Frame Q C R} {k : ℕ}

theorem sleeping {c : C} (old : x.cell.epoch < k) (ready : k < b.due x.cell)
    (eq : b.hear x k c = some u) : u = x := by
  simp [hear,Engine.visit,ready,old.ne] at eq; exact eq.symm

theorem commonStep (idle : b.Dormant) (both : ¬(x.leader = true ∧ y.leader = true))
    (level : x.cell.epoch ≤ k) (peer : y.cell.epoch ≤ k)
    (left : k < b.due x.cell) (right : k < b.due y.cell)
    (rx : x.relay = true → x.cell.epoch = k) (ry : y.relay = true → y.cell.epoch = k)
    (stop : ¬b.Gate x y) (ok : b.act x y = some (u,v)) :
    (u.cell.body,v.cell.body) = b.pair k x.cell.body y.cell.body := by
  obtain ⟨⟨s,t⟩,e,eq⟩ := Option.map_eq_some_iff.mp ok; cases eq
  change (s.cell.body,t.cell.body) = _
  unfold route at e; rw [if_neg (by simpa [Bool.and_eq_true] using both)] at e
  have pair : (x.cell.epoch < k ∨ y.cell.epoch < k) → ∀ j, b.pair j x.cell.body y.cell.body = (x.cell.body,y.cell.body) := by
    rintro (a|a) j
    · exact (idle _ _ a left j _).1
    exact (idle _ _ a right j _).2
  split at e
  · rename_i endp; cases e
    rcases level.eq_or_lt with eq|lt
    · rw [←eq,endp.1,b.still]
    rw [pair (.inl lt)]
  unfold Gate at stop; rw [if_neg stop] at e; split at e
  · rename_i yes; have lt := yes.2.2.2; rw [rx yes.1,ry yes.2.1] at lt; omega
  split at e
  · rename_i yes; have lt := yes.2.2.2
    obtain ⟨c,_,o⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨z,h,p⟩ := Option.map_eq_some_iff.mp o; obtain ⟨rfl,rfl⟩ := Prod.mk.inj p.symm
    rw [ry yes.2.1] at lt h; rw [sleeping lt left h,pair (.inl lt)]
  split at e
  · cases e
    rcases level.eq_or_lt with eq|lt
    · rw [←eq]
    rw [pair (.inl lt),pair (.inl lt)]
  rename_i ne; cases e; rw [pair (by omega)]

end PopRAM.Release.Bus

set_option autoImplicit false
namespace PopRAM.Release.Bus
open Wire Calendar
variable {n T t k : ℕ} {Q C R : Type} {b : Bus Q C R} {ω : ℕ → Pair n}
    {z : ℕ → Fin n → Frame Q C R} {a : Fin n} {A : Finset (Fin n)} {init : Fin n → Q} {c : C}

def bodies (z : Fin n → Frame Q C R) (i : Fin n) := (z i).cell.body

def Common (b : Bus Q C R) (A : Finset (Fin n)) (k : ℕ) (z : Fin n → Frame Q C R) :=
  (∀ i ∈ A, (z i).cell.epoch = k) ∧ ∀ i, k < b.due (z i).cell

namespace Line
variable (line : b.Line ω A a init z T)
include line

theorem fixed (lt : t < T) (same : (z (t+1) a).cell.epoch = (z t a).cell.epoch) :
    ¬b.Gate (z t (ω t).1.1) (z t (ω t).1.2) := by
  intro go
  obtain ⟨u,v,ok,eq⟩ := line.path t lt
  have head := ((line.secure lt.le).leader _).mp go.1
  rw [eq,←head,Wire.left,(publish go ok).2.1] at same; omega

theorem working (idle : b.Dormant) (lt : t < T) (next : (z (t+1) a).cell.epoch = k)
    (active : b.Common A k (z t)) : bodies (z (t+1)) = step (b.pair k) (bodies (z t)) (ω t) := by
  have head := active.1 _ line.mem
  have cap (i) := (line.top lt.le i).trans_eq head
  have relay (i) (e : (z t i).relay = true) := active.1 i (((line.tracks lt.le).relay _).mp e)
  obtain ⟨u,v,ok,eq⟩ := line.path t lt
  have h := commonStep idle ((line.secure lt.le).unique (ω t)) (cap _) (cap _) (active.2 _) (active.2 _)
    (relay _) (relay _) (line.fixed lt (next.trans head.symm)) ok
  rw [eq]; funext i; rw [step]; unfold bodies; rw [←h]
  split_ifs <;> subst_vars
  · rw [Wire.left]
  · rw [Wire.right]
  rename_i l r; rw [restore _ _ _ _ _ l r]

theorem move (sp : b.Spaced) (lt : t < T) (before : (z t a).cell.epoch = k)
    (after : (z (t+1) a).cell.epoch = k) (old : b.Visible k c (z t)) :
    b.Visible k c (z (t+1)) ∧ (b.screen k c (z (t+1)) = b.screen k c (z t) ∨
      b.screen k c (z (t+1)) = step (b.blend k) (b.screen k c (z t)) (ω t)) := by
  obtain ⟨u,v,ok,eq⟩ := line.path t lt
  have boss : (z t (ω t).1.1).leader = true → (z t (ω t).1.1).cell.epoch = k := by
    intro e; rw [((line.secure lt.le).leader _).mp e,before]
  have cap := (line.top (show t+1 ≤ T from lt) (ω t).1.1).trans_eq after
  rw [eq,Wire.left] at cap; rw [eq]; exact old.advance sp _ boss ok cap

end Line
end PopRAM.Release.Bus

set_option autoImplicit false
namespace PopRAM.Release.Bus
variable {Q C R : Type} {b : Bus Q C R} {x y u v : Frame Q C R} {r : R}

def carried (x u : Frame Q C R) := ∀ r, u.answer = some r → u.cell.epoch = x.cell.epoch ∧ x.answer = some r

theorem carried.same (x : Frame Q C R) : carried x x := fun _ e => ⟨rfl,e⟩

theorem carried.received {c k} (h : b.hear x k c = some u) : carried x u := by
  cases v : b.toEngine.visit x.cell k c with
  | none => simp [hear,v] at h
  | some n =>
    by_cases e : n.epoch = k
    · simp [hear,v,e] at h; subst u; intro r g; contradiction
    simp [hear,v,e] at h; subst u; exact same _

theorem carry (ok : b.route x y = some (u,v)) : carried x u ∧ carried y v := by
  unfold route at ok; split at ok
  · contradiction
  split at ok
  · cases ok; exact ⟨.same _,.same _⟩
  split at ok
  · obtain ⟨s,h,g⟩ := Option.bind_eq_some_iff.mp ok; split at g
    · cases g; exact ⟨.received h,.same _⟩
    contradiction
  split at ok
  · obtain ⟨c,_,g⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨s,h,e⟩ := Option.map_eq_some_iff.mp g; cases e; exact ⟨.same _,.received h⟩
  split at ok
  · obtain ⟨c,_,g⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨s,h,e⟩ := Option.map_eq_some_iff.mp g; cases e; exact ⟨.received h,.same _⟩
  split at ok
  · rename_i eq; cases ok; exact ⟨fun _ e => ⟨rfl,e⟩,fun _ e => ⟨eq,e⟩⟩
  cases ok; exact ⟨.same _,.same _⟩

def Origin (b : Bus Q C R) (x y u : Frame Q C R) := ∀ r, u.answer = some r → u.cell.epoch = x.cell.epoch ∧
    (x.answer = some r ∨ (x.cell.epoch = y.cell.epoch ∧ y.answer = some r) ∨
      ∃ c, x.tag = some c ∧ b.query x.cell.epoch c y.cell = some r)

theorem origins (h : carried x u) (y : Frame Q C R) (j) : b.Origin x y (b.revise x y u j) := by
  intro r ok
  simp only [revise,change] at ok ⊢; split at ok
  · rename_i yes; refine ⟨yes.1,?_⟩
    cases tag : x.tag with
    | none => simp [listenTo,tag] at ok
    | some c =>
      cases a : x.answer with
      | some s => left; simpa [listenTo,tag,a] using ok
      | none =>
        right; by_cases e : x.cell.epoch = y.cell.epoch
        · cases d : y.answer with
          | none => exact .inr ⟨c,rfl,by simpa [listenTo,tag,a,e,d] using ok⟩
          | some s => exact .inl ⟨e,by simpa [listenTo,tag,a,e,d] using ok⟩
        exact .inr ⟨c,rfl,by simpa [listenTo,tag,a,e] using ok⟩
  exact ⟨(h r ok).1,.inl (h r ok).2⟩

theorem origin (ok : b.act x y = some (u,v)) : b.Origin x y u ∧ b.Origin y x v := by
  obtain ⟨⟨s,t⟩,e,eq⟩ := Option.map_eq_some_iff.mp ok; cases eq
  exact ⟨origins (carry e).1 _ _,origins (carry e).2 _ _⟩

end PopRAM.Release.Bus

set_option autoImplicit false
namespace PopRAM.Release.Bus
open Wire
variable {Q C R : Type} {n : ℕ} {b : Bus Q C R} {x y u v : Frame Q C R} {k : ℕ}
    {c : C} {ans : Option R} {z : Fin n → Frame Q C R}

def Exact (b : Bus Q C R) := ∀ k c y r, b.query k c y = some r → y.epoch = k

def TrueAt (k : ℕ) (ans : Option R) (x : Frame Q C R) :=
  x.cell.epoch = k → ∀ r, x.answer = some r → ans = some r

def Truth (k : ℕ) (ans : Option R) (z : Fin n → Frame Q C R) := ∀ i, TrueAt k ans (z i)

def Query (b : Bus Q C R) (k : ℕ) (c : C) (ans : Option R) (s : Fin n → Q) :=
  ∀ i r, b.query k c ⟨k,s i⟩ = some r → ans = some r

theorem Truth.base (b : Bus Q C R) (a : Fin n) (A : Finset (Fin n)) (init : Fin n → Q) (r : Option R) :
    Truth 0 r (b.startAll a A init) := fun _ _ _ h => by contradiction

theorem Origin.trueAt (h : b.Origin x y u) (left : TrueAt k ans x) (right : TrueAt k ans y)
    (tag : x.cell.epoch = k → ∀ d, x.tag = some d → d = c)
    (source : ∀ r, b.query k c y.cell = some r → ans = some r) : TrueAt k ans u := by
  intro e r got
  obtain ⟨t,old|⟨eq,peer⟩|⟨d,packet,reply⟩⟩ := h r got
  · exact left (t.symm.trans e) r old
  · exact right (eq.symm.trans (t.symm.trans e)) r peer
  have atX := t.symm.trans e
  rw [tag atX d packet,atX] at reply; exact source _ reply

theorem Truth.next (eq : b.Exact) (seen : b.Visible k c z) (old : Truth k ans z)
    (answers : b.Query k c ans (b.screen k c z)) (p : Pair n) (h : b.act (z p.1.1) (z p.1.2) = some (u,v)) :
    Truth k ans (replace z p u v) := by
  have source (i r) (q : b.query k c (z i).cell = some r) : ans = some r := by
    apply answers i r
    have atI := eq _ _ _ _ q
    rw [←(seen i).body.fresh atI,show Node.mk k (z i).cell.body = (z i).cell by rw [←atI]]; exact q
  intro i; by_cases l : i = p.1.1
  · subst i; rw [Wire.left]; exact (origin h).1.trueAt (old _) (old _) (seen _).issued (source _)
  by_cases r : i = p.1.2
  · subst i; rw [Wire.right]; exact (origin h).2.trueAt (old _) (old _) (seen _).issued (source _)
  rw [restore _ _ _ _ _ l r]; exact old i

theorem Truth.reset (cap : ∀ i, (z i).cell.epoch ≤ k) (ans : Option R)
    (p : Pair n) (h : b.act (z p.1.1) (z p.1.2) = some (u,v)) : Truth (k+1) ans (replace z p u v) := by
  intro i; by_cases l : i = p.1.1
  · subst i; rw [Wire.left]; intro e r got; have := ((origin h).1 r got).1; have := cap p.1.1; omega
  by_cases g : i = p.1.2
  · subst i; rw [Wire.right]; intro e r got; have := ((origin h).2 r got).1; have := cap p.1.2; omega
  rw [restore _ _ _ _ _ l g]; intro e; have := cap i; omega

end PopRAM.Release.Bus

set_option autoImplicit false
namespace PopRAM.Release.Bus
open Calendar Wire Finset
variable {n T t B r : ℕ} {Q C R : Type} {b : Bus Q C R} {ω : ℕ → Pair n}
    {z : ℕ → Fin n → Frame Q C R} {a : Fin n} {A : Finset (Fin n)} {init : Fin n → Q}

namespace Line
variable (line : b.Line ω A a init z T)
include line

theorem near (pace : Limit ω r B T) (slow : 4*r < b.stride) (good : Strong A ω B T)
    (cap : t ≤ T) (i) (relay : i ∈ A) : (z t a).cell.epoch*b.stride ≤ (z t i).fine + b.stride := by
  cases e : (z t a).cell.epoch with
  | zero => simp
  | succ j =>
    have bound : j+1 ≤ b.last := e.symm.trans_le ((line.secure cap).valid.bounded _).2
    have x := idealClock A a line.mem ω T
    have h := (line.epoch cap _ bound).mp e.ge
    have le := Nat.mul_le_mul_right b.stride (Nat.le_succ j)
    have reaches : ∃ s, j*b.stride ≤ ideal A a ω s a := ⟨t,le.trans h⟩
    let s := Nat.find reaches
    have on : s ≤ t := Nat.find_min' reaches (le.trans h)
    have start : j*b.stride ≤ ideal A a ω s a := Nat.find_spec reaches
    have equal : ideal A a ω s a = j*b.stride := by
      apply le_antisymm _ start
      cases d : s with
      | zero => exact Nat.zero_le _
      | succ m =>
        have before : ideal A a ω m a < j*b.stride := lt_of_not_ge (Nat.find_min reaches (show m < s by omega))
        have := x.one m (by omega); omega
    have time : s+B ≤ t := by
      by_contra! bad; have quick := x.upper pace on cap (by omega) (on.trans cap)
      rw [Nat.succ_mul] at h; omega
    have fan : ∀ j ∈ A, ideal A a ω s a ≤ ideal A a ω (s+B) j := by
      apply good.push (P := fun u q => ideal A a ω s a ≤ ideal A a ω u q) (a := a) (by omega) le_rfl
      · intro u l g q h; exact h.trans (x.stay u (by omega) q)
      intro u l g m w h; rw [insert_eq_of_mem line.mem] at m w
      exact h.trans (x.spread u (by omega) m w)
    rw [Nat.succ_mul,(line.tracks cap).fine]
    exact Nat.add_le_add_right (le_min (Nat.mul_le_mul_right _ ((Nat.le_succ j).trans bound))
      (start.trans ((fan i relay).trans (x.grows time cap i)))) _

theorem passive (cap : t ≤ T) (i) (off : i ∉ A) : (z t i).fine = 0 := by
  have zero : ideal A a ω t i = 0 := by
    clear cap; induction t with
    | zero => rfl
    | succ u ih =>
      rw [ideal,advance]; split_ifs <;> first | exact ih | subst_vars; simp_all
  rw [(line.tracks cap).fine,zero,min_eq_right (Nat.zero_le _)]

theorem narrow (pace : Limit ω r B T) (slow : 4*r < b.stride) (good : Strong A ω B T)
    (cap : t ≤ T) (i) (on : i ∈ A) (close : (z t a).cell.epoch ≤ (z t i).cell.epoch+1) :
    (z t i).cell.epoch*b.stride ≤ (z t i).fine + b.stride ∧
    (z t i).fine + b.stride < (z t i).cell.epoch*b.stride+3*b.stride := by
  have lower := line.near pace slow good cap i on
  have old := Nat.mul_le_mul_right b.stride (line.top cap i)
  have new := Nat.mul_le_mul_right b.stride close
  have upper := ((line.secure cap).top i).trans_lt (line.secure cap).sync.2
  rw [Nat.succ_mul] at new upper; omega

end Line
end PopRAM.Release.Bus

set_option autoImplicit false
namespace PopRAM.Release.Bus
open Wire
variable {n T t : ℕ} {Q C R : Type} (b : Bus Q C R)

/-- Every designated relay stays on the dense schedule, even while holding
an input weight, a signed load or a piece of the final answer. -/
structure Dense (D : Q → Prop) : Prop where
  due : ∀ k x, D x → b.due ⟨k,x⟩ ≤ k+1
  take : ∀ k c x y, D x → b.take k c x = some y → D y
  left : ∀ k x y, D x → D (b.pair k x y).1
  right : ∀ k x y, D y → D (b.pair k x y).2

variable {b} {ω : ℕ → Pair n} {z : ℕ → Fin n → Frame Q C R}
    {a : Fin n} {A : Finset (Fin n)} {init : Fin n → Q} {D : Q → Prop}
    {x y u v : Frame Q C R}

theorem Dense.receive (d : b.Dense D) {k c} (h : b.hear x k c = some u) (old : D x.cell.body) : D u.cell.body := by
  rcases b.toEngine.visits (b.wire.listen x k c u h) with eq|⟨_,_,act⟩
  · change u.cell = x.cell at eq; rw [eq]; exact old
  exact d.take _ _ _ _ old act

theorem Dense.step (d : b.Dense D) (h : b.act x y = some (u,v)) :
    (D x.cell.body → D u.cell.body) ∧ (D y.cell.body → D v.cell.body) := by
  obtain ⟨⟨s,t⟩,e,eq⟩ := Option.map_eq_some_iff.mp h; cases eq
  change (D x.cell.body → D s.cell.body) ∧ (D y.cell.body → D t.cell.body)
  have same {l r : Frame Q C R} (q : b.wire.Quiet l r) (p : D l.cell.body) : D r.cell.body := by
    rw [show r.cell = l.cell from q.1]; exact p
  cases b.lawful e with
  | quiet l r => exact ⟨same l,same r⟩
  | publish _ _ h _ q => exact ⟨d.receive h,same q⟩
  | push _ _ h q => exact ⟨same q,d.receive h⟩
  | pull _ _ h q => exact ⟨d.receive h,same q⟩
  | meet _ _ h g _ =>
    simp only [wire] at h g; rw [h,g]; exact ⟨d.left _ _ _,d.right _ _ _⟩

theorem Line.dense (line : b.Line ω A a init z T) (d : b.Dense D) (seed : ∀ i ∈ A, D (init i))
    (cap : t ≤ T) (i) (on : i ∈ A) : D (z t i).cell.body := by
  induction t with
  | zero => rw [line.start]; exact seed i on
  | succ t ih =>
    obtain ⟨u,v,h,e⟩ := line.path t cap
    have prev := ih (by omega)
    rw [e]; by_cases l : i = (ω t).1.1
    · subst i; rw [Wire.left]; exact (d.step h).1 prev
    by_cases r : i = (ω t).1.2
    · subst i; rw [Wire.right]; exact (d.step h).2 prev
    rw [restore _ _ _ _ _ l r]; exact prev

theorem Line.eager (line : b.Line ω A a init z T) (d : b.Dense D) (seed : ∀ i ∈ A, D (init i))
    (cap : t ≤ T) (i) (on : i ∈ A) : b.due (z t i).cell ≤ (z t i).cell.epoch+1 :=
  d.due _ _ (line.dense d seed cap i on)

end PopRAM.Release.Bus

set_option autoImplicit false
namespace PopRAM.Release.Bus
open Calendar Drift
variable {n : ℕ} {Q C R : Type} (b : Bus Q C R)

structure Inspect (n : ℕ) (Q : Type) where
  hire : (Fin n → Q) → Fin n → Recruit.Tag
  load : (Fin n → Q) → Fin n → Leveling.Load

def Inspect.good (test : Inspect n Q) (x : Fin n → Q) (ω : ℕ → Pair n) (B : ℕ) :=
  (Recruit.Plenty (test.hire x) → ∀ i, run Recruit.take (test.hire x) ω B i ≠ .need) ∧
  (Leveling.Fit (test.load x) → Leveling.Close (run Leveling.mix (test.load x) ω B))

/-- A complete block of reactions, followed by any number of permitted
same-phase reactions. The command itself has already been applied logically. -/
def Sample (test : Inspect n Q) (k : ℕ) (x y : Fin n → Q) :=
  ∃ ω B, test.good x ω B ∧ Reachable (b.blend k) (run (b.pair k) x ω B) y

def Source (k : ℕ) (c : C) (x : Q) (r : R) := b.query k c ⟨k,x⟩ = some r ∧
  ∀ j < k, b.due ⟨j,x⟩ ≤ k

structure Model (A : Finset (Fin n)) (a : Fin n) (init : Fin n → Q) (test : Inspect n Q) where
  dense : Q → Prop
  live : b.Dense dense
  on : ∀ i ∈ A, dense (init i)
  sparse : b.Dormant
  exactQuery : b.Exact
  spaced : b.Spaced
  valid : ℕ → C → Option R → (Fin n → Q) → Prop
  base : ∃ ans, valid 0 b.first ans init
  preserve : ∀ k c ans x, valid k c ans x → ∀ p, valid k c ans (step (b.blend k) x p)
  correct : ∀ k c ans x, valid k c ans x → b.Query k c ans x
  respondent : ∀ k c r x, valid k c (some r) x → ∃ i, ∀ y, Reachable (b.blend k) x y → b.Source k c (y i) r
  release : ∀ k c ans x y, k < b.last → valid k c ans x → b.Sample test k x y →
    let d := b.propose k (y a) ans
    ∃ z, b.Accepted k d y z ∧ ∃ ans', valid (k+1) d ans' z

variable {b} {A : Finset (Fin n)} {a : Fin n} {init : Fin n → Q} {test : Inspect n Q}
    (m : b.Model A a init test) {k : ℕ} {c : C} {ans : Option R} {x y : Fin n → Q}

theorem Model.reach (h : m.valid k c ans x) (path : Reachable (b.blend k) x y) : m.valid k c ans y := by
  induction path with
  | refl => exact h
  | tail _ act ih => obtain ⟨p,rfl⟩ := act; exact m.preserve _ _ _ _ ih p

end PopRAM.Release.Bus

set_option autoImplicit false
namespace PopRAM.Release.Bus
open Calendar Drift Wire
variable {n t s T k B r : ℕ} {Q C R : Type} {b : Bus Q C R} {ω : ℕ → Pair n}
    {z : ℕ → Fin n → Frame Q C R} {a : Fin n} {A : Finset (Fin n)} {init : Fin n → Q} {test : Inspect n Q}
    (m : b.Model A a init test) {c : C} {ans : Option R}

structure Study (m : b.Model A a init test) (ω : ℕ → Pair n) (z : ℕ → Fin n → Frame Q C R) (T B r : ℕ) : Prop where
  line : b.Line ω A a init z T
  pace : Limit ω r B T
  slow : 4*r < b.stride
  links : Strong A ω B T
  inspect : ∀ t ≤ T, test.good (bodies (z t)) (suffix t ω) B

structure Model.Cut (k : ℕ) (c : C) (ans : Option R) (z : Fin n → Frame Q C R) : Prop where
  epoch : (z a).cell.epoch = k
  view : b.Visible k c z
  answer : Truth k ans z
  valid : m.valid k c ans (b.screen k c z)

namespace Study
variable {m} (g : Study m ω z T B r)
include g

theorem initial : ∃ ans, m.Cut 0 b.first ans (z 0) := by
  obtain ⟨ans,ok⟩ := m.base
  obtain ⟨seen,eq⟩ := b.startScreen a A init
  rw [g.line.start]; exact ⟨ans,rfl,seen,Truth.base b a A init ans,by rw [eq]; exact ok⟩

theorem same (le : t < T) (old : m.Cut k c ans (z t)) (eq : (z (t+1) a).cell.epoch = k) :
    m.Cut k c ans (z (t+1)) ∧ Reachable (b.blend k) (b.screen k c (z t)) (b.screen k c (z (t+1))) := by
  obtain ⟨seen,stay|act⟩ := g.line.move m.spaced le old.epoch eq old.view
  all_goals
    have path : Reachable (b.blend k) (b.screen k c (z t)) (b.screen k c (z (t+1))) := by
      first | rw [stay]; exact .refl | exact Relation.ReflTransGen.single ⟨ω t,act⟩
    refine ⟨⟨eq,seen,?_,m.reach old.valid path⟩,path⟩
    obtain ⟨u,v,h,e⟩ := g.line.path t le
    rw [e]; exact Truth.next m.exactQuery old.view old.answer (m.correct _ _ _ _ old.valid) _ h

theorem region (low : s ≤ t) (hi : t ≤ T) (old : m.Cut k c ans (z s)) (atT : (z t a).cell.epoch = k) :
    m.Cut k c ans (z t) ∧ Reachable (b.blend k) (b.screen k c (z s)) (b.screen k c (z t)) := by
  induction t,low using Nat.le_induction with
  | base => exact ⟨old,.refl⟩
  | succ t lo ih =>
    have e : (z t a).cell.epoch = k := ((g.line.rise (Nat.le_succ _) hi a).trans_eq atT).antisymm
      (old.epoch.symm.trans_le (g.line.rise lo (by omega) a))
    obtain ⟨last,path⟩ := ih (by omega) e
    obtain ⟨next,one⟩ := g.same hi last atT; exact ⟨next,path.trans one⟩

end Study
end PopRAM.Release.Bus

set_option autoImplicit false
namespace PopRAM.Release.Bus.Study
open Calendar Drift
variable {n t s T k B r : ℕ} {Q C R : Type} {b : Bus Q C R} {ω : ℕ → Pair n}
    {z : ℕ → Fin n → Frame Q C R} {a : Fin n} {A : Finset (Fin n)} {init : Fin n → Q} {test : Inspect n Q}
    {m : b.Model A a init test} {c : C} {ans : Option R} (g : Study m ω z T B r)
include g

theorem simulate (hi : t ≤ T) (len : s+B ≤ t) (all : ∀ u, s ≤ u → u ≤ t → b.Common A k (z u)) :
    run (b.pair k) (bodies (z s)) (suffix s ω) B = bodies (z (s+B)) := by
  suffices ∀ j ≤ B, run (b.pair k) (bodies (z s)) (suffix s ω) j = bodies (z (s+j)) from this B le_rfl
  intro j le; induction j with
  | zero => rfl
  | succ j ih =>
    rw [run,ih (by omega),Nat.add_succ]
    exact (g.line.working m.sparse (by omega) ((all (s+j+1) (by omega) (by omega)).1 a g.line.mem)
      (all (s+j) (by omega) (by omega))).symm

theorem sample (hi : t ≤ T) (len : s+B ≤ t) (all : ∀ u, s ≤ u → u ≤ t → b.Common A k (z u))
    (start : m.Cut k c ans (z s)) : b.Sample test k (b.screen k c (z s)) (b.screen k c (z t)) := by
  have showAt (u) (l : s ≤ u) (h : u ≤ t) : b.screen k c (z u) = bodies (z u) :=
    (g.region l (h.trans hi) start ((all _ l h).1 _ g.line.mem)).1.view.complete (all _ l h).2
  have bound := len.trans hi
  refine ⟨suffix s ω,B,?_,?_⟩
  · rw [showAt _ le_rfl (by omega)]; exact g.inspect _ (by omega)
  have mid := (g.region (Nat.le_add_right _ _) bound start ((all _ (by omega) len).1 _ g.line.mem)).1
  rw [showAt _ le_rfl (by omega),g.simulate hi len all,←showAt _ (by omega) len]
  exact (g.region len hi mid ((all _ (by omega) le_rfl).1 _ g.line.mem)).2

theorem accurate (hi : t ≤ T) (len : s+2*B ≤ t) (active : k < b.last)
    (all : ∀ u, s ≤ u → u ≤ t → b.Common A k (z u)) (start : m.Cut k c ans (z s)) :
    (z t a).answer = ans := by
  have cuts (u) (l : s ≤ u) (h : u ≤ t) := g.region l (h.trans hi) start ((all _ l h).1 _ g.line.mem)
  have endp := (cuts t (by omega) le_rfl).1
  have good := endp.answer a endp.epoch
  cases ans with
  | none => cases e : (z t a).answer with
    | none => rfl
    | some r => have := good _ e; contradiction
  | some r =>
    obtain ⟨i,w⟩ := m.respondent _ _ _ _ start.valid
    have has : answered (z t a) := by
      apply g.line.reply g.links hi len active (fun u l h => (all _ l h).1)
      refine ⟨i,?_⟩; intro u l h j mem d tag
      have bound : u ≤ t := by omega
      obtain ⟨cut,path⟩ := cuts u l bound
      have known := all u l bound
      obtain ⟨query,due⟩ := w _ path
      rw [(cut.view j).issued (known.1 _ mem) _ tag]
      have e := (cut.view i).body.complete (known.2 _)
      have eq : (z u i).cell.epoch = k := by
        rcases (cut.view i).body.cap.eq_or_lt with eq|lt
        · exact eq
        have a := due _ lt; rw [←e] at a; exact (not_le.mpr (known.2 i) a).elim
      exact ⟨r,by rw [show (z u i).cell = ⟨k,b.screen k c (z u) i⟩ by rw [←e,←eq]]; exact query⟩
    obtain ⟨q,h⟩ := has; exact h.trans (good _ h).symm

end PopRAM.Release.Bus.Study

set_option autoImplicit false
namespace PopRAM.Release.Bus
open Calendar Drift Wire
variable {n t T k B r : ℕ} {Q C R : Type} {b : Bus Q C R} {ω : ℕ → Pair n}
    {z : ℕ → Fin n → Frame Q C R} {a : Fin n} {A : Finset (Fin n)} {init : Fin n → Q} {test : Inspect n Q}
    (m : b.Model A a init test)

def Model.At (z : Fin n → Frame Q C R) := ∃ c ans, m.Cut (z a).cell.epoch c ans z

namespace Study
variable {m} (g : Study m ω z T B r)
include g

theorem commit (hi : t ≤ T) (hist : ∀ u ≤ t, m.At (z u)) (go : b.Gate (z t (ω t).1.1) (z t (ω t).1.2)) :
    let k := (z t a).cell.epoch
    let d := b.wire.make (z t a)
    b.Common A k (z t) ∧ ∃ c, b.Visible k c (z t) ∧ ∃ y, b.Accepted k d (b.screen k c (z t)) y ∧
      ∃ ans, m.valid (k+1) d ans y := by
  let k := (z t a).cell.epoch
  obtain ⟨s,len,stage⟩ := g.line.gate g.pace g.slow hi rfl go
  let j := s+2*B
  have lo : j+2*B ≤ t := by unfold j; omega
  have all : ∀ u, j ≤ u → u ≤ t → b.Common A k (z u) := g.line.window m.spaced.steady g.links hi
    (show s+2*B ≤ t by omega) stage (fun u l h => g.line.eager m.live m.on (by omega))
  obtain ⟨c,ans,start⟩ := hist j (by omega)
  rw [(all j le_rfl (by omega)).1 _ g.line.mem] at start
  have active : k < b.last := by
    have lt := go.2.1; rw [((g.line.secure hi).leader _).mp go.1] at lt; exact lt
  have reply := g.accurate hi lo active all start
  have path := g.sample hi (show j+B ≤ t by omega) all start
  have endp := (g.region (by omega : j ≤ t) hi start rfl).1
  refine ⟨all t (by omega) le_rfl,c,endp.view,?_⟩
  have eq : b.wire.make (z t a) = b.propose k (b.screen k c (z t) a) ans := by
    change b.propose k (z t a).cell.body (z t a).answer = _
    rw [reply,(endp.view a).body.fresh rfl]
  rw [eq]; exact m.release _ _ _ _ _ active start.valid path

theorem course (hi : t ≤ T) : m.At (z t) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    cases t with
    | zero => rw [Model.At,show (z 0 a).cell.epoch = 0 by rw [g.line.start]; rfl]; exact ⟨b.first,g.initial⟩
    | succ t =>
      obtain ⟨x,y,ok,e⟩ := g.line.path t hi
      have prev : ∀ u ≤ t, m.At (z u) := fun u le => ih u (by omega) (by omega)
      by_cases go : b.Gate (z t (ω t).1.1) (z t (ω t).1.2)
      · obtain ⟨all,c,seen,v,next,ans,start⟩ := g.commit (by omega) prev go
        have head := ((g.line.secure (show t ≤ T by omega)).leader _).mp go.1
        have eq := congrArg (fun i => (z t i).cell.epoch) head
        have check := next
        have sent := seen.signal (y := v) (ω t) go eq all.2 (by rw [head]; exact check) ok
        have changed := (publish go ok).2.1
        have new : (z (t+1) a).cell.epoch = (z t a).cell.epoch+1 := by rw [e,←head,Wire.left,changed]
        rw [Model.At,new,e]; refine ⟨b.wire.make (z t (ω t).1.1),ans,⟨?_,sent.1,Truth.reset (g.line.top (by omega)) ans _ ok,?_⟩⟩
        · rw [←head,Wire.left,changed]
        rw [sent.2,head]; exact start
      obtain ⟨c,ans,cut⟩ := prev t le_rfl
      have eq : (z (t+1) a).cell.epoch = (z t a).cell.epoch := by rw [e]; exact (g.line.secure (by omega)).stationary _ ok go
      rw [Model.At,eq]; exact ⟨c,ans,(g.same hi cut eq).1⟩

theorem enabled (hi : t ≤ T) : ∃ u v, b.act (z t (ω t).1.1) (z t (ω t).1.2) = some (u,v) := by
  obtain ⟨c,ans,cut⟩ := g.course hi
  apply (cut.view _).permit (cut.view _) ((g.line.secure hi).unique (ω t)) (g.line.carries hi _) (g.line.carries hi _)
  intro go
  obtain ⟨all,d,seen,y,next,_⟩ := g.commit hi (fun u le => g.course (le.trans hi)) go
  rw [((g.line.secure hi).leader _).mp go.1]
  apply release rfl (g.line.eager m.live m.on hi a g.line.mem) (q := y a)
  rw [seen.complete all.2] at next; exact next a

end Study
end PopRAM.Release.Bus

set_option autoImplicit false
namespace PopRAM.Release.Bus
variable {Q C R : Type} {b : Bus Q C R} {x y u v : Frame Q C R} {k j : ℕ}

def frozenAt (j : ℕ) (x u : Frame Q C R) := u.cell.epoch = j → u.cell = x.cell ∧ u.tag = x.tag

def Echo (b : Bus Q C R) (j : ℕ) (x y u v : Frame Q C R) :=
  (frozenAt j x u ∧ frozenAt j y v) ∨
    x.cell.epoch = j ∧ y.cell.epoch = j ∧
    u.cell = ⟨j,(b.pair j x.cell.body y.cell.body).1⟩ ∧ v.cell = ⟨j,(b.pair j x.cell.body y.cell.body).2⟩ ∧
    u.tag = x.tag ∧ v.tag = y.tag

theorem unchanged (h : x.cell.epoch < k) (lt : j < b.due x.cell) {c}
    (e : b.hear x k c = some u) : frozenAt j x u := by
  intro old
  have ne : j ≠ k := by
    rintro rfl; rw [sleeping h lt e] at old; omega
  cases v : b.toEngine.visit x.cell k c with
  | none => simp [hear,v] at e
  | some y =>
    by_cases on : y.epoch = k
    · simp [hear,v,on] at e; subst u; exact (ne (old.symm.trans on)).elim
    simp [hear,v,on] at e; subst u; exact ⟨rfl,rfl⟩

theorem echo (h : b.act x y = some (u,v)) (left : j < b.due x.cell) (right : j < b.due y.cell)
    (leader : x.leader = true → j ≤ x.cell.epoch) : b.Echo j x y u v := by
  obtain ⟨⟨s,t⟩,e,eq⟩ := Option.map_eq_some_iff.mp h; cases eq
  change b.Echo j x y s t
  have stay (p : Frame Q C R) : frozenAt j p p := fun _ => ⟨rfl,rfl⟩
  unfold route at e; split at e
  · contradiction
  split at e
  · cases e; exact .inl ⟨stay _,stay _⟩
  split at e
  · rename_i go; have le := leader go.1
    obtain ⟨z,_,eq⟩ := Option.bind_eq_some_iff.mp e; split at eq
    · cases eq; exact .inl ⟨fun bad => False.elim (by omega),stay _⟩
    contradiction
  split at e
  · rename_i push
    obtain ⟨_,_,g⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨_,ok,eq⟩ := Option.map_eq_some_iff.mp g; cases eq
    exact .inl ⟨stay _,unchanged push.2.2.2 right ok⟩
  split at e
  · rename_i pull
    obtain ⟨_,_,g⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨_,ok,eq⟩ := Option.map_eq_some_iff.mp g; cases eq
    exact .inl ⟨unchanged pull.2.2.2 left ok,stay _⟩
  split at e
  · rename_i same; cases e
    by_cases a : x.cell.epoch = j
    · subst j; exact .inr ⟨rfl,same.symm,rfl,rfl,rfl,rfl⟩
    exact .inl ⟨fun t => (a t).elim,fun t => (a t).elim⟩
  cases e; exact .inl ⟨stay _,stay _⟩

end PopRAM.Release.Bus

set_option autoImplicit false
namespace PopRAM.Release.Bus
open Wire
variable {n : ℕ} {Q C R : Type} {b : Bus Q C R} {j : ℕ} {c : C} {ans : Option R}
    {z : Fin n → Frame Q C R} {x : Fin n → Q} {u v : Frame Q C R}

def agrees (j : ℕ) (c : C) (q : Q) (x : Frame Q C R) := x.cell.epoch = j →
  x.cell.body = q ∧ ∀ d, x.tag = some d → d = c

def Stamp (j : ℕ) (c : C) (x : Fin n → Q) (z : Fin n → Frame Q C R) := ∀ i, agrees j c (x i) (z i)

theorem Visible.stamped (h : b.Visible j c z) : Stamp j c (b.screen j c z) z :=
  fun i e => ⟨(h i).body.fresh e,(h i).issued e⟩

theorem Stamp.reply (h : Stamp j c x z) (eq : b.Exact) (old : Truth j ans z) (answers : b.Query j c ans x)
    (p : Pair n) (ok : b.act (z p.1.1) (z p.1.2) = some (u,v)) : Truth j ans (replace z p u v) := by
  have source (i r) (q : b.query j c (z i).cell = some r) : ans = some r := by
    have atI := eq _ _ _ _ q
    apply answers i r; rw [←(h i atI).1,show Node.mk j (z i).cell.body = (z i).cell by rw [←atI]]; exact q
  have known (i) (e : (z i).cell.epoch = j) := (h i e).2
  intro i; by_cases l : i = p.1.1
  · subst i; rw [Wire.left]; exact (origin ok).1.trueAt (old _) (old _) (known _) (source _)
  by_cases r : i = p.1.2
  · subst i; rw [Wire.right]; exact (origin ok).2.trueAt (old _) (old _) (known _) (source _)
  rw [restore _ _ _ _ _ l r]; exact old i

theorem Stamp.next (h : Stamp j c x z) (sp : b.Spaced) (p : Pair n) (e : b.Echo j (z p.1.1) (z p.1.2) u v) :
    ∃ y, Reachable (b.blend j) x y ∧ Stamp j c y (replace z p u v) := by
  rcases e with ⟨l,r⟩|⟨a,d,g,f,t,s⟩
  · refine ⟨x,.refl,?_⟩
    intro i atI; by_cases left : i = p.1.1
    · subst i; rw [Wire.left] at atI ⊢; rw [(l atI).1,(l atI).2]; rw [(l atI).1] at atI; exact h _ atI
    by_cases right : i = p.1.2
    · subst i; rw [Wire.right] at atI ⊢; rw [(r atI).1,(r atI).2]; rw [(r atI).1] at atI; exact h _ atI
    rw [restore _ _ _ _ _ left right] at atI ⊢; exact h _ atI
  obtain ⟨l,tag⟩ := h _ a
  obtain ⟨r,packet⟩ := h _ d
  rw [l,r] at g f
  refine ⟨step (b.pair j) x p,?_,?_⟩
  · by_cases same : b.pair j (x p.1.1) (x p.1.2) = (x p.1.1,x p.1.2)
    · have frozen : step (b.pair j) x p = x := by funext i; rw [step,same]; split_ifs <;> subst_vars <;> rfl
      rw [frozen]; exact .refl
    exact Relation.ReflTransGen.single ⟨p,by funext i; rw [step,step,sp.live same]⟩
  intro i; by_cases left : i = p.1.1
  · subst i; rw [Wire.left,step,if_pos rfl]; intro _; rw [g,t]; exact ⟨rfl,tag⟩
  by_cases right : i = p.1.2
  · subst i; rw [Wire.right,step,if_neg p.property.symm,if_pos rfl]; intro _; rw [f,s]; exact ⟨rfl,packet⟩
  rw [restore _ _ _ _ _ left right,step,if_neg left,if_neg right]; exact h i

end PopRAM.Release.Bus

set_option autoImplicit false
namespace PopRAM.Release.Bus
open Wire
variable {n t T B r j : ℕ} {Q C R : Type} {b : Bus Q C R} {ω : ℕ → Pair n}
    {z : ℕ → Fin n → Frame Q C R} {a : Fin n} {A : Finset (Fin n)} {init : Fin n → Q} {test : Inspect n Q}
    (m : b.Model A a init test)

def Model.Page (j : ℕ) (z : Fin n → Frame Q C R) :=
  ∃ c ans y, m.valid j c ans y ∧ Stamp j c y z ∧ Truth j ans z

theorem Model.page {v : Fin n → Frame Q C R} (atV : m.At v) : m.Page (v a).cell.epoch v := by
  obtain ⟨c,ans,cut⟩ := atV; exact ⟨c,ans,_,cut.valid,cut.view.stamped,cut.answer⟩

namespace Study
variable {m} (g : Study m ω z T B r)
include g

theorem later (lt : t < T) (behind : j < (z (t+1) a).cell.epoch) :
    j ≤ (z t a).cell.epoch ∧ ∀ i, j < b.due (z t i).cell := by
  obtain ⟨u,v,ok,e⟩ := g.line.path t lt
  by_cases gate : b.Gate (z t (ω t).1.1) (z t (ω t).1.2)
  · have head := ((g.line.secure lt.le).leader _).mp gate.1
    have up : (z (t+1) a).cell.epoch = (z t a).cell.epoch+1 := by rw [e,←head,Wire.left,(publish gate ok).2.1]
    have le : j ≤ (z t a).cell.epoch := by omega
    have on := (g.commit lt.le (fun _ h => g.course (h.trans lt.le)) gate).1
    exact ⟨le,fun i => le.trans_lt (on.2 i)⟩
  rw [e,(g.line.secure lt.le).stationary _ ok gate] at behind
  obtain ⟨c,ans,h⟩ := g.course lt.le
  exact ⟨behind.le,fun i => behind.trans_le (h.view i).body.ready⟩

theorem history (hi : t ≤ T) (le : j ≤ (z t a).cell.epoch) : m.Page j (z t) := by
  induction t with
  | zero =>
    have eq : (z 0 a).cell.epoch = 0 := by rw [g.line.start]; rfl
    rw [show j = (z 0 a).cell.epoch by omega]; exact m.page (g.course hi)
  | succ t ih =>
    rcases le.eq_or_lt with e|lt
    · rw [e]; exact m.page (g.course hi)
    obtain ⟨before,due⟩ := g.later hi lt
    obtain ⟨c,ans,y,h,stamp,truth⟩ := ih (by omega) before
    obtain ⟨u,v,ok,e⟩ := g.line.path t hi
    have lead : (z t (ω t).1.1).leader = true → j ≤ (z t (ω t).1.1).cell.epoch := by
      intro l; rw [((g.line.secure (by omega)).leader _).mp l]; exact before
    obtain ⟨y',path,mark⟩ := stamp.next m.spaced (ω t) (echo ok (due _) (due _) lead)
    rw [e]; exact ⟨c,ans,y',m.reach h path,mark,stamp.reply m.exactQuery truth (m.correct _ _ _ _ h) _ ok⟩

end Study
end PopRAM.Release.Bus

set_option autoImplicit false
namespace PopRAM.Release.Bus
open Wire
variable {Q C R : Type} {b : Bus Q C R} {x y u v : Frame Q C R}

def Bare (x : Frame Q C R) := x.relay = false → x.tag = none ∧ x.answer = none

theorem noTag (ok : b.act x y = some (u,v)) (l : Bare x) (r : Bare y) :
    (u.relay = false → u.tag = none) ∧ (v.relay = false → v.tag = none) := by
  have save {p q : Frame Q C R} {k c} (h : b.hear p k c = some q) (off : p.relay = false)
      (none : p.tag = Option.none) : q.tag = Option.none := by
    cases e : b.toEngine.visit p.cell k c with
    | none => simp [hear,e] at h
    | some a =>
      by_cases eq : a.epoch = k
      · simp [hear,e,eq,off] at h; subst q; rfl
      simp [hear,e,eq] at h; subst q; exact none
  have follow := stepFacts ok
  rw [follow.1.2.1,follow.2.1.2.1]
  obtain ⟨⟨s,t⟩,e,eq⟩ := Option.map_eq_some_iff.mp ok; cases eq
  change (x.relay = false → s.tag = none) ∧ (y.relay = false → t.tag = none)
  have keep {p q : Frame Q C R} (h : q.tag = p.tag) (d : Bare p) (off : p.relay = false) := h.trans (d off).1
  cases b.lawful e with
  | quiet a c => exact ⟨keep a.2 l,keep c.2 r⟩
  | publish _ _ h _ other => exact ⟨fun off => save h off (l off).1,keep other.2 r⟩
  | push _ _ h other => exact ⟨keep other.2 l,fun off => save h off (r off).1⟩
  | pull _ _ h other => exact ⟨fun off => save h off (l off).1,keep other.2 r⟩
  | meet _ _ _ _ tags => exact ⟨keep tags.1 l,keep tags.2 r⟩

theorem Bare.pair (ok : b.act x y = some (u,v)) (l : Bare x) (r : Bare y) : Bare u ∧ Bare v := by
  have tags := noTag ok l r
  obtain ⟨⟨s,t⟩,e,eq⟩ := Option.map_eq_some_iff.mp ok; cases eq
  have empty {i j k : Frame Q C R} (off : i.relay = false) (old : Bare i) (kept : carried i k) (n : ℕ) :
      (b.revise i j k n).answer = none := by
    have no : k.answer = none := by
      cases a : k.answer with
      | none => rfl
      | some r => have h := (kept _ a).2; rw [(old off).2] at h; contradiction
    simp [revise,change,listenTo,(old off).1,no]
  have f := routed e
  exact ⟨fun off => ⟨tags.1 off,empty (f.1.2.1.symm.trans off) l (carry e).1 _⟩,
    fun off => ⟨tags.2 off,empty (f.2.2.1.symm.trans off) r (carry e).2 _⟩⟩

variable {n T t : ℕ} {ω : ℕ → Pair n} {z : ℕ → Fin n → Frame Q C R} {a : Fin n} {A : Finset (Fin n)} {init : Fin n → Q}

theorem Line.bare (line : b.Line ω A a init z T) (hi : t ≤ T) (i) : Bare (z t i) := by
  induction t generalizing i with
  | zero => rw [line.start]; unfold Bare startAll Bus.start; cases decide (i ∈ A) <;> simp
  | succ t ih =>
    obtain ⟨x,y,h,e⟩ := line.path t hi
    have yes := Bare.pair h (ih (by omega) _) (ih (by omega) _)
    rw [e]; by_cases l : i = (ω t).1.1
    · subst i; rw [Wire.left]; exact yes.1
    by_cases r : i = (ω t).1.2
    · subst i; rw [Wire.right]; exact yes.2
    rw [restore _ _ _ _ _ l r]; exact ih (by omega) _

end PopRAM.Release.Bus

set_option autoImplicit false
namespace PopRAM.Release.Bus
open Wire
variable {Q C R : Type} (b : Bus Q C R)

/-- A stamp predicate can depend on the bit's timetable. Sleeping cells
skip all the intermediate epochs, even though the logical replay does not. -/
structure Legal (P : Node Q → Prop) : Prop where
  take : ∀ x c q, P x → b.take (b.due x) c x.body = some q → P ⟨b.due x,q⟩
  react : ∀ k x y, P ⟨k,x⟩ → P ⟨k,y⟩ → P ⟨k,(b.pair k x y).1⟩ ∧ P ⟨k,(b.pair k x y).2⟩

variable {b} {P : Node Q → Prop} {x y u v : Frame Q C R}

theorem Legal.deliver (l : b.Legal P) {k c} (old : P x.cell) (sent : b.hear x k c = some u) : P u.cell := by
  rcases b.toEngine.visits (b.wire.listen x k c u sent) with same|⟨stampEq,due,h⟩
  · change u.cell = x.cell at same; rwa [same]
  change k = b.due x.cell at due; rw [due] at h stampEq
  change u.cell.epoch = b.due x.cell at stampEq
  have ok := l.take _ _ _ old h
  rw [←stampEq] at ok; exact ok

theorem Legal.step (l : b.Legal P) (old : P x.cell) (other : P y.cell) (ok : b.act x y = some (u,v)) :
    P u.cell ∧ P v.cell := by
  obtain ⟨⟨s,t⟩,e,eq⟩ := Option.map_eq_some_iff.mp ok; cases eq
  change P s.cell ∧ P t.cell
  have keep {i j : Frame Q C R} (p : P i.cell) (q : b.wire.Quiet i j) : P j.cell := by
    rwa [show j.cell = i.cell from q.1]
  cases b.lawful e with
  | quiet a d => exact ⟨keep old a,keep other d⟩
  | publish _ _ h _ q => exact ⟨l.deliver old h,keep other q⟩
  | push _ _ h q => exact ⟨keep old q,l.deliver other h⟩
  | pull _ _ h q => exact ⟨l.deliver old h,keep other q⟩
  | meet a d h g _ =>
    simp only [wire] at a d h g; rw [h,g]
    exact l.react _ _ _ (by rw [←a]; exact old) (by rw [←d]; exact other)

variable {n T t : ℕ} {ω : ℕ → Pair n} {z : ℕ → Fin n → Frame Q C R} {a : Fin n} {A : Finset (Fin n)} {init : Fin n → Q}

theorem Line.legal (line : b.Line ω A a init z T) (starts : ∀ i, P ⟨0,init i⟩) (rule : b.Legal P)
    (hi : t ≤ T) (i) : P (z t i).cell := by
  induction t generalizing i with
  | zero => rw [line.start]; exact starts i
  | succ t ih =>
    obtain ⟨x,y,h,e⟩ := line.path t hi
    have yes := rule.step (ih (by omega) _) (ih (by omega) _) h
    rw [e]; by_cases l : i = (ω t).1.1
    · subst i; rw [Wire.left]; exact yes.1
    by_cases r : i = (ω t).1.2
    · subst i; rw [Wire.right]; exact yes.2
    rw [restore _ _ _ _ _ l r]; exact ih (by omega) _

end PopRAM.Release.Bus

set_option autoImplicit false
namespace PopRAM.Release.Bus
open Wire
variable {n t T B r : ℕ} {Q C R : Type} {b : Bus Q C R} {ω : ℕ → Pair n}
    {z : ℕ → Fin n → Frame Q C R} {a : Fin n} {A : Finset (Fin n)} {init : Fin n → Q} {test : Inspect n Q}
    (m : b.Model A a init test)

/-- Only the synchronous descriptions are needed to cover the physical run.
In particular a dormant bit has no fine clock, packet, or reply. -/
def Model.Codes (awake : Node Q → Prop) (P : Fin n → Frame Q C R → Prop) := ∀ k c ans y, k ≤ b.last → m.valid k c ans y →
  (∀ i ∈ A, ∀ f, k*b.stride ≤ f+b.stride → f+b.stride < k*b.stride+3*b.stride →
    ∀ w, w = none ∨ w = ans → P i ⟨decide (i=a),true,f,⟨k,y i⟩,some c,w⟩) ∧
  (∀ i ∉ A, awake ⟨k,y i⟩ → P i ⟨false,false,0,⟨k,y i⟩,none,none⟩)

variable {m}

theorem Study.codes (g : Study m ω z T B r) {P : Fin n → Frame Q C R → Prop} {awake : Node Q → Prop}
    (starts : ∀ i, awake ⟨0,init i⟩) (legal : b.Legal awake) (codes : m.Codes awake P)
    (hi : t ≤ T) (i : Fin n) : P i (z t i) := by
  obtain ⟨c,ans,y,ok,stamp,truth⟩ := g.history hi (g.line.top hi i)
  obtain ⟨body,tag⟩ := stamp i rfl
  obtain ⟨relay,sleep⟩ := codes _ _ _ _ ((g.line.secure hi).valid.bounded i).2 ok
  have role : (z t i).leader = decide (i=a) := by rw [Bool.eq_iff_iff,decide_eq_true_eq,(g.line.secure hi).leader]
  by_cases on : i ∈ A
  · have enabled := ((g.line.tracks hi).relay i).mpr on
    obtain ⟨d,e⟩ := g.line.tag hi on
    have packet : (z t i).tag = some c := e.trans (congrArg some (tag d e))
    have reply : (z t i).answer = none ∨ (z t i).answer = ans := by
      cases e : (z t i).answer with
      | none => exact .inl rfl
      | some r => exact .inr (truth i rfl r e).symm
    obtain ⟨_,_,cut⟩ := g.course hi
    have close := (cut.view i).body.ready.trans (g.line.eager m.live m.on hi i on)
    obtain ⟨lo,h⟩ := g.line.narrow g.pace g.slow g.links hi i on close
    have code := relay i on _ lo h _ reply
    rw [←role,←enabled,←body,←packet] at code; exact code
  have off := Bool.eq_false_iff.mpr (mt ((g.line.tracks hi).relay i).mp on)
  have notLeader : (z t i).leader = false := by
    apply Bool.eq_false_iff.mpr; intro lead; apply on; rw [((g.line.secure hi).leader _).mp lead]; exact g.line.mem
  obtain ⟨noTag,noAnswer⟩ := g.line.bare hi i off
  have code := sleep i on (by rw [←body]; exact g.line.legal starts legal hi i)
  have eq : z t i = ⟨false,false,0,⟨(z t i).cell.epoch,y i⟩,none,none⟩ := by
    change Frame.mk (z t i).leader (z t i).relay (z t i).fine ⟨(z t i).cell.epoch,(z t i).cell.body⟩ (z t i).tag (z t i).answer = _
    rw [notLeader,off,g.line.passive hi i on,body,noTag,noAnswer]
  exact (congrArg (P i) eq).mpr code

end PopRAM.Release.Bus

set_option autoImplicit false
namespace PopRAM.Boot.Factory
open Release Calendar Drift
variable {n u v B r : ℕ} {Q C R D : Type} (f : Factory u v Q C R)
    {lab : Fin n → Option (Fin u)} {a : Fin n} {p : Fin n → Option ℕ}

def survey (test : Bus.Inspect n Q) : f.Survey n where
  hire z := test.hire (fun i => match z i with
    | .inl ⟨_,_,.work x⟩ => x.cell.body
    | _ => f.first)
  load z := test.load (fun i => match z i with
    | .inl ⟨_,_,.work x⟩ => x.cell.body
    | _ => f.first)

theorem study {test : Bus.Inspect n Q} (m : f.bus.Model (hubs lab a p) a (f.init lab a p) test)
    {ω : ℕ → Pair n} {z : ℕ → Fin n → Frame Q C R} {T : ℕ}
    (slow : 4*r < f.bus.stride) (h : f.Checked (f.survey test) lab a p ω z T B r) :
    Bus.Study m ω z T B r :=
  ⟨h.line,h.pace,slow,h.links,fun t ht => ⟨h.hired t ht,h.mixed t ht⟩⟩

structure Program (test : Bus.Inspect n Q) (read : D → Option (Fin u) × Frame Q C R)
    (lab : Fin n → Option (Fin u)) (a : Fin n) (p : Fin n → Option ℕ) where
  model : f.bus.Model (hubs lab a p) a (f.init lab a p) test
  awake : Node Q → Prop
  start : ∀ i, awake ⟨0,f.init lab a p i⟩
  legal : f.bus.Legal awake
  codes : model.Codes awake (fun i x => ∃ d, read d = (lab i,x))

theorem efficient {test : Bus.Inspect n Q} {read : D → Option (Fin u) × Frame Q C R}
    (slow : 4*r < f.bus.stride) (B : ℕ)
    (build : ∀ a p, Assign lab a f.slots p → Nonempty (f.Program test read lab a p)) :
    f.unblocked (f.survey test) lab B r ∧ f.covered (f.survey test) read lab B r := by
  constructor
  · intro a p assigned ω z t _ h
    obtain ⟨prog⟩ := build _ _ assigned
    exact (f.study prog.model slow h).enabled le_rfl
  intro a p assigned ω z h t hi i
  obtain ⟨prog⟩ := build _ _ assigned
  exact (f.study prog.model slow h).codes prog.start prog.legal prog.codes hi i

end PopRAM.Boot.Factory

set_option autoImplicit false
namespace PopRAM.Rom
open Slow Slow.CPU Slow.Layout
variable {m u v w : ℕ} {code : List Instr} {input : Fin u → ℕ}

def relocate : Instr → Instr
  | .jge r _ => .jge r 2
  | i => i

def target (ip : ℕ) (i : Instr) (ret : Fin 4) : ℕ :=
  match i with
  | .jge _ z => if ret.val = 2 then z else ip+1
  | _ => ip+1

def rom (m : ℕ) (i : Instr) := [relocate i, .jge m 0, .jge m 0]

def reset (s : MState w) (ip : ℕ) := {s with ip := ip}

set_option maxHeartbeats 1200000 in
theorem transfer {s t : MState w} {i : Instr} (atPC : code[s.ip]? = some i) (act : ramStep code m s = some t) :
    ∃ j : Fin 4, (j.val = 1 ∨ j.val = 2) ∧ target s.ip i j = t.ip ∧
      ramStep (rom m i) m (reset s 0) = some (reset t j.val) := by
  cases i with
  | jge x z =>
    simp only [ramStep,atPC] at act
    by_cases pos : 0 ≤ (s.reg x).toInt
    · refine ⟨2,.inr rfl,?_⟩; split at act <;> cases act
      rename_i h; simp [target,rom,ramStep,relocate,reset,pos,show x < m ∧ x ∈ s.written from h,readable] at *
    refine ⟨1,.inl rfl,?_⟩; split at act <;> cases act
    rename_i h; simp [target,rom,ramStep,relocate,reset,pos,show x < m ∧ x ∈ s.written from h,readable] at *
  | _ =>
    refine ⟨1,.inl rfl,?_⟩
    simp only [ramStep,atPC] at act
    repeat' first | contradiction | (cases act; simp_all [target,rom,ramStep,relocate,reset,readable,MState.nextRAM,MState.set]) | (split at act)

abbrev Chip (m u v w : ℕ) := CPU 3 m u v w
abbrev Tile (m u v w : ℕ) := Census.Card m u v w

def go (hw : 0 < w) (i : Instr) : Machine (Chip m u v w) (Tile m u v w) :=
  cpu hw (rom m i) id (.fetch 3)

def cards (m v : ℕ) (input : Fin u → ℕ) (s : MState w) :=
  store 0 s.nRead s.nPrint (mirror m v input s)

def goal (j : Fin 4) (out : Multiset (Tile m u v w)) (q : Chip m u v w) (xs : Multiset (Tile m u v w)) :=
  q = .fetch j ∧ xs = out

def Can (hw : 0 < w) (i : Instr) (j : Fin 4) (out : Multiset (Tile m u v w))
    (q : Chip m u v w) (xs : Multiset (Tile m u v w)) := ∃ k, Wins (go hw i) (goal j out) k q xs

theorem beginAt (hw : 0 < w) {s t : MState w} {i : Instr} (valid : Valid input s)
    (atPC : code[s.ip]? = some i) (act : ramStep code m s = some t) (pr : t.nPrint ≤ v) :
    ∃ j : Fin 4, (j.val = 1 ∨ j.val = 2) ∧ target s.ip i j = t.ip ∧
      Can hw i j (cards m v input t) (.fetch 0) (cards m v input s) := by
  obtain ⟨j,h,e,pass⟩ := transfer atPC act
  have wire : ImplementsCPU (go (m := m) (u := u) (v := v) hw i) hw (rom m i) id (.fetch 3) := fun _ => rfl
  have ok : Valid input (reset s 0) := ⟨valid.input,valid.output⟩
  have ret : pc 3 j.val = j := Fin.ext (min_eq_right (by omega))
  have after : Runs (go hw i) (goal j (cards m v input t)) (rom m i) id 0 input (reset t j.val) 0 := by
    apply Wins.done; refine ⟨?_,rfl⟩; change CPU.fetch (pc 3 j.val) = _; rw [ret]
  exact ⟨j,h,e,_,instruction wire (reset s 0) (reset t j.val) 0 ok (by change 0 < 3; decide) pass pr after⟩

end PopRAM.Rom

set_option autoImplicit false
namespace PopRAM.Rom
open Slow Slow.CPU
variable {m u v w : ℕ} {hw : 0 < w} {i : Instr} {j : Fin 4} {xs out : Multiset (Tile m u v w)}
    {q q' : Chip m u v w}

theorem disabled {a : Fin 4} (ha : a.val = 1 ∨ a.val = 2) (x : Tile m u v w) :
    go hw i (.fetch a) x = none := by
  rcases ha with e|e <;> simp [go,cpu,rom,e,ask,direct,index]

theorem Can.exit {a : Fin 4} (h : Can hw i j out (.fetch a) xs) (ha : a.val = 1 ∨ a.val = 2) :
    a = j ∧ xs = out := by
  obtain ⟨k,p⟩ := h
  cases p with
  | done e => exact ⟨CPU.fetch.inj e.1,e.2⟩
  | ask en _ => obtain ⟨x,_,e⟩ := en; exact (e (disabled ha x)).elim

theorem Can.opened (h : Can hw i j out q xs) (ne : q ≠ .fetch j) :
    (∃ x ∈ xs, go hw i q x ≠ none) ∧ ∀ x t q' y, xs = x ::ₘ t → go hw i q x = some (q',y) →
      Can hw i j out q' (y ::ₘ t) := by
  obtain ⟨k,p⟩ := h
  cases p with
  | done e => exact (ne e.1).elim
  | ask en f => exact ⟨en,fun x t q' y r a => ⟨_,f x t q' y r a⟩⟩

theorem Can.follows (h : Can hw i j out q xs) (hj : j.val = 1 ∨ j.val = 2)
    {x y t} (eq : xs = x ::ₘ t) (e : go hw i q x = some (q',y)) : Can hw i j out q' (y ::ₘ t) := by
  have ne : q ≠ .fetch j := by rintro rfl; rw [disabled hj] at e; contradiction
  exact (h.opened ne).2 _ _ _ _ eq e

end PopRAM.Rom

set_option autoImplicit false
namespace PopRAM.Rom
open Slow Slow.CPU Slow.Column Slow.Hand Slow.Layout
variable {m u v w : ℕ} {hw : 0 < w} {i : Instr} {j : Fin 4}
    {q : Chip m u v w} {x y : Tile m u v w}

def offset : Part → ℕ
  | .first _ => 0
  | .second .. => 1
  | .last .. => 2

def skip (w : ℕ) : Instr → ℕ
  | .copyInd .. | .storeInd .. => w
  | _ => 0

def Aligned (i : Instr) (t : ℕ) : Chip m u v w → Prop
  | .fetch a => (a.val = 0 ∧ t = 0) ∨ (a.val = 1 ∨ a.val = 2)
  | .indirect a d _ => a.val = 0 ∧ skip w i = w ∧ t = 1+d.val
  | .pass a _ d p => a.val = 0 ∧ t = 1+skip w i+3*d.val+offset p

theorem last {t : ℕ} (h : Aligned i t q) (fin : 1+4*w ≤ t) :
    ∃ a : Fin 4, (a.val = 1 ∨ a.val = 2) ∧ q = .fetch a := by
  have le : skip w i ≤ w := by cases i <;> simp [skip]
  cases q with
  | fetch a => exact ⟨a,by simp only [Aligned] at h; omega,rfl⟩
  | indirect => simp only [Aligned] at h; omega
  | pass a d r p => have bound : offset p ≤ 2 := by cases p <;> simp [offset]
                    simp only [Aligned] at h; omega

theorem pipeStart (i : Instr) (hw : 0 < w) (d : Option (Address m u v)) (b : Bool) :
    Aligned (w := w) i (1+skip w i) (pipe (rom m i) id 0 d 0 (.first b)) := by simp [pipe,place,hw,Aligned,offset]

theorem tap_ok {K : Type} [DecidableEq K] {k : K} {S I O : Type} {f : Bool → S × Bool}
    {x y : Hand I O K} {q : S} (h : tap k f x = some (q,y)) : q = (f x.bit).1 := by
  unfold tap at h; split at h <;> cases h; rfl

theorem fetched (e : go hw i (.fetch 0) x = some (q,y)) : Aligned i 1 q := by
  change ask hw (rom m i) id 0 (relocate i) x = _ at e
  cases i with
  | jge r z =>
    cases k : direct (m := m) (u := u) (v := v) r <;> simp only [ask,relocate,k] at e
    · contradiction
    rw [tap_ok e]; cases x.bit <;> simp [enter,pc,Aligned,rom]
  | read d => cases x <;> simp [ask,relocate,cursorRead] at e
              rename_i a; cases a <;> simp [cursorRead] at e; cases e; simp [pipe,place,hw,Aligned,skip,offset]
  | print d => cases x <;> simp [ask,relocate,cursorPrint] at e
               rename_i a; cases a <;> simp [cursorPrint] at e; cases e; simp [pipe,place,hw,Aligned,skip,offset]
  | _ => simp [ask,relocate,jump] at e; obtain ⟨rfl,rfl⟩ := e
         simp [pipe,place,seek,hw,Aligned,skip,offset]

end PopRAM.Rom

set_option autoImplicit false
namespace PopRAM.Rom
open Slow Slow.CPU Slow.Column Slow.Hand Slow.Layout
variable {m u v w t : ℕ} {hw : 0 < w} {i : Instr} {j : Fin 4}
    {q q' : Chip m u v w} {x y : Tile m u v w}

theorem advance (on : Aligned i t q) (e : go hw i q x = some (q',y)) : Aligned i (t+1) q' := by
  cases q with
  | fetch a =>
    rcases on with ⟨eq,rfl⟩|stop
    · rw [show a = 0 from Fin.ext eq] at e; exact fetched e
    rw [disabled stop] at e; contradiction
  | indirect a d val =>
    obtain ⟨zero,start,rfl⟩ := on
    cases k : (rom m i)[a.val]?.bind (fun I => direct (m := m) (u := u) (v := v) (pointer I)) <;> simp only [go,cpu,k] at e
    · contradiction
    rw [tap_ok e]; by_cases bound : d.val+1 < w
    · simp [seek,bound,Aligned,zero,start]; all_goals omega
    simp [seek,bound,pipe,place,hw,Aligned,offset,zero,start]; all_goals omega
  | pass a addr d p =>
    obtain ⟨zero,rfl⟩ := on
    cases k : (rom m i)[a.val]?.bind (fun I => job w I addr) <;> simp only [go,cpu,k] at e
    · contradiction
    cases p <;> simp only [reply] at e <;> rw [tap_ok e]
    · simp [pipe,place,d.isLt,Aligned,offset,zero]
    · simp [pipe,place,d.isLt,Aligned,offset,zero]
    by_cases bound : d.val+1 < w
    · simp [pipe,place,bound,Aligned,offset,zero]; all_goals omega
    simp [pipe,place,bound,enter,pc,Aligned,zero,rom]

theorem advanceOrWait (on : Aligned i t q) (e : (∃ x y : Tile m u v w, go hw i q x = some (q',y)) ∨
    ∃ a : Fin 4, (a.val = 1 ∨ a.val = 2) ∧ q' = .fetch a) : Aligned i (t+1) q' := by
  rcases e with ⟨x,y,h⟩|⟨a,h,rfl⟩
  · exact advance on h
  exact .inr h

end PopRAM.Rom

set_option autoImplicit false
namespace PopRAM.Rom
open Slow Slow.CPU
variable {m u v w t : ℕ} {hw : 0 < w} {i : Instr} {j : Fin 4}
    {q q' : Chip m u v w} {x y : Tile m u v w} {xs out : Multiset (Tile m u v w)}

def Returned : Chip m u v w → Prop
  | .fetch a => a.val = 1 ∨ a.val = 2
  | _ => False

def tick (w : ℕ) (i : Instr) (s : ℕ) := s - min (s-1) (w - skip w i)

def Fits (i : Instr) (t : ℕ) (q : Chip m u v w) := Aligned i (tick w i t) q

theorem Fits.hold (ret : Returned q) : Fits i (t+1) q := by
  cases q with
  | fetch a => exact .inr ret
  | _ => contradiction

theorem Fits.pause (h : Fits i t q) (pause : tick w i (t+1) = tick w i t) : Fits i (t+1) q := by
  unfold Fits; rw [pause]; exact h

theorem Fits.run (h : Fits i t q) (active : tick w i (t+1) ≠ tick w i t) (act : go hw i q x = some (q',y)) :
    Fits i (t+1) q' := by
  unfold Fits; rw [show tick w i (t+1) = tick w i t + 1 by unfold tick at *; omega]
  exact advance h act

theorem Fits.finish (h : Fits i (1+4*w) q) : ∃ a : Fin 4, (a.val = 1 ∨ a.val = 2) ∧ q = .fetch a := by
  have skipBound : skip w i ≤ w := by cases i <;> simp [skip]
  cases q with
  | fetch a => exact ⟨a,by simp only [Fits,Aligned,tick] at h; omega,rfl⟩
  | indirect => simp only [Fits,Aligned,tick] at h; omega
  | pass a d r p =>
    have bound : offset p ≤ 2 := by cases p <;> simp [offset]
    simp only [Fits,Aligned,tick] at h; omega

theorem Fits.column {d : Fin w} {p : Part} {a addr}
    (h : Fits i t (CPU.pass a addr d p : Chip m u v w)) (active : tick w i (t+1) ≠ tick w i t) :
    t = 1+w+3*d.val+offset p := by
  have le : skip w i ≤ w := by cases i <;> simp [skip]
  simp only [Fits,Aligned,tick] at h active; omega

end PopRAM.Rom

set_option autoImplicit false
namespace PopRAM.Rom
open Slow Slow.CPU
variable {m u v w t : ℕ} {hw : 0 < w} {i : Instr} {j : Fin 4}
    {q q' : Chip m u v w} {x y : Tile m u v w} {xs out ys : Multiset (Tile m u v w)}

def Wait (i : Instr) (t : ℕ) (q : Chip m u v w) := Returned q ∨ tick w i (t+1) = tick w i t

def Next (hw : 0 < w) (i : Instr) (t : ℕ) (q : Chip m u v w) (xs : Multiset (Tile m u v w))
    (q' : Chip m u v w) (ys : Multiset (Tile m u v w)) :=
  (Wait i t q ∧ q' = q ∧ ys = xs) ∨ (¬Wait i t q ∧ ∃ x y zs,
      xs = x ::ₘ zs ∧ ys = y ::ₘ zs ∧ go hw i q x = some (q',y))

structure Frame (hw : 0 < w) (i : Instr) (j : Fin 4) (out : Multiset (Tile m u v w)) (t : ℕ)
    (q : Chip m u v w) (xs : Multiset (Tile m u v w)) : Prop where
  ret : j.val = 1 ∨ j.val = 2
  fit : Fits i t q
  can : Can hw i j out q xs

theorem Frame.enable (h : Frame hw i j out t q xs) (run : ¬Wait i t q) : ∃ x ∈ xs, go hw i q x ≠ none :=
  (h.can.opened (by rintro rfl; exact run (.inl h.ret))).1

theorem Frame.step (h : Frame hw i j out t q xs) (e : Next hw i t q xs q' ys) : Frame hw i j out (t+1) q' ys := by
  rcases e with ⟨hold,rfl,rfl⟩|⟨live,x,y,zs,eq,rfl,action⟩
  · exact ⟨h.ret,hold.elim Fits.hold h.fit.pause,h.can⟩
  exact ⟨h.ret,h.fit.run (fun a => live (.inr a)) action,h.can.follows h.ret eq action⟩

theorem Frame.done (h : Frame hw i j out (1+4*w) q xs) : q = .fetch j ∧ xs = out := by
  obtain ⟨a,v,rfl⟩ := h.fit.finish
  obtain ⟨rfl,e⟩ := h.can.exit v; exact ⟨rfl,e⟩

end PopRAM.Rom

set_option autoImplicit false
namespace PopRAM.Rom
open Slow Slow.CPU
variable {m u v w h T : ℕ} {code : List Instr} {input : Fin u → ℕ} {endState s : MState w}

/-- Exact padded instruction positions, including times after return. -/
structure Path (code : List Instr) (m v : ℕ) (input : Fin u → ℕ) (endState : MState w) (T h : ℕ) (s : MState w) : Prop where
  current : runSteps w code m (List.ofFn input) h = some s
  finalState : runSteps w code m (List.ofFn input) T = some endState
  valid : Valid input s
  print : endState.nPrint ≤ v
  time : h ≤ T

theorem Path.init (finish : runSteps w code m (List.ofFn input) T = some endState) (pr : endState.nPrint ≤ v) :
    Path code m v input endState T 0 (MState.init (List.ofFn input)) :=
  ⟨rfl,finish,⟨rfl,rfl⟩,pr,Nat.zero_le _⟩

theorem Path.done (p : Path code m v input endState T T s) : s = endState :=
  Option.some.inj (p.current.symm.trans p.finalState)

theorem Path.forward (p : Path code m v input endState T h s) (lt : h < T) :
    ∃ t, ramStep code m s = some t ∧ Path code m v input endState T (h+1) t := by
  have suffix (j) (le : j ≤ T) : ∃ t, runSteps w code m (List.ofFn input) j = some t := by
    induction le using Nat.decreasingInduction with
    | self => exact ⟨_,p.finalState⟩
    | of_succ j _ ih =>
      obtain ⟨t,e⟩ := ih
      rw [runSteps] at e; exact (Option.bind_eq_some_iff.mp e).imp (fun _ h => h.1)
  obtain ⟨t,e⟩ := suffix (h+1) lt
  have act := e; rw [runSteps,p.current,Option.bind_some] at act
  refine ⟨_,act,e,p.finalState,?_,p.print,lt⟩
  by_cases on : s.ip < code.length
  · exact (p.valid.next on act).1
  rw [halted (not_lt.mp on)] at act; cases act; exact p.valid

theorem Path.bound (p : Path code m v input endState T h s) : s.nPrint ≤ v := by
  suffices ∀ j, h ≤ j → j ≤ T → ∀ y, runSteps w code m (List.ofFn input) j = some y →
      Valid input y ∧ s.nPrint ≤ y.nPrint from (this T p.time le_rfl _ p.finalState).2.trans p.print
  intro j lo; induction j,lo using Nat.le_induction with
  | base => intro _ y eq; rw [p.current] at eq; cases eq; exact ⟨p.valid,le_rfl⟩
  | succ j _ ih =>
    intro hi y step
    rw [runSteps] at step; obtain ⟨x,e,act⟩ := Option.bind_eq_some_iff.mp step
    obtain ⟨ok,le⟩ := ih (by omega) x e
    by_cases on : x.ip < code.length
    · have next := ok.next on act; exact ⟨next.1,le.trans next.2.2⟩
    rw [halted (not_lt.mp on)] at act; cases act; exact ⟨ok,le⟩

end PopRAM.Rom

set_option autoImplicit false
namespace PopRAM.Rom
open Slow Slow.CPU
variable {m u v w h T t : ℕ} {code : List Instr} {input : Fin u → ℕ} {endState s : MState w} {hw : 0 < w}

abbrev Pointer (code : List Instr) := Fin (code.length+1)

def issue (code : List Instr) (a : Pointer code) := code[a.val]?

theorem clamp (code : List Instr) (i : ℕ) : issue code (pc code.length i) = code[i]? := by
  by_cases lt : i < code.length
  · simp [issue,pc,min_eq_right lt.le]
  simp [issue,pc,min_eq_left (not_lt.mp lt),List.getElem?_eq_none (not_lt.mp lt)]

def following (code : List Instr) (a : Pointer code) (i : Instr) (j : Fin 4) : Pointer code :=
  pc code.length (target a.val i j)

inductive Band (code : List Instr) (m v : ℕ) (input : Fin u → ℕ) (hw : 0 < w) (endState : MState w)
    (T h t : ℕ) (a : Pointer code) (q : Chip m u v w) (xs : Multiset (Tile m u v w)) : Prop where
  | stopped (s : MState w) (atS : Path code m v input endState T h s) (halt : code.length ≤ s.ip)
      (ip : a = pc code.length s.ip) (rest : q = .fetch 0) (data : xs = cards m v input s)
  | live (s z : MState w) (i : Instr) (j : Fin 4) (atS : Path code m v input endState T h s)
      (after : Path code m v input endState T (h+1) z) (ip : a = pc code.length s.ip)
      (op : issue code a = some i) (dest : following code a i j = pc code.length z.ip)
      (frame : Frame hw i j (cards m v input z) t q xs)

theorem Path.begin (p : Path code m v input endState T h s) (hw : 0 < w) (time : h < T) :
    Band code m v input hw endState T h 0 (pc code.length s.ip) (.fetch 0) (cards m v input s) := by
  by_cases lt : s.ip < code.length
  · have op := List.getElem?_eq_getElem lt
    obtain ⟨z,act,after⟩ := p.forward time
    obtain ⟨j,jb,eq,win⟩ := beginAt hw p.valid op act after.bound
    refine .live s z _ j p after rfl ((clamp ..).trans op) ?_ ⟨jb,?_,win⟩
    · simp only [following,pc,min_eq_right lt.le,eq]
    exact .inl ⟨rfl,rfl⟩
  exact .stopped s p (not_lt.mp lt) rfl rfl rfl

variable {a : Pointer code} {q q' : Chip m u v w} {xs ys : Multiset (Tile m u v w)}

def Move (code : List Instr) (hw : 0 < w) (t : ℕ) (a : Pointer code)
    (q : Chip m u v w) (xs : Multiset (Tile m u v w)) (q' : Chip m u v w) (ys : Multiset (Tile m u v w)) :=
  match issue code a with
  | none => q' = q ∧ ys = xs
  | some i => Next hw i t q xs q' ys

theorem Band.step (p : Band code m v input hw endState T h t a q xs) (run : Move code hw t a q xs q' ys) :
    Band code m v input hw endState T h (t+1) a q' ys := by
  cases p with
  | stopped s atS halt ip rest data =>
    simp only [Move,ip,clamp,List.getElem?_eq_none halt] at run
    exact .stopped s atS halt ip (run.1.trans rest) (run.2.trans data)
  | live s z i j atS after ip op dest frame =>
    simp only [Move,op] at run
    exact .live s z i j atS after ip op dest (frame.step run)

def retire (code : List Instr) (a : Pointer code) (q : Chip m u v w) : Pointer code :=
  match issue code a,q with
  | some i,.fetch j => following code a i j
  | _,_ => a

theorem Band.endAt (p : Band code m v input hw endState T h (1+4*w) a q xs) (time : h < T) :
    ∃ s, Path code m v input endState T (h+1) s ∧ retire code a q = pc code.length s.ip ∧ xs = cards m v input s := by
  cases p with
  | stopped s atS halt ip rest data =>
    obtain ⟨z,e,after⟩ := atS.forward time
    rw [halted halt] at e; cases e
    exact ⟨s,after,by simp [retire,ip,clamp,List.getElem?_eq_none halt],data⟩
  | live s z i j atS after ip op dest frame =>
    obtain ⟨rfl,d⟩ := frame.done
    exact ⟨z,after,by simp [retire,op,dest],d⟩

end PopRAM.Rom

set_option autoImplicit false
namespace PopRAM.Rom
open Slow Slow.CPU Slow.Hand Slow.Layout
variable {m u v w : ℕ}

abbrev Key (m u v w : ℕ) := Keys (Address m u v) w
abbrev Slot (m u v w : ℕ) := Key m u v w ⊕ Bool

def slot : Tile m u v w → Option (Slot m u v w)
  | .reader _ => some (.inr false)
  | .printer _ => some (.inr true)
  | .cell d _ => some (.inl d)
  | _ => none

def Full (xs : Multiset (Tile m u v w)) := ∀ x ∈ xs, ∀ y ∈ xs, slot x = slot y → x = y

end PopRAM.Rom

set_option autoImplicit false
namespace PopRAM.Rom
open Slow Slow.CPU Slow.Hand Slow.Layout Slow.Column
variable {m u v w : ℕ} {hw : 0 < w} {i : Instr} {q : Chip m u v w}

/-- A local jump may use the permanent reader slot even after end of input. -/
def Port (g : Tile m u v w → Option (Chip m u v w × Tile m u v w)) (d : Slot m u v w) : Prop :=
  (∀ x q y, g x = some (q,y) → slot y = slot x) ∧
    ((∀ x, g x ≠ none → slot x = some d) ∨ ∀ x, g x ≠ none)

def driver (hw : 0 < w) (i : Instr) (q : Chip m u v w) : Slot m u v w :=
  match q with
  | .fetch _ => match i with
    | .print _ => .inr true
    | .jge x _ => match direct (m := m) (u := u) (v := v) x with
      | some d => .inl (word hw d (w-1))
      | none => .inr false
    | _ => .inr false
  | .indirect _ j _ => match direct (m := m) (u := u) (v := v) (pointer i) with
    | some d => .inl (word hw d j.val)
    | none => .inr false
  | .pass _ d j p => match job w i d with
    | some op => .inl (word hw (match p with | .first _ => op.x | .second .. => op.y | .last .. => op.dst) j.val)
    | none => .inr false

theorem Port.empty (d : Slot m u v w) : Port (fun _ => none) d := ⟨by simp,.inl (by simp)⟩

theorem Port.jump (a : Chip m u v w) (d : Slot m u v w) : Port (Slow.jump a) d :=
  ⟨fun x q y h => by cases h; rfl,.inr (by simp [Slow.jump])⟩

theorem Port.tap (k : Key m u v w) (f : Bool → Chip m u v w × Bool) : Port (Hand.tap k f) (.inl k) := by
  constructor
  · intro x q y h; cases x <;> simp [Hand.tap,key] at h
    obtain ⟨rfl,_,rfl⟩ := h; rfl
  left; intro x h; cases x <;> simp [Hand.tap,key] at h
  subst_vars; rfl

theorem Port.reader (f : Fin u → Chip m u v w) : Port (cursorRead f) (.inr false) := by
  constructor
  · intro x q y h; cases x <;> simp [cursorRead] at h
    rename_i o; cases o <;> cases h; rfl
  left; intro x h; cases x <;> simp [cursorRead] at h; rfl

theorem Port.printer (f : Fin v → Chip m u v w) : Port (cursorPrint f) (.inr true) := by
  constructor
  · intro x q y h; cases x <;> simp [cursorPrint] at h
    rename_i o; cases o <;> cases h; rfl
  left; intro x h; cases x <;> simp [cursorPrint] at h; rfl

theorem port (hw : 0 < w) {t : ℕ} (ok : Fits i t q) (live : ¬Wait i t q) : Port (go hw i q) (driver hw i q) := by
  cases q with
  | fetch a =>
    rcases ok with ⟨eq,_⟩|ret
    · have e : a = 0 := Fin.ext eq; subst a
      change Port (ask hw (rom m i) id 0 (relocate i)) _
      cases i with
      | jge r z =>
        cases d : direct (m := m) (u := u) (v := v) r <;> simp only [driver,ask,relocate,d]
        · exact Port.empty _
        exact Port.tap ..
      | read => exact Port.reader _
      | print => exact Port.printer _
      | _ => exact Port.jump ..
    exact (live (.inl ret)).elim
  | indirect a j val =>
    have eq : a = 0 := Fin.ext ok.1; subst a
    have ptr : pointer (relocate i) = pointer i := by cases i <;> rfl
    cases d : direct (m := m) (u := u) (v := v) (pointer i) <;>
      simp only [go,cpu,driver,rom,Fin.val_zero,List.getElem?_cons_zero,Option.bind_some,ptr,d]
    · exact Port.empty _
    exact Port.tap ..
  | pass a d j p =>
    have eq : a = 0 := Fin.ext ok.1; subst a
    have jobEq : job w (relocate i) d = job w i d := by cases i <;> rfl
    cases g : job w i d <;> simp only [go,cpu,driver,rom,Fin.val_zero,List.getElem?_cons_zero,Option.bind_some,jobEq,g]
    · exact Port.empty _
    cases p <;> simp only [reply] <;> apply Port.tap

end PopRAM.Rom

set_option autoImplicit false
namespace PopRAM.Rom
open Slow Slow.CPU Slow.Layout
variable {m u v w t : ℕ} {i : Instr} {q : Chip m u v w}

/-- The calendar depends only on the bit number, never on dynamic addressing. -/
def Bell (t : ℕ) : Slot m u v w → Prop
  | .inr _ => t = 0
  | .inl (.inr _) => False
  | .inl (.inl (_,j)) => (t = 0 ∧ j.val = w-1) ∨ t = 1+j.val ∨
      ∃ z : Fin 3, t = 1+w+3*j.val+z.val

theorem driverBell (hw : 0 < w) (ok : Fits i t q) (live : ¬Wait i t q) : Bell t (driver hw i q) ∨
    ∀ x, go hw i q x = none := by
  have pos : tick w i (t+1) ≠ tick w i t := fun e => live (.inr e)
  cases q with
  | fetch a =>
    rcases ok with ⟨_,eq⟩|done
    · have zero : t = 0 := by unfold tick at eq; omega
      left; cases i with
      | jge x z =>
        cases d : direct (m := m) (u := u) (v := v) x <;> simp only [driver,d]
        · exact zero
        exact Or.inl ⟨zero,by simp [word,pack,show w-1 < w by omega]⟩
      | _ => exact zero
    exact (live (.inl done)).elim
  | indirect a j value =>
    have eq : a = 0 := Fin.ext ok.1; subst a
    have clock : t = 1+j.val := by simp only [Fits,Aligned,tick] at ok; omega
    cases d : direct (m := m) (u := u) (v := v) (pointer i) with
    | none =>
      have ptr : pointer (relocate i) = pointer i := by cases i <;> rfl
      right; intro x; simp [go,cpu,rom,ptr,d]
    | some addr =>
      left; simp only [driver,d]; exact Or.inr (.inl (by simpa [word,pack,j.isLt] using clock))
  | pass a addr j p =>
    have clock := ok.column pos
    have eq : a = 0 := Fin.ext ok.1; subst a
    cases d : job w i addr with
    | none =>
      have task : job w (relocate i) addr = job w i addr := by cases i <;> rfl
      right; intro x; simp [go,cpu,rom,task,d]
    | some op =>
      left; simp only [driver,d]
      have range : offset p < 3 := by cases p <;> simp [offset]
      exact Or.inr (.inr ⟨⟨offset p,range⟩,by simpa [word,pack,j.isLt] using clock⟩)

end PopRAM.Rom

set_option autoImplicit false
namespace PopRAM.Rom
open Slow Slow.CPU
variable {m u v w h T t : ℕ} {code : List Instr} {input : Fin u → ℕ} {endState : MState w} {hw : 0 < w}
    {a : Pointer code} {q : Chip m u v w} {xs : Multiset (Tile m u v w)}

noncomputable section
open Classical

def select (code : List Instr) (hw : 0 < w) (t : ℕ) (a : Pointer code) (q : Chip m u v w) : Option (Slot m u v w) := do
  let i ← issue code a
  if Wait i t q then none else some (driver hw i q)

def applyAt (code : List Instr) (hw : 0 < w) (t : ℕ) (a : Pointer code) (q : Chip m u v w)
    (x : Option (Tile m u v w)) : Option (Chip m u v w × Option (Tile m u v w)) := do
  match select code hw t a q with
  | none => return (q,none)
  | some _ =>
    let i ← issue code a
    let r ← x
    let (q',y) ← go hw i q r
    return (q',some y)

variable (p : Band code m v input hw endState T h t a q xs)
include p

theorem Band.selection (full : Full xs) {d} (hit : select code hw t a q = some d) : Bell t d ∧
    ∃ i, issue code a = some i ∧ ¬Wait i t q ∧ ∀ x ∈ xs, slot x = some d →
      ∃ b y, go hw i q x = some (b,y) ∧ slot y = some d := by
  cases p with
  | stopped s path halt ip => simp [select,ip,clamp,List.getElem?_eq_none halt] at hit
  | live s z i j entry result ip op ret frame =>
    by_cases stop : Wait i t q
    · simp [select,op,stop] at hit
    simp [select,op,stop] at hit; subst d
    obtain ⟨r,mem,ok⟩ := frame.enable stop
    refine ⟨(driverBell hw frame.fit stop).resolve_right (fun no => ok (no r)),i,op,stop,?_⟩
    intro x xm d
    have ported := port hw frame.fit stop
    have good : go hw i q x ≠ none := by
      rcases ported.2 with only|all
      · have eq := only r ok
        rwa [full x xm r mem (d.trans eq.symm)]
      exact all _
    cases e : go hw i q x with
    | none => contradiction
    | some r => obtain ⟨b,y⟩ := r; exact ⟨b,y,rfl,(ported.1 _ _ _ e).trans d⟩

end
end PopRAM.Rom

set_option autoImplicit false
namespace PopRAM.Rom
open Slow Slow.CPU Finset
variable {m u v w h T t : ℕ} {code : List Instr} {input : Fin u → ℕ} {endState : MState w} {hw : 0 < w}
    {a : Pointer code} {q : Chip m u v w}

abbrev Rack (m u v w : ℕ) := Slot m u v w → Tile m u v w

def deck (f : Rack m u v w) := univ.val.map f

def Seated (f : Rack m u v w) := ∀ d, slot (f d) = some d

variable {f : Rack m u v w}

theorem Seated.full (s : Seated f) : Full (deck f) := by
  intro x hx y hy same
  obtain ⟨a,_,rfl⟩ := Multiset.mem_map.mp hx
  obtain ⟨b,_,rfl⟩ := Multiset.mem_map.mp hy
  rw [s,s] at same; exact congrArg f (Option.some.inj same)

theorem in_deck (f : Rack m u v w) (d) : f d ∈ deck f := Multiset.mem_map.mpr ⟨d,by simp,rfl⟩

theorem swap (f : Rack m u v w) (d) (y : Tile m u v w) :
    ∃ zs, deck f = f d ::ₘ zs ∧ deck (Function.update f d y) = y ::ₘ zs := by
  classical
  let U := (univ : Finset (Slot m u v w)).erase d
  have eq : univ.val = d ::ₘ U.val := by
    rw [←Finset.insert_val_of_notMem (show d ∉ U by simp [U]),Finset.insert_erase (mem_univ _)]
  refine ⟨U.val.map f,by rw [deck,eq,Multiset.map_cons],?_⟩
  rw [deck,eq,Multiset.map_cons,Function.update_self]; congr 1
  apply Multiset.map_congr rfl; intro i hi
  exact Function.update_of_ne (mem_erase.mp (Finset.mem_val.mp hi)).1 _ _

noncomputable section
open Classical

def pickup (code : List Instr) (hw : 0 < w) (t : ℕ) (a : Pointer code) (q : Chip m u v w) (f : Rack m u v w) :=
  (select code hw t a q).map f

def storeBack (f : Rack m u v w) (d : Option (Slot m u v w)) (y : Option (Tile m u v w)) :=
  match d,y with
  | some k,some z => Function.update f k z
  | _,_ => f

theorem Band.access (run : Band code m v input hw endState T h t a q (deck f)) (seat : Seated f) :
    ∃ q' y, applyAt code hw t a q (pickup code hw t a q f) = some (q',y) ∧
      let g := storeBack f (select code hw t a q) y
      Seated g ∧ Band code m v input hw endState T h (t+1) a q' (deck g) := by
  cases e : select code hw t a q with
  | none =>
    refine ⟨q,none,by simp [applyAt,e],seat,run.step ?_⟩
    change Move code hw t a q (deck f) q (deck f)
    cases op : issue code a with
    | none => simp [Move,op]
    | some i =>
      have wait : Wait i t q := by by_contra bad; simp [select,op,bad] at e
      rw [Move,op]; exact .inl ⟨wait,rfl,rfl⟩
  | some d =>
    obtain ⟨_,i,op,live,access⟩ := run.selection seat.full e
    obtain ⟨b,y,act,key⟩ := access _ (in_deck f d) (seat d)
    refine ⟨b,some y,by simp [applyAt,e,pickup,op,act],?_,run.step ?_⟩
    · intro k; by_cases same : k = d
      · subst k; simp [storeBack,key]
      simp [storeBack,Function.update_of_ne same,seat k]
    obtain ⟨zs,xs,ys⟩ := swap f d y
    rw [Move,op]; exact .inr ⟨live,_,_,zs,xs,ys,act⟩

end
end PopRAM.Rom

set_option autoImplicit false
namespace PopRAM.Rom
open Slow Slow.CPU
variable {m u v w h T t : ℕ} {code : List Instr} {input : Fin u → ℕ} {endState : MState w} {hw : 0 < w}
    {a : Pointer code} {q : Chip m u v w} {f : Rack m u v w}

structure Header (code : List Instr) (m u v w : ℕ) where
  ip : Pointer code
  chip : Chip m u v w
  deriving DecidableEq

structure Message (code : List Instr) (m u v w : ℕ) where
  ctrl : Header code m u v w
  echo : Option (Tile m u v w)

noncomputable section
open Classical
namespace Message
variable (msg : Message code m u v w) (hw : 0 < w) (t : ℕ)

def address := select code hw t msg.ctrl.ip msg.ctrl.chip

def effect := applyAt code hw t msg.ctrl.ip msg.ctrl.chip msg.echo

def patch (k : Slot m u v w) (x : Tile m u v w) : Option (Tile m u v w) :=
  if Bell t k ∧ msg.address hw t = some k then
    if msg.echo = some x then (msg.effect hw t).bind Prod.snd else none
  else some x

def head (old : Header code m u v w) : Option (Header code m u v w) :=
  if msg.ctrl = old then (msg.effect hw t).map (fun p => ⟨old.ip,p.1⟩) else none

def write (old : Header code m u v w) (f : Rack m u v w) (next : Header code m u v w) (g : Rack m u v w) :=
  msg.head hw t old = some next ∧ ∀ k, msg.patch hw t k (f k) = some (g k)

theorem deterministic {old f next g next' g'} (l : msg.write hw t old f next g)
    (r : msg.write hw t old f next' g') : next = next' ∧ g = g' := by
  exact ⟨Option.some.inj (l.1.symm.trans r.1),funext fun k => Option.some.inj ((l.2 k).symm.trans (r.2 k))⟩

end Message

def packet (code : List Instr) (hw : 0 < w) (t : ℕ) (a : Pointer code) (q : Chip m u v w) (f : Rack m u v w) :
    Message code m u v w := ⟨⟨a,q⟩,pickup code hw t a q f⟩

variable (run : Band code m v input hw endState T h t a q (deck f)) (seat : Seated f)
include run seat

theorem Band.packet : ∃ q' g, (Rom.packet code hw t a q f).write hw t ⟨a,q⟩ f ⟨a,q'⟩ g ∧
    Seated g ∧ Band code m v input hw endState T h (t+1) a q' (deck g) := by
  obtain ⟨b,y,eq,s,ok⟩ := run.access seat
  refine ⟨b,_,⟨?_,?_⟩,s,ok⟩
  · simp [Message.head,Message.effect,Rom.packet,eq]
  intro k
  cases d : select code hw t a q with
  | none => simp [Message.patch,Message.address,Rom.packet,d,storeBack]
  | some j =>
    by_cases hit : j = k
    · subst j
      have bell := (run.selection seat.full d).1
      have someY : y ≠ none := by
        obtain ⟨_,i,op,live,reach⟩ := run.selection seat.full d
        obtain ⟨b',z,e,_⟩ := reach _ (in_deck f k) (seat k)
        simp [applyAt,d,pickup,op,e] at eq; rw [←eq.2]; simp
      cases y with
      | none => contradiction
      | some z =>
        have effect : (Rom.packet code hw t a q f).effect hw t = some (b,some z) := eq
        rw [Message.patch,if_pos ⟨bell,d⟩,if_pos (by simp [Rom.packet,pickup,d]),effect]
        simp [storeBack,d]
    cases y <;> simp [Message.patch,Message.address,Rom.packet,d,hit,storeBack,Function.update_of_ne (Ne.symm hit)]

theorem Band.authentic {msg : Message code m u v w} {next g}
    (ok : msg.write hw t ⟨a,q⟩ f next g) : next.ip = a ∧ Seated g ∧
      Band code m v input hw endState T h (t+1) a next.chip (deck g) := by
  obtain ⟨b,u,wrote,s,updated⟩ := run.packet seat
  have head := ok.1
  unfold Message.head at head; split at head
  case isFalse => contradiction
  rename_i ctrl
  have same : msg.effect hw t = (Rom.packet code hw t a q f).effect hw t := by
    change applyAt code hw t msg.ctrl.ip msg.ctrl.chip msg.echo = applyAt code hw t a q (pickup code hw t a q f)
    rw [ctrl]; dsimp only
    cases d : select code hw t a q with
    | none => simp [applyAt,d]
    | some k =>
      have bell := (run.selection seat.full d).1
      have patch := ok.2 k
      have add : msg.address hw t = some k := by rw [Message.address,ctrl]; exact d
      rw [Message.patch,if_pos ⟨bell,add⟩] at patch
      split at patch
      · rename_i witness; simp [witness,pickup,d]
      contradiction
  have eq : (Rom.packet code hw t a q f).write hw t ⟨a,q⟩ f next g := by
    constructor
    · simpa [Message.head,Rom.packet] using (show ((Rom.packet code hw t a q f).effect hw t).map (fun p => Header.mk a p.1) = some next by rwa [←same])
    intro k; have patch := ok.2 k
    have addr : msg.address hw t = (Rom.packet code hw t a q f).address hw t := by rw [Message.address,ctrl]; rfl
    rw [Message.patch,addr,same] at patch
    rw [Message.patch]; split
    · rename_i hit
      rw [if_pos hit] at patch; split at patch
      · have e : select code hw t a q = some k := hit.2
        simpa [Rom.packet,pickup,e] using patch
      contradiction
    rename_i miss; rwa [if_neg miss] at patch
  obtain ⟨rfl,rfl⟩ := Message.deterministic _ _ _ eq wrote
  exact ⟨rfl,s,updated⟩

end
end PopRAM.Rom

set_option autoImplicit false
namespace PopRAM.Rom
open Slow Slow.CPU Slow.Layout
variable {m u v w t : ℕ} {i : Instr} {q : Chip m u v w}

/-- No independent bit number: the frame tick fixes the active column. -/
abbrev Shape (m u v : ℕ) := Fin 4 ⊕ Fin (m+1) ⊕ (Option (Address m u v) × Part)

def rebuild (hw : 0 < w) (t : ℕ) : Shape m u v → Chip m u v w
  | .inl a => .fetch a
  | .inr (.inl z) => .indirect 0 (pack hw (t-1)) z
  | .inr (.inr (d,p)) => .pass 0 d (pack hw ((t-(1+w))/3)) p

def shape : Chip m u v w → Shape m u v
  | .fetch a => .inl a
  | .indirect _ _ z => .inr (.inl z)
  | .pass _ d _ p => .inr (.inr (d,p))

theorem recover (hw : 0 < w) (ok : Fits i t q) : rebuild hw t (shape q) = q := by
  cases q with
  | fetch => rfl
  | indirect a d z =>
    have ip : a = 0 := Fin.ext ok.1
    have num : t-1 = d.val := by simp only [Fits,tick,Aligned] at ok; omega
    simp [shape,rebuild,pack,ip,num,d.isLt]
  | pass a ad d p =>
    have ip : a = 0 := Fin.ext ok.1
    have bound : offset p < 3 := by cases p <;> simp [offset]
    have skipLe : skip w i ≤ w := by cases i <;> simp [skip]
    have num : (t-(1+w))/3 = d.val := by simp only [Fits,tick,Aligned] at ok; omega
    simp [shape,rebuild,pack,num,ip,d.isLt]

variable {code : List Instr} {a : Pointer code} {input : Fin u → ℕ} {hw : 0 < w} {endState : MState w}
    {h T : ℕ} {f : Rack m u v w}

theorem Band.rebuild (p : Band code m v input hw endState T h t a q (deck f)) : Rom.rebuild hw t (shape q) = q := by
  cases p with
  | stopped _ _ _ _ rest _ => rw [rest]; rfl
  | live _ _ _ _ _ _ _ _ _ frame => exact recover hw frame.fit

theorem Band.cursor (p : Band code m v input hw endState T h t a q (deck f)) {b}
    (seat : Seated f) (hit : select code hw t a q = some (.inr b)) : q = .fetch 0 := by
  have zero : t = 0 := (p.selection seat.full hit).1
  subst t
  cases p with
  | stopped _ _ _ _ rest _ => exact rest
  | live s z i j entry after ip op dest frame =>
    have fit := frame.fit
    by_cases wait : Wait i 0 q
    · simp [select,op,wait] at hit
    cases q with
    | fetch a =>
      rcases fit with ⟨eq,_⟩|done
      · rw [show a = 0 from Fin.ext eq]
      exact (wait (.inl done)).elim
    | _ => simp [Fits,tick,Aligned] at fit <;> omega

end PopRAM.Rom

set_option autoImplicit false
namespace PopRAM.Rom
open Slow Slow.CPU Slow.Hand
variable {m u v w t : ℕ} {code : List Instr} {a : Pointer code} {q : Chip m u v w} {input : Fin u → ℕ}
    {hw : 0 < w} {endState : MState w} {h T : ℕ} {f : Rack m u v w}

abbrev Payload (m u v : ℕ) := (Shape m u v × Option Bool) ⊕ (Option (Fin u) ⊕ Option (Fin v))
abbrev Label (code : List Instr) (m u v : ℕ) := Pointer code × Payload m u v

noncomputable def unpack (code : List Instr) (hw : 0 < w) (t : ℕ) : Label code m u v → Message code m u v w
  | (ip,.inl (shape,b)) =>
    let head := rebuild hw t shape
    let echo := do
      let k ← select code hw t ip head
      match k with
      | .inl d => b.map (Hand.cell d)
      | .inr _ => none
    ⟨⟨ip,head⟩,echo⟩
  | (ip,.inr (.inl j)) => ⟨⟨ip,.fetch 0⟩,some (.reader j)⟩
  | (ip,.inr (.inr j)) => ⟨⟨ip,.fetch 0⟩,some (.printer j)⟩

theorem Band.packed (p : Band code m v input hw endState T h t a q (deck f)) (seat : Seated f) :
    ∃ d, unpack code hw t d = Rom.packet code hw t a q f := by
  cases e : select code hw t a q with
  | none => exact ⟨(a,.inl (shape q,none)),by simp [unpack,Rom.packet,pickup,p.rebuild,e]⟩
  | some k =>
    have key := seat k
    cases k with
    | inl i =>
      have cell : ∃ b, f (.inl i) = .cell i b := by
        cases eq : f (.inl i) <;> rw [eq] at key <;> simp [slot] at key
        subst_vars; exact ⟨_,rfl⟩
      obtain ⟨b,eq⟩ := cell
      exact ⟨(a,.inl (shape q,some b)),by simp [unpack,Rom.packet,pickup,p.rebuild,e,eq]⟩
    | inr b =>
      have head := p.cursor seat e; subst q
      cases eq : f (.inr b) <;> rw [eq] at key <;> simp [slot] at key
      · rename_i j; exact ⟨(a,.inr (.inl j)),by simp [unpack,Rom.packet,pickup,e,eq]⟩
      rename_i j; exact ⟨(a,.inr (.inr j)),by simp [unpack,Rom.packet,pickup,e,eq]⟩

theorem labelCount (code : List Instr) (m u v : ℕ) :
    Fintype.card (Label code m u v) = (code.length+1)*
      ((4+(m+1+(m+u+v+1)*Fintype.card Part))*3+(u+1+(v+1))) := by
  simp only [Label,Pointer,Payload,Shape,Address,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,
    Fintype.card_option,Fintype.card_bool]; ring

end PopRAM.Rom

set_option autoImplicit false
namespace PopRAM.Rom
open Slow Slow.CPU Slow.Hand Slow.Layout Finset
variable {m u v w : ℕ} {f g : Rack m u v w}

def image (m v : ℕ) (input : Fin u → ℕ) (s : MState w) : Rack m u v w
  | .inl k => cell k (memory (mirror m v input s) (-1) k)
  | .inr false => reader (index u s.nRead)
  | .inr true => printer (index v s.nPrint)

theorem seats (m v : ℕ) (input : Fin u → ℕ) (s : MState w) : Seated (image m v input s) := by
  rintro (k|b)
  · rfl
  cases b <;> rfl

theorem imageDeck (m v : ℕ) (input : Fin u → ℕ) (s : MState w) : deck (image m v input s) = cards m v input s := by
  have slots : (univ : Finset (Slot m u v w)).val =
      (univ : Finset (Key m u v w)).val.map Sum.inl + ((true ::ₘ false ::ₘ 0 : Multiset Bool).map Sum.inr) := rfl
  rw [deck,slots]
  simp only [Multiset.map_add,Multiset.map_cons,Multiset.map_zero,Multiset.map_map]
  rw [Multiset.cons_swap]
  simp only [cards,store,pile,Multiset.map_zero,Multiset.replicate_zero,zero_add]; rfl

theorem Seated.ext (left : Seated f) (right : Seated g) (eq : deck f = deck g) : f = g := by
  funext k; have mem := in_deck f k; rw [eq] at mem
  obtain ⟨j,_,h⟩ := Multiset.mem_map.mp mem
  have e : j = k := Option.some.inj ((right j).symm.trans ((congrArg slot h).trans (left k)))
  subst j; exact h.symm

theorem Seated.data (ok : Seated f) {input : Fin u → ℕ} {s : MState w} (eq : deck f = cards m v input s) :
    f = image m v input s := ok.ext (seats _ _ _ _) (eq.trans (imageDeck ..).symm)

theorem outputBit {P : PProgram} {input : Fin (P.TR w) → ℕ} {s : MState w} (done : Complete P w input s)
    (valid : Valid input s) (j : Fin (P.TP w)) (r : Fin w) :
    let k : Key (P.rho w) (P.TR w) (P.TP w) w := .inl (.inr (.inr j),r)
    image (P.rho w) (P.TP w) input s (.inl k) = .cell k ((P.out w input j).testBit r.val) := by
  have lt : j.val < s.output.length := by rw [valid.output,done.prints]; exact j.isLt
  have nonneg := (done.range (s.output.getD j.val 0) (by simp [List.getD,lt])).1
  have eq : BitVec.ofInt w (s.output.getD j.val 0) = BitVec.ofNat w (P.out w input j) := by
    rw [done.out j,←BitVec.ofInt_natCast,Int.toNat_of_nonneg nonneg]
  simp only [image,memory,mirror,eq,BitVec.getLsbD_ofNat]
  simp [r.isLt]

end PopRAM.Rom

set_option autoImplicit false
namespace PopRAM.Rom
open Slow Slow.CPU
variable {m u v w h t T : ℕ} {code : List Instr} {input : Fin u → ℕ} {endState : MState w} {hw : 0 < w}
    {a : Header code m u v w} {f : Rack m u v w}

/-- Each instruction has one dispatch, w address ticks, 3w column ticks,
and a local retirement. Halted processors still process the same timetable. -/
def width (w : ℕ) := 1+4*w

structure Running (code : List Instr) (m v : ℕ) (input : Fin u → ℕ) (hw : 0 < w) (endState : MState w)
    (T h t : ℕ) (a : Header code m u v w) (f : Rack m u v w) : Prop where
  time : h < T
  seated : Seated f
  band : Band code m v input hw endState T h t a.ip a.chip (deck f)

def boot (code : List Instr) (m u v w : ℕ) : Header code m u v w := ⟨pc code.length 0,.fetch 0⟩

def forward (a : Header code m u v w) : Header code m u v w := ⟨retire code a.ip a.chip,.fetch 0⟩

theorem Running.init (hw : 0 < w) (positive : 0 < T) (endRun : runSteps w code m (List.ofFn input) T = some endState)
    (prints : endState.nPrint ≤ v) : Running code m v input hw endState T 0 0 (boot code m u v w)
      (image m v input (MState.init (List.ofFn input))) := by
  refine ⟨positive,seats _ _ _ _,?_⟩
  rw [imageDeck]; exact (Path.init endRun prints).begin hw positive

variable (run : Running code m v input hw endState T h t a f)
include run

theorem Running.possible : ∃ b g, (packet code hw t a.ip a.chip f).write hw t a f b g ∧
    Running code m v input hw endState T h (t+1) b g := by
  obtain ⟨b,g,e,s,hb⟩ := run.band.packet run.seated
  exact ⟨⟨a.ip,b⟩,g,e,run.time,s,hb⟩

theorem Running.checked {msg : Message code m u v w} {b g} (ok : msg.write hw t a f b g) :
    Running code m v input hw endState T h (t+1) b g := by
  obtain ⟨e,s,p⟩ := run.band.authentic run.seated ok
  exact ⟨run.time,s,by rw [e]; exact p⟩

omit run in
theorem Running.cycle (atEnd : Running code m v input hw endState T h (width w) a f) (more : h+1 < T) :
    Running code m v input hw endState T (h+1) 0 (forward a) f := by
  obtain ⟨s,path,ip,data⟩ := atEnd.band.endAt atEnd.time
  refine ⟨more,atEnd.seated,?_⟩
  simp only [forward,ip,data]; exact path.begin hw more

omit run in
theorem Running.endAt (atEnd : Running code m v input hw endState T h (width w) a f) (last : h+1 = T) :
    f = image m v input endState ∧ Valid input endState := by
  obtain ⟨s,path,ip,data⟩ := atEnd.band.endAt atEnd.time
  rw [last] at path; have e := path.done; subst s; exact ⟨atEnd.seated.data data,path.valid⟩

end PopRAM.Rom

set_option autoImplicit false
namespace PopRAM.Boot
open Finset
variable {P : PProgram} {w c b : ℕ} {k : Fin (P.TR w) → ℕ}
    {lab : Fin (P.nPop c w) → Option (Fin (P.TR w))} {a : Fin (P.nPop c w)}
    {p : Fin (P.nPop c w) → Option ℕ}

/-- The input weights are recycled before output. Even their *sum* with
the maximum output would leave the slack required by the hiring estimate. -/
theorem warehouse (hw : 0 < w) (hc : 2 ≤ c) (cap : b+1 ≤ P.rho' w*w) (ok : k ∈ P.adm w)
    (count : HasCounts lab k) (cells : Assign lab a b p) :
    P.nPop c w + 4*((P.TP w+1)*2^(w-1)) ≤ 4*(available lab a p).card := by
  have small := Slow.sumBound k (P.adm_lt w k ok)
  have all := population count
  have free := vacancy cells.blank
  have slots := cells.left
  have price : 2 * ((P.TR w + P.TP w + 1)*2^w + P.rho' w*w) ≤ P.nPop c w := Nat.mul_le_mul_right _ hc
  have exp : (P.TR w + P.TP w + 1)*2^w = 2*(P.TR w*2^(w-1)+(P.TP w+1)*2^(w-1)) := by
    conv_lhs => rhs; rw [show w = (w-1)+1 by omega,pow_succ]
    ring
  omega

end PopRAM.Boot

set_option autoImplicit false
namespace PopRAM.Harvest
variable {n w j : ℕ}

def high (n j : ℕ) := (n / 2^j) * 2^j

theorem twice (n j : ℕ) : n / 2^j = 2*(n / 2^(j+1)) + (n.testBit j).toNat := by
  rw [Nat.toNat_testBit,pow_succ,←Nat.div_div_eq_div_mul]
  have eq := Nat.mod_add_div (n / 2^j) 2; omega

theorem split (n j : ℕ) : high n j = high n (j+1) + (n.testBit j).toNat * 2^j := by
  unfold high; rw [twice n j,pow_succ]; ring

theorem decideBit (n j : ℕ) : n.testBit j = true ↔ high n (j+1) + 2^j ≤ n := by
  have low : high n j ≤ n := Nat.div_mul_le_self ..
  have top : n < high n j + 2^j := by
    have e := Nat.mod_add_div n (2^j)
    have lt := Nat.mod_lt n (by positivity : 0 < 2^j)
    rw [Nat.mul_comm] at e; unfold high; omega
  rw [split n j] at low top
  cases e : n.testBit j <;> simp [e] at low top ⊢ <;> omega

theorem top (small : n < 2^w) : high n w = 0 := by simp [high,Nat.div_eq_of_lt small]

theorem countStart (small : n < 2^w) : n / 2^w = 0 := Nat.div_eq_of_lt small

theorem countFinish (n : ℕ) : n / 2^0 = n := by simp

end PopRAM.Harvest

set_option autoImplicit false
namespace PopRAM.Harvest
open Leveling Finset
variable {n w j : ℕ} {c : Fin n → Load} {d : ℤ}

/-- A committed result is retained in a separate finite field, and the
leveling machine is reset to zero during its remaining padding rounds. -/
structure Weigh (d : ℤ) (j : ℕ) (c : Fin n → Load) (status : Option Bool) : Prop where
  fit : Fit c
  active : status = none → total c = 2^j*d
  signed : ∀ s, status = some s → if s then 0 < d else d < 0

variable {status : Option Bool}

theorem Weigh.step (ok : Weigh d j c status) (p : Pair n) : Weigh d j (step mix c p) status := by
  obtain ⟨sum,num⟩ := mass c p
  refine ⟨⟨by rw [num]; exact ok.fit.dense,?_⟩,fun h => sum.trans (ok.active h),ok.signed⟩
  intro i; have both := interval _ _ (ok.fit.small p.1.1) (ok.fit.small p.1.2)
  unfold PopRAM.step; split
  · exact both.1
  split
  · exact both.2
  exact ok.fit.small i

def double (x : Load) := x.map (fun y => 2*y)
def erase (x : Load) := x.map (fun _ => (0:ℤ))

theorem Weigh.doubleUp (ok : Weigh d j c none) (cap : ∀ i x, c i = some x → -32 ≤ 2*x ∧ 2*x ≤ 32) :
    Weigh d (j+1) (double ∘ c) none := by
  have num : size (double ∘ c) = size c := by
    apply sum_congr rfl; intro i _; cases e : c i <;> simp [site,double,e]
  refine ⟨⟨by rw [num]; exact ok.fit.dense,?_⟩,?_,by simp⟩
  · intro i; cases e : c i with
    | none => simp [double,e,value]
    | some x => simpa [value,double,e] using cap i x e
  intro _
  calc
    total (double ∘ c) = 2*total c := by
      rw [total,total,mul_sum]; apply sum_congr rfl; intro i _; cases e : c i <;> simp [e,double,value]
    _ = _ := by rw [ok.active rfl,pow_succ]; ring

theorem Weigh.decide (ok : Weigh d j c status) (hn : 2 ≤ n) (s : Bool)
    (pre : status = some s ∨ (status = none ∧ ∀ i x, c i = some x → accepts s x)) :
    Weigh d (j+1) (erase ∘ c) (some s) := by
  have num : size (erase ∘ c) = size c := by
    apply sum_congr rfl; intro i _; cases e : c i <;> simp [site,erase,e]
  refine ⟨⟨by rw [num]; exact ok.fit.dense,?_⟩,by simp,?_⟩
  · intro i; cases e : c i <;> simp [e,erase,value]
  intro b e; cases e
  rcases pre with prev|⟨active,seen⟩
  · exact ok.signed _ prev
  have result := sign hn ok.fit.dense s seen
  rw [ok.active active] at result
  have pos : 0 < (2:ℤ)^j := by positivity
  cases s <;> simp at result ⊢ <;> nlinarith

theorem Weigh.finish (ok : Weigh d (3*w+6) c status) (nz : d ≠ 0) (size : n < 2^(3*w)) :
    ∃ s, status = some s ∧ if s then 0 < d else d < 0 := by
  cases status with
  | some s => exact ⟨s,rfl,ok.signed _ rfl⟩
  | none =>
    have bound : (n : ℤ) < 2^(3*w) := by exact_mod_cast size
    apply (force ok.fit d nz _ (ok.active rfl) _).elim
    rw [pow_add]; linarith

end PopRAM.Harvest

set_option autoImplicit false
namespace PopRAM.Harvest
open Leveling Finset
variable {n j : ℕ} {c : Fin n → Load} {d : ℤ} {status : Option Bool}

def propose (prev : Option Bool) (x : Load) := prev <|> x.bind choice

def next (vote : Option Bool) (x : Load) := if vote.isSome then erase x else double x

def Permit (prev vote : Option Bool) (x : Load) : Prop :=
  match prev,vote,x with
  | some b,_,_ => vote = some b
  | none,_,none => True
  | none,some s,some y => accepts s y
  | none,none,some y => -32 ≤ 2*y ∧ 2*y ≤ 32

theorem tally (ok : Weigh d j c status) (hn : 2 ≤ n) (vote : Option Bool)
    (pass : ∀ i, Permit status vote (c i)) : Weigh d (j+1) (next vote ∘ c) vote := by
  cases status with
  | some b =>
    have eq : vote = some b := pass ⟨0,by omega⟩
    subst vote; exact ok.decide hn b (.inl rfl)
  | none =>
    cases vote with
    | none =>
      apply ok.doubleUp
      intro i x h; have check := pass i; rw [h] at check; exact check
    | some s =>
      apply ok.decide hn s; right; refine ⟨rfl,?_⟩
      intro i x h; have check := pass i; rw [h] at check; exact check

theorem consent (good : Close c) {a : Fin n} {x : ℤ} (lead : c a = some x) (prev : Option Bool) :
    ∀ i, Permit prev (propose prev (c a)) (c i) := by
  rw [lead]; intro i; cases prev with
  | some => rfl
  | none =>
    cases h : c i with
    | none => trivial
    | some y =>
      have test := certify good lead i h
      change Permit none (choice x) (some y)
      cases e : choice x <;> rw [e] at test
      · change -32 ≤ 2*y ∧ 2*y ≤ 32; omega
      exact test

def score (x y : ℕ) : ℤ := 2*x - 2*(y:ℤ) + 1

theorem different (x y) : score x y ≠ 0 := by unfold score; omega

theorem result {x y : ℕ} {s : Bool} (ok : Weigh (score x y) j c (some s)) :
    s = true ↔ y ≤ x := by
  have test := ok.signed s rfl; unfold score at test; cases s <;> simp at test ⊢ <;> omega

end PopRAM.Harvest

set_option autoImplicit false
namespace PopRAM.Harvest
open Leveling Finset
variable {n : ℕ}

def startLoad (a : Fin n) (U X Y : Finset (Fin n)) (i : Fin n) : Load :=
  if i ∈ U then some (((if i ∈ X then 2 else 0) - (if i ∈ Y then 2 else 0) : ℤ) + if i = a then 1 else 0)
  else none

theorem initial (a : Fin n) (U X Y : Finset (Fin n)) (head : a ∈ U) (l : X ⊆ U) (r : Y ⊆ U)
    (large : n ≤ 2*U.card) : Weigh (score X.card Y.card) 0 (startLoad a U X Y) none := by
  have num : size (startLoad a U X Y) = U.card := by
    calc
      _ = ∑ i : Fin n, if i ∈ U then (1:ℤ) else 0 := by
        apply sum_congr rfl; intro i _; by_cases m : i ∈ U <;> simp [startLoad,site,m]
      _ = _ := by rw [←sum_filter]; simp
  refine ⟨⟨by rw [num]; exact_mod_cast large,?_⟩,?_,by simp⟩
  · intro i; simp only [startLoad]; split_ifs <;> norm_num [value]
  intro _
  have weight (i) : value (startLoad a U X Y i) =
      ((if i ∈ X then 2 else 0) - (if i ∈ Y then 2 else 0) : ℤ) + if i = a then 1 else 0 := by
    by_cases mem : i ∈ U
    · simp [value,startLoad,mem]
    have ne : i ≠ a := by rintro rfl; contradiction
    simp [value,startLoad,mem,mt (@l i) mem,mt (@r i) mem,ne]
  have twice (Z : Finset (Fin n)) : (∑ i : Fin n, if i ∈ Z then (2:ℤ) else 0) = 2*Z.card := by
    rw [←sum_filter]; simp; ring
  simp only [total,weight,sum_add_distrib,sum_sub_distrib,twice]; simp [score]

theorem existsHead {a : Fin n} {U X Y : Finset (Fin n)} (head : a ∈ U) :
    ∃ z, startLoad a U X Y a = some z := by simp [startLoad,head]

end PopRAM.Harvest

set_option autoImplicit false
namespace PopRAM.Harvest
open Finset Drift Recruit

/-- `seed` is the controller's single discretionary request. Each `tree`
can independently owe a clone carrying the same index. -/
inductive Plot (A : Type) where
  | other
  | seed (x : Option A)
  | free
  | tree (x : A) (owe : Bool)
  deriving DecidableEq, Fintype

namespace Plot
variable {A : Type} {n : ℕ}

def tag : Plot A → Tag
  | .free => .free
  | .seed (some _) | .tree _ true => .need
  | _ => .busy

def grow : Plot A → Plot A → Plot A × Plot A
  | .seed (some x),.free => (.seed none,.tree x false)
  | .tree x true,.free => (.tree x false,.tree x false)
  | x,y => (x,y)

def fruit : Plot A → Option A
  | .tree x _ => some x
  | _ => none

def balance : Plot A → Multiset A
  | .seed (some x) | .tree x false => {x}
  | .tree x true => {x,x}
  | _ => 0

def ledger (c : Fin n → Plot A) := ∑ i, balance (c i)

def classOf : Plot A → Option Bool
  | .other => none
  | .seed _ => some true
  | _ => some false

theorem classify (x y : Plot A) : classOf (grow x y).1 = classOf x ∧ classOf (grow x y).2 = classOf y := by
  unfold grow; split <;> simp [classOf]

theorem project (x y : Plot A) : (tag (grow x y).1,tag (grow x y).2) = take (tag x) (tag y) := by
  cases x with
  | seed a => cases a <;> cases y <;> simp [grow,tag,take] <;> rename_i val <;> cases val <;> rfl
  | tree a b => cases b <;> cases y <;> simp [grow,tag,take] <;> rename_i val <;> cases val <;> rfl
  | _ => cases y <;> simp [grow,tag,take]

theorem conserve (x y : Plot A) : balance (grow x y).1 + balance (grow x y).2 = balance x + balance y := by
  unfold grow; split <;> simp [balance]

theorem stepTag (c : Fin n → Plot A) (p : Pair n) : tag ∘ step grow c p = step take (tag ∘ c) p := by
  funext i; simp only [Function.comp_apply,step,←project]; split_ifs <;> rfl

theorem stepLedger (c : Fin n → Plot A) (p : Pair n) : ledger (step grow c p) = ledger c := by
  have e := effects grow c p balance; rw [conserve] at e; exact add_right_cancel e

theorem stepClass (c : Fin n → Plot A) (p : Pair n) (i) : classOf (step grow c p i) = classOf (c i) := by
  unfold step; split
  · subst i; exact (classify _ _).1
  split
  · subst i; exact (classify _ _).2
  rfl

end Plot
end PopRAM.Harvest

set_option autoImplicit false
namespace PopRAM.Harvest.Plot
open Finset Drift Recruit
variable {A : Type} {n : ℕ} {c : Fin n → Plot A}

def room (c : Fin n → Plot A) := univ.filter fun i => classOf (c i) = some false

theorem measure (x : Plot A) :
    (balance x).card + (if tag x = .free then 1 else 0) =
    (if classOf x = some false then 1 else 0) + (if tag x = .need then 1 else 0) := by
  cases x with
  | seed a => cases a <;> simp [balance,tag,classOf]
  | tree a b => cases b <;> simp [balance,tag,classOf]
  | _ => simp [balance,tag,classOf]

theorem capacity (c : Fin n → Plot A) :
    (ledger c).card + (pool (tag ∘ c)).card = (room c).card + (asking (tag ∘ c)).card := by
  have add : Multiset.card (ledger c) = ∑ i, (balance (c i)).card := by
    unfold ledger; generalize (univ : Finset (Fin n)) = s
    induction s using Finset.induction with
    | empty => simp
    | @insert a s h ih => rw [sum_insert h,sum_insert h,Multiset.card_add,ih]
  simp only [add,pool,room,asking,Function.comp_apply,Finset.card_filter,←sum_add_distrib]
  exact sum_congr rfl (fun i _ => measure _)

theorem plenty (h : n + 4*(ledger c).card ≤ 4*(room c).card) : Plenty (tag ∘ c) := by
  have := capacity c; unfold Plenty; omega

def done (c : Fin n → Plot A) := ∀ i, tag (c i) ≠ .need

theorem done.closed (h : done c) (p : Pair n) : done (step grow c p) := by
  change ∀ i, (tag ∘ step grow c p) i ≠ .need
  rw [stepTag]; intro i
  have left : (tag ∘ c) p.1.1 ≠ .need := h _
  have eq : take ((tag ∘ c) p.1.1) ((tag ∘ c) p.1.2) = ((tag ∘ c) p.1.1,(tag ∘ c) p.1.2) := by
    cases e : (tag ∘ c) p.1.1 <;> first | rfl | contradiction
  rw [step,eq]; split_ifs <;> exact h _

theorem done.stock (h : done c) (i) : balance (c i) = (fruit (c i)).toList := by
  have ok := h i; cases e : c i <;> rw [e] at ok
  case seed a => cases a <;> first | rfl | exact (ok rfl).elim
  case tree a b => cases b <;> first | rfl | exact (ok rfl).elim
  all_goals rfl

end PopRAM.Harvest.Plot

set_option autoImplicit false
namespace PopRAM.Harvest
open Drift Leveling Release
variable {n B k : ℕ} {A Q C R : Type} {b : Bus Q C R} {test : Bus.Inspect n Q} {ω : ℕ → Pair n}
    {x y : Fin n → Q}

theorem shadow {S : Type} (δ : Q → Q → Q × Q) (ρ : S → S → S × S) (f : Q → S)
    (acts : ∀ u v, (f (δ u v).1,f (δ u v).2) = ρ (f u) (f v)) (x : Fin n → Q) (p : Pair n) :
    f ∘ step δ x p = step ρ (f ∘ x) p := by
  funext i; simp only [Function.comp_apply,step,←acts]; split_ifs <;> rfl

theorem block {S : Type} (δ : Q → Q → Q × Q) (ρ : S → S → S × S) (f : Q → S)
    (acts : ∀ u v, (f (δ u v).1,f (δ u v).2) = ρ (f u) (f v)) (x : Fin n → Q) (ω : ℕ → Pair n) (B : ℕ) :
    f ∘ run δ x ω B = run ρ (f ∘ x) ω B := by
  induction B with
  | zero => rfl
  | succ B ih => rw [run,shadow δ ρ f acts,ih,run]

theorem arrives (f : Q → Plot A) (survey : ∀ z, test.hire z = Plot.tag ∘ (f ∘ z))
    (grow : ∀ u v, (f (b.pair k u v).1,f (b.pair k u v).2) = Plot.grow (f u) (f v))
    (stay : ∀ u v, (f (b.blend k u v).1,f (b.blend k u v).2) = Plot.grow (f u) (f v))
    (quota : n + 4*(Plot.ledger (f ∘ x)).card ≤ 4*(Plot.room (f ∘ x)).card)
    (checked : b.Sample test k x y) : Plot.done (f ∘ y) := by
  obtain ⟨ω,B,tested,path⟩ := checked
  have ok := tested.1; rw [survey] at ok
  have acts (u v) : ((Plot.tag ∘ f) (b.pair k u v).1,(Plot.tag ∘ f) (b.pair k u v).2) =
      Recruit.take ((Plot.tag ∘ f) u) ((Plot.tag ∘ f) v) := by
    rw [Function.comp_apply,Function.comp_apply,Function.comp_apply,Function.comp_apply,
      ←Plot.project,←grow]
  have complete : Plot.done (f ∘ run (b.pair k) x ω B) := by
    change ∀ i, ((Plot.tag ∘ f) ∘ run (b.pair k) x ω B) i ≠ .need
    rw [block _ _ _ acts]; exact ok (Plot.plenty quota)
  induction path with
  | refl => exact complete
  | tail _ act ih => obtain ⟨p,rfl⟩ := act; rw [shadow _ _ _ stay]; exact ih.closed p

theorem levels (f : Q → Load) (survey : ∀ z, test.load z = f ∘ z)
    (mixes : ∀ u v, (f (b.pair k u v).1,f (b.pair k u v).2) = mix (f u) (f v))
    (stay : ∀ u v, (f (b.blend k u v).1,f (b.blend k u v).2) = mix (f u) (f v))
    (fit : Fit (f ∘ x)) (checked : b.Sample test k x y) : Close (f ∘ y) := by
  obtain ⟨ω,B,tested,path⟩ := checked
  have ok := tested.2; rw [survey] at ok
  induction path with
  | refl => rw [block _ _ _ mixes]; exact ok fit
  | tail _ act ih => obtain ⟨p,rfl⟩ := act; rw [shadow _ _ _ stay]; exact ih.next p

end PopRAM.Harvest

set_option autoImplicit false
namespace PopRAM.Release

/-- Instruction j enters at 2j+1. At 2j+2, freeze the reaction and
broadcast the read request for the following instruction, if any. -/
structure Tape (Q C R : Type) where
  length : ℕ
  stride : ℕ
  pos : 0 < stride
  initial : C
  fast : Q → Prop
  bell : ℕ → Q → Prop
  fire : ℕ → Q → Q → Q × Q
  update : ℕ → C → Q → Option Q
  command : ℕ → Q → Option R → C
  prompt : ℕ → Q → C
  answer : ℕ → C → Q → Option R
  openAt : ∀ j x, fast x → bell j x
  reacts : ∀ j x y, fire j x y ≠ (x,y) → fast x ∧ fast y ∧ fast (fire j x y).1 ∧ fast (fire j x y).2
  asleep : ∀ j c x, ¬bell j x → update j c x = some x
  stays : ∀ j c x y, update j c x = some y → (fast x → fast y) ∧ (bell j x → bell j y)

namespace Tape
variable {Q C R : Type} (p : Tape Q C R)
noncomputable section
open Classical

def awake (k : ℕ) (x : Q) := k = 0 ∨ 2*p.length ≤ k ∨ p.bell (k/2) x

theorem existsNext (x : Node Q) : ∃ k, x.epoch < k ∧ p.awake k x.body :=
  ⟨max (x.epoch+1) (2*p.length),Nat.lt_succ_self _ |>.trans_le (le_max_left ..),.inr (.inl (le_max_right ..))⟩

def due (x : Node Q) := Nat.find (p.existsNext x)

theorem later (x : Node Q) : x.epoch < p.due x := (Nat.find_spec (p.existsNext x)).1

theorem rings (x : Node Q) : p.awake (p.due x) x.body := (Nat.find_spec (p.existsNext x)).2

theorem first (x : Node Q) (k : ℕ) (lt : x.epoch < k) (yes : p.awake k x.body) : p.due x ≤ k :=
  Nat.find_min' (p.existsNext x) ⟨lt,yes⟩

theorem quick (j : ℕ) (x : Q) (live : p.fast x) : p.due ⟨j,x⟩ = j+1 :=
  (p.first _ _ (Nat.lt_succ_self _) (.inr (.inr (p.openAt _ _ live)))).antisymm (p.later _)

def take (k : ℕ) (c : C) (x : Q) := if k%2 = 1 then p.update (k/2) c x else some x

def pair (k : ℕ) (x y : Q) := if k%2 = 1 then p.fire (k/2) x y else (x,y)

def bus : Bus Q C R where
  first := p.initial
  stride := p.stride
  pos := p.pos
  last := 2*p.length
  pair := p.pair
  take := p.take
  propose k x ans := if k%2 = 0 then p.command (k/2) x ans else p.prompt (k/2+1) x
  query k c y := if y.epoch = k ∧ k%2 = 0 ∧ 0 < k then p.answer (k/2) c y.body else none
  due := p.due
  later := p.later
  sleeps := by
    intro x k lo hi c; unfold take; split
    · exact p.asleep _ _ _ (fun e => hi.not_ge (p.first _ k lo (.inr (.inr e))))
    rfl
  wakes := fun x lt => p.first _ _ lt (.inr (.inl le_rfl))
  still := by intro x y; simp [pair]

end
end Tape
end PopRAM.Release

set_option autoImplicit false
namespace PopRAM.Release.Tape
variable {Q C R : Type} (p : Tape Q C R)

theorem changed {k : ℕ} {x y} (e : p.pair k x y ≠ (x,y)) : k%2 = 1 ∧ p.fast x ∧ p.fast y ∧
    p.fast (p.pair k x y).1 ∧ p.fast (p.pair k x y).2 := by
  unfold pair at *; split at e
  · rename_i h; rw [if_pos h]; exact ⟨h,p.reacts _ _ _ e⟩
  contradiction

theorem steady : p.bus.Steady := by
  intro k x y
  change p.due ⟨k,x⟩ ≤ p.due ⟨k,(p.pair k x y).1⟩ ∧ p.due ⟨k,y⟩ ≤ p.due ⟨k,(p.pair k x y).2⟩
  by_cases e : p.pair k x y = (x,y)
  · rw [e]; exact ⟨le_rfl,le_rfl⟩
  obtain ⟨_,l,r,a,b⟩ := p.changed e
  rw [p.quick _ _ l,p.quick _ _ r,p.quick _ _ a,p.quick _ _ b]; exact ⟨le_rfl,le_rfl⟩

theorem spaced : p.bus.Spaced := by
  refine ⟨p.steady,?_,?_,?_⟩
  · intro j x y h; obtain ⟨_,l,r,_⟩ := p.changed h; exact ⟨p.quick _ _ l,p.quick _ _ r⟩
  · intro j x y h c u; have odd := (p.changed h).1
    exact if_neg (by omega : (j+1)%2 ≠ 1)
  intro j x y h u v; have odd := (p.changed h).1
  exact if_neg (by omega : (j+1)%2 ≠ 1)

theorem dormant : p.bus.Dormant := by
  intro x k lt before j y
  have slow : ¬p.fast x.body := fun h => before.not_ge (p.first x k lt (.inr (.inr (p.openAt _ _ h))))
  exact ⟨Classical.byContradiction fun h => slow (p.changed h).2.1,Classical.byContradiction fun h => slow (p.changed h).2.2.1⟩

theorem transmit {k c x y} (ok : p.take k c x = some y) : (p.fast x → p.fast y) ∧ (p.awake k x → p.awake k y) := by
  unfold take at ok; split at ok
  · obtain ⟨dense,on⟩ := p.stays _ _ _ _ ok
    exact ⟨dense,fun e => e.imp_right (fun h => h.imp_right on)⟩
  cases ok; exact ⟨id,id⟩

theorem live : p.bus.Dense p.fast := by
  refine ⟨fun j x h => (p.quick j x h).le,fun k c x y old h => (p.transmit h).1 old,?_,?_⟩
  · intro k x y l; by_cases e : p.pair k x y = (x,y)
    · change p.fast (p.pair k x y).1; rwa [e]
    exact (p.changed e).2.2.2.1
  intro k x y r; by_cases e : p.pair k x y = (x,y)
  · change p.fast (p.pair k x y).2; rwa [e]
  exact (p.changed e).2.2.2.2

def stamped (x : Node Q) := p.awake x.epoch x.body

theorem legal : p.bus.Legal p.stamped := by
  refine ⟨fun x c q _ h => (p.transmit h).2 (p.rings x),?_⟩
  intro k x y l r; by_cases e : p.pair k x y = (x,y)
  · change p.awake k (p.pair k x y).1 ∧ p.awake k (p.pair k x y).2; rw [e]; exact ⟨l,r⟩
  obtain ⟨_,_,_,a,b⟩ := p.changed e
  exact ⟨.inr (.inr (p.openAt _ _ a)),.inr (.inr (p.openAt _ _ b))⟩

theorem precision : p.bus.Exact := by
  intro k c y r h; simp only [bus] at h; split at h
  · exact ‹_ ∧ _›.1
  contradiction

end PopRAM.Release.Tape

set_option autoImplicit false
namespace PopRAM.Release.Tape
open Drift
variable {n k j : ℕ} {Q C R : Type} (p : Tape Q C R) {x y : Fin n → Q}

def quiet (x y : Q) := (x,y)

theorem even (j : ℕ) : p.bus.pair (2*j) = quiet := by
  funext x y; change p.pair (2*j) x y = _; simp [pair,quiet]

theorem odd (j : ℕ) : p.bus.pair (2*j+1) = p.fire j := by
  funext x y; change p.pair (2*j+1) x y = _; rw [pair,if_pos (by omega),show (2*j+1)/2=j by omega]

theorem work (j : ℕ) (c : C) : p.bus.take (2*j+1) c = p.update j c := by
  funext x; change p.take (2*j+1) c x = _; rw [take,if_pos (by omega),show (2*j+1)/2=j by omega]

theorem freeze (j : ℕ) (c : C) : p.bus.take (2*j) c = some := by
  funext x; change p.take (2*j) c x = _; simp [take]

theorem active (j : ℕ) : p.bus.blend (2*j+1) = p.fire j := by
  funext x y; simp [Bus.blend,p.even,p.odd,quiet]

def tail (j : ℕ) := if j = 0 then quiet else p.fire (j-1)

theorem settled (j : ℕ) : p.bus.blend (2*j) = p.tail j := by
  funext x y; cases j with
  | zero => simp [Bus.blend,p.even,tail,show p.bus.pair 0 = quiet from p.even 0]
  | succ j =>
    rw [Bus.blend,if_neg (by omega),show 2*(j+1)-1=2*j+1 by omega,p.odd,p.even]; simp [quiet,tail]

theorem rest (x : Fin n → Q) (q : Pair n) : step quiet x q = x := by
  funext i; unfold step; split_ifs <;> subst_vars <;> rfl

theorem fixed (path : Reachable quiet x y) : x = y := by
  induction path with
  | refl => rfl
  | tail _ e ih => obtain ⟨q,rfl⟩ := e; rwa [rest]

theorem constant (x : Fin n → Q) (ω : ℕ → Pair n) (B : ℕ) : run quiet x ω B = x := by
  induction B with
  | zero => rfl
  | succ _ ih => rw [run,rest,ih]

def Commits (j : ℕ) (c : C) (x y : Fin n → Q) := ∀ i, p.update j c (x i) = some (y i)

theorem unpack {log : ℕ → C}
    (round : p.bus.toEngine.script.Round log (2*j) x y) : p.Commits j (log (2*j+1)) x y := by
  obtain ⟨u,path,check⟩ := round
  change Reachable (p.bus.pair (2*j)) x u at path; rw [p.even] at path
  have same := fixed path; subst u
  intro i; rw [←p.work]; exact check i

theorem interact {log : ℕ → C}
    (round : p.bus.toEngine.script.Round log (2*j+1) x y) : Reachable (p.fire j) x y := by
  obtain ⟨u,path,check⟩ := round
  change Reachable (p.bus.pair (2*j+1)) x u at path; rw [p.odd] at path
  have same : u = y := by
    funext i; have e := check i
    change p.bus.take (2*j+1+1) _ (u i) = some (y i) at e
    rw [show 2*j+1+1=2*(j+1) by omega,p.freeze] at e; exact Option.some.inj e
  rwa [←same]

theorem idle (i j : Bool) (x y : Q) : p.bus.act (p.bus.start false i x) (p.bus.start false j y) =
    some (p.bus.start false i x,p.bus.start false j y) := by
  cases i <;> cases j <;> simp [Bus.act,Bus.route,Bus.start,Bus.revise,Bus.clocks,Bus.change,Bus.listenTo,bus,pair]

end PopRAM.Release.Tape

set_option autoImplicit false
namespace PopRAM.Release.Tape
variable {n j k : ℕ} {Q C R : Type} (p : Tape Q C R) {x y : Fin n → Q}

def Success (P : ℕ → (Fin n → Q) → Prop) := ∀ j < p.length, ∀ c x y z, P j x → p.Commits j c x y →
  Reachable (p.fire j) y z → P (j+1) z

theorem trust {log : ℕ → C} {P : ℕ → (Fin n → Q) → Prop} (proof : p.Success P)
    (path : p.bus.toEngine.script.Replay log (2*j) (2*k) x y) (size : j+k = p.length) (ok : P j x) :
    P p.length y := by
  induction k generalizing j x with
  | zero =>
    change x = y at path; rw [←size, Nat.add_zero,←path]; exact ok
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega,Script.Replay] at path
    obtain ⟨mid,one,rest⟩ := path
    rw [Script.Replay] at rest
    obtain ⟨out,two,last⟩ := rest
    rw [show 2*j+1+1=2*(j+1) by omega] at last
    exact ih last (by omega) (proof j (by omega) _ _ _ _ ok (p.unpack one) (p.interact two))

/-- The two predicates describe the stable boundary and the running reaction.
Only the latter needs a full fresh block before a successful freeze. -/
structure Proof (a : Fin n) (init : Fin n → Q) (test : Bus.Inspect n Q) where
  stable : ℕ → C → Option R → (Fin n → Q) → Prop
  moving : ℕ → C → (Fin n → Q) → Prop
  base : stable 0 p.initial none init
  hold : ∀ j c ans x, stable j c ans x → ∀ q, stable j c ans (step (p.tail j) x q)
  keep : ∀ j c x, moving j c x → ∀ q, moving j c (step (p.fire j) x q)
  respond : ∀ j c ans x, stable j c ans x → ∀ i r, 0 < j → p.answer j c (x i) = some r → ans = some r
  reply : ∀ j c r x, stable j c (some r) x → 0 < j ∧ ∃ i, ∀ y, Reachable (p.tail j) x y →
    p.answer j c (y i) = some r ∧ p.bell j (y i)
  enter : ∀ j c ans x, j < p.length → stable j c ans x →
    let d := p.command j (x a) ans
    ∃ y, p.Commits j d x y ∧ moving j d y
  finish : ∀ j c x y, j < p.length → moving j c x → p.bus.Sample test (2*j+1) x y →
    ∃ ans, stable (j+1) (p.prompt (j+1) (y a)) ans y

namespace Proof
variable {p} {a : Fin n} {init : Fin n → Q} {test : Bus.Inspect n Q} (h : p.Proof a init test)

def valid (k : ℕ) (c : C) (ans : Option R) (x : Fin n → Q) :=
  if k%2 = 0 then h.stable (k/2) c ans x else ans = none ∧ h.moving (k/2) c x

theorem even (j c ans x) : h.valid (2*j) c ans x ↔ h.stable j c ans x := by simp [valid]

theorem odd (j c ans x) : h.valid (2*j+1) c ans x ↔ ans = none ∧ h.moving j c x := by
  rw [valid,if_neg (by omega),show (2*j+1)/2=j by omega]

theorem preserve (k c ans x) (ok : h.valid k c ans x) (q) : h.valid k c ans (step (p.bus.blend k) x q) := by
  rcases Nat.even_or_odd k with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [←two_mul] at ok ⊢; rw [h.even] at ok ⊢; rw [p.settled]; exact h.hold _ _ _ _ ok q
  rw [h.odd] at ok ⊢; rw [p.active]; exact ⟨ok.1,h.keep _ _ _ ok.2 q⟩

end Proof
end PopRAM.Release.Tape

set_option autoImplicit false
namespace PopRAM.Release.Tape.Proof
open Drift
variable {n : ℕ} {Q C R : Type} {p : Tape Q C R} {a : Fin n} {init : Fin n → Q} {test : Bus.Inspect n Q}
    (h : p.Proof a init test)

theorem correct (k c ans x) (ok : h.valid k c ans x) : p.bus.Query k c ans x := by
  intro i r e; simp only [bus,eq_self_iff_true,true_and] at e
  split at e
  · rename_i good; rw [valid,if_pos good.1] at ok; exact h.respond _ _ _ _ ok i r (by omega) e
  contradiction

theorem source (k c r x) (ok : h.valid k c (some r) x) :
    ∃ i, ∀ y, Reachable (p.bus.blend k) x y → p.bus.Source k c (y i) r := by
  rw [valid] at ok; split at ok
  · rename_i eq; obtain ⟨pos,i,found⟩ := h.reply _ _ _ _ ok
    refine ⟨i,?_⟩; intro y path
    have blend := p.settled (k/2); rw [show 2*(k/2)=k by omega] at blend; rw [blend] at path
    obtain ⟨q,bell⟩ := found _ path
    exact ⟨by simpa [bus,eq,show 0 < k by omega] using q,fun j lt => p.first _ _ lt (.inr (.inr bell))⟩
  simp at ok

theorem advance (k c ans x y) (lt : k < p.bus.last) (ok : h.valid k c ans x) (pass : p.bus.Sample test k x y) :
    let d := p.bus.propose k (y a) ans
    ∃ z, p.bus.Accepted k d y z ∧ ∃ r, h.valid (k+1) d r z := by
  change k < 2*p.length at lt
  rcases Nat.even_or_odd k with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [←two_mul] at ok pass ⊢; rw [h.even] at ok
    obtain ⟨ω,B,_,path⟩ := pass; rw [p.even,constant,p.settled] at path
    have endp : h.stable j c ans y := by
      induction path with
      | refl => exact ok
      | tail _ e ih => obtain ⟨q,rfl⟩ := e; exact h.hold _ _ _ _ ih q
    obtain ⟨z,commit,good⟩ := h.enter _ _ _ _ (by omega) endp
    have gen : p.bus.propose (2*j) (y a) ans = p.command j (y a) ans := by simp [bus]
    rw [gen]; refine ⟨z,?_,none,(h.odd ..).mpr ⟨rfl,good⟩⟩
    intro i; rw [p.work]; exact commit i
  rw [h.odd] at ok
  have gen : p.bus.propose (2*j+1) (y a) ans = p.prompt (j+1) (y a) := by
    simp only [bus,if_neg (by omega : (2*j+1)%2 ≠ 0),show (2*j+1)/2=j by omega]
  obtain ⟨r,done⟩ := h.finish j c _ _ (by omega) ok.2 pass
  rw [gen]; refine ⟨y,?_,r,?_⟩
  · intro i; rw [show 2*j+1+1=2*(j+1) by omega,p.freeze]
  rw [show 2*j+1+1=2*(j+1) by omega,h.even]; exact done

def model {A : Finset (Fin n)} (openAt : ∀ i ∈ A, p.fast (init i)) : p.bus.Model A a init test where
  dense := p.fast
  live := p.live
  on := openAt
  sparse := p.dormant
  exactQuery := p.precision
  spaced := p.spaced
  valid := h.valid
  base := ⟨none,(h.even 0 ..).mpr h.base⟩
  preserve := h.preserve
  correct := h.correct
  respondent := h.source
  release := h.advance

end PopRAM.Release.Tape.Proof

set_option autoImplicit false
namespace PopRAM.Release.Tape
open Boot
variable {n u v : ℕ} {Q C R D : Type} {p : Tape Q C R} {a : Fin n} {init : Fin n → Q} {test : Bus.Inspect n Q}
    {lab : Fin n → Option (Fin u)} {pool : Fin n → Option ℕ}

def Display (p : Tape Q C R) (lab : Fin n → Option (Fin u)) (a : Fin n) (pool : Fin n → Option ℕ)
    (read : D → Option (Fin u) × Frame Q C R) (k : ℕ) (c : C) (ans : Option R) (y : Fin n → Q) :=
  (∀ i ∈ Factory.hubs lab a pool, ∀ f, k*p.stride ≤ f+p.stride → f+p.stride < k*p.stride+3*p.stride →
    ∀ w, w = none ∨ w = ans → ∃ d, read d = (lab i,⟨decide (i=a),true,f,⟨k,y i⟩,some c,w⟩)) ∧
  (∀ i ∉ Factory.hubs lab a pool, p.awake k (y i) → ∃ d, read d = (lab i,⟨false,false,0,⟨k,y i⟩,none,none⟩))

structure Proof.Fits (h : p.Proof a init test) (lab : Fin n → Option (Fin u)) (pool : Fin n → Option ℕ)
    (read : D → Option (Fin u) × Frame Q C R) : Prop where
  start : ∀ i ∈ Factory.hubs lab a pool, p.fast (init i)
  still : ∀ j ≤ p.length, ∀ c ans x, h.stable j c ans x → p.Display lab a pool read (2*j) c ans x
  work : ∀ j < p.length, ∀ c x, h.moving j c x → p.Display lab a pool read (2*j+1) c none x

noncomputable def factory (p : Tape Q C R) (width slots : ℕ) (first : Q) (raw : Option (Fin u) → Q)
    (memory : ℕ → Q) (report : Q → Option (Fin v)) : Factory u v Q C R :=
  ⟨p.bus,width,slots,first,raw,memory,report,p.idle⟩

noncomputable def Proof.compile {width slots first raw memory} {report : Q → Option (Fin v)}
    {read : D → Option (Fin u) × Frame Q C R}
    (h : p.Proof a ((p.factory width slots first raw memory report).init lab a pool) test)
    (codes : h.Fits lab pool read) : (p.factory width slots first raw memory report).Program test read lab a pool where
  model := h.model codes.start
  awake := p.stamped
  start := fun _ => .inl rfl
  legal := p.legal
  codes := by
    intro k c ans x bound ok; change k ≤ 2*p.length at bound
    change h.valid k c ans x at ok
    change p.Display lab a pool read k c ans x
    rcases Nat.even_or_odd k with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [←two_mul] at ok ⊢; exact codes.still _ (by omega) _ _ _ ((h.even ..).mp ok)
    obtain ⟨rfl,mov⟩ := (h.odd ..).mp ok
    exact codes.work j (by omega) _ _ mov

end PopRAM.Release.Tape

set_option autoImplicit false
namespace PopRAM.Harvest

inductive Job (u v w : ℕ) where
  | seed (bit : Fin w)
  | check
  | compare (input : Fin u) (bit : Fin w)
  | vote
  | write (input : Fin u) (bit : Fin w)
  | wipe
  | instruction (t : ℕ)
  | retire
  | emit (output : Fin v) (bit : Fin w)
  | stop
  deriving DecidableEq

namespace Job
variable {u v w : ℕ}

def bits (w : ℕ) := (List.finRange w).reverse.filter (fun i => decide (i.val+1 < w))

def count (input : Fin u) (bit : Fin w) : List (Job u v w) :=
  compare input bit :: (List.replicate (3*w+6) vote ++ [write input bit])

def frame (u v w : ℕ) : List (Job u v w) := (List.range (Rom.width w)).map instruction ++ [retire]

def agenda (u v w T : ℕ) : List (Job u v w) :=
  (bits w).flatMap (fun i => [seed i,check]) ++
  (List.finRange u).flatMap (fun x => (bits w).flatMap (count x)) ++ [wipe] ++
  (List.replicate T (frame u v w)).flatten ++
  (List.finRange v).flatMap (fun x => (bits w).flatMap (fun i => [emit x i,check])) ++ [stop]

theorem bitLength (w : ℕ) : (bits w).length ≤ w := by
  unfold bits; exact (List.length_filter_le ..).trans (by simp)

theorem flat {A B : Type} (l : List A) (f : A → List B) (b : ℕ) (le : ∀ x, (f x).length ≤ b) :
    (l.flatMap f).length ≤ l.length*b := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]; have := le x; omega

theorem size (u v w T : ℕ) : (agenda u v w T).length ≤
    w*2 + u*(w*(3*w+8)) + 1 + T*(4*w+2) + v*(w*2) + 1 := by
  have twice (f : Fin w → Job u v w) : ((bits w).flatMap (fun i => [f i,check])).length ≤ w*2 :=
    (flat _ _ 2 (fun _ => by simp)).trans (Nat.mul_le_mul_right _ (bitLength w))
  have input (x : Fin u) : ((bits w).flatMap (count (v := v) x)).length ≤ w*(3*w+8) := by
    exact (flat _ _ _ (by intro; simp [count])).trans (Nat.mul_le_mul_right _ (bitLength w))
  have cpu : (List.replicate T (frame u v w)).flatten.length = T*(4*w+2) := by
    induction T with
    | zero => simp
    | succ T ih => rw [List.replicate_succ,List.flatten_cons,List.length_append,ih,Nat.succ_mul T]; simp [frame,Rom.width]; all_goals ring
  have read := flat (List.finRange u) (fun x => (bits w).flatMap (count (v := v) x)) _ input
  have emitters := flat (List.finRange v) (fun x => (bits w).flatMap (fun i => [emit (u := u) x i,check])) _ (fun x => twice (emit x))
  simp only [List.length_finRange] at read emitters
  have weights := twice seed
  simp only [agenda,List.length_append,List.length_singleton]; omega

end Job
end PopRAM.Harvest

set_option autoImplicit false
namespace PopRAM.Harvest.Job
variable {w : ℕ}

theorem bound (P : PProgram) (hw : 0 < w) :
    (agenda (P.TR w) (P.TP w) w (P.T w)).length ≤ 23*w*P.S w := by
  have small : 1 ≤ P.S w := by have := P.tram_pos w; unfold PProgram.S; omega
  have tr : P.TR w * w ≤ P.S w := by unfold PProgram.S; omega
  have tp : P.TP w ≤ P.S w := by unfold PProgram.S; omega
  have le : P.T w ≤ P.S w := by
    have := Nat.le_mul_of_pos_right (P.TR w) hw; unfold PProgram.T PProgram.S; omega
  have x := Nat.mul_le_mul tr (show 3*w+8 ≤ 11*w by omega)
  have y := Nat.mul_le_mul le (show 4*w+2 ≤ 6*w by omega)
  have z := Nat.mul_le_mul_right (w*2) tp
  have h := Nat.le_mul_of_pos_right w small
  apply (size ..).trans
  nlinarith only [x,y,z,h,hw]

end PopRAM.Harvest.Job

set_option autoImplicit false
namespace PopRAM.Harvest.Job
open Rom Slow
variable {m u v w : ℕ}

def source (x : Fin u) (i : Fin w) : Slot m u v w := .inl (.inl (.inr (.inl x),i))
def output (x : Fin v) (i : Fin w) : Slot m u v w := .inl (.inl (.inr (.inr x),i))

def alarm (k : Slot m u v w) : Job u v w → Prop
  | .write x i => source x i = k
  | .instruction t => Bell t k
  | .emit x i => output x i = k
  | _ => False

noncomputable section
open Classical

def hits (k : Slot m u v w) (l : List (Job u v w)) := (l.filter (fun e => decide (alarm k e))).length

theorem add (k : Slot m u v w) (l r : List (Job u v w)) : hits k (l++r) = hits k l + hits k r := by
  simp [hits]

theorem each {A : Type} (k : Slot m u v w) (l : List A) (f : A → List (Job u v w))
    (b : ℕ) (le : ∀ x, hits k (f x) ≤ b) : hits k (l.flatMap f) ≤ l.length*b := by
  induction l with
  | nil => simp [hits]
  | cons x xs ih => rw [List.flatMap_cons,add,List.length_cons,Nat.succ_mul]; have := le x; omega

theorem sub {A : Type} (l : List A) (test : A → Bool) (h : l.Nodup) (matchOne : ∀ x y, test x → test y → x = y) :
    (l.filter test).length ≤ 1 := by
  cases e : l.filter test with
  | nil => simp
  | cons x xs =>
    have nd := h.filter test; rw [e,List.nodup_cons] at nd
    have head : x ∈ l.filter test := by rw [e]; simp
    cases xs with
    | nil => simp
    | cons y ys =>
      have next : y ∈ l.filter test := by rw [e]; simp
      have eq := matchOne x y (List.mem_filter.mp head).2 (List.mem_filter.mp next).2
      exact (nd.1 (by simp [eq])).elim

theorem atMost {A : Type} (l : List A) (test : A → Bool) (h : l.Nodup) (allowed : Finset A)
    (check : ∀ x, test x → x ∈ allowed) : (l.filter test).length ≤ allowed.card := by
  rw [←List.toFinset_card_of_nodup (h.filter test)]
  exact Finset.card_le_card (by intro i hi; exact check i (List.mem_filter.mp (List.mem_toFinset.mp hi)).2)

theorem frameHits (k : Slot m u v w) : hits k (frame u v w) ≤ 5 := by
  rw [frame,add]; simp only [hits,List.filter_map,List.length_map]
  have eq : (List.filter (fun e => decide (alarm k e)) [.retire]).length = 0 := by simp [decide_eq_false (show ¬alarm k .retire from id)]
  rw [eq,Nat.add_zero]
  let i := match k with | .inl (.inl (_,r)) => r.val | _ => 0
  let options : Finset ℕ := {0,1+i,1+w+3*i,1+w+3*i+1,1+w+3*i+2}
  have bound : options.card ≤ 5 := by
    unfold options
    have data (a b c d e : ℕ) : ({a,b,c,d,e} : Finset ℕ).card ≤ 5 := by
      have h1 := Finset.card_insert_le a ({b,c,d,e} : Finset ℕ)
      have h2 := Finset.card_insert_le b ({c,d,e} : Finset ℕ)
      have h3 := Finset.card_insert_le c ({d,e} : Finset ℕ)
      have h4 := Finset.card_insert_le d ({e} : Finset ℕ)
      rw [Finset.card_singleton] at h4; omega
    apply data
  refine (atMost _ _ List.nodup_range options ?_).trans bound
  intro t yes; change decide (Bell t k) = true at yes
  have on := of_decide_eq_true yes
  rcases k with (⟨d,r⟩|r)|b
  · simp only [options,i,Finset.mem_insert,Finset.mem_singleton]; rcases on with ⟨rfl,_⟩|rfl|⟨s,h⟩
    · simp
    · simp
    fin_cases s <;> simp_all
  · contradiction
  · simp [options,show t = 0 from on]

end
end PopRAM.Harvest.Job

set_option autoImplicit false
namespace PopRAM.Harvest.Job
open Rom Slow Classical

theorem consHits {m u v w} (k : Slot m u v w) (e : Job u v w) (l : List (Job u v w)) :
    hits k (e::l) = if alarm k e then hits k l + 1 else hits k l := by
  by_cases h : alarm k e <;> simp [hits,h]

theorem noVotes {m u v w} (k : Slot m u v w) (j : ℕ) : hits k (List.replicate j .vote) = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [List.replicate_succ,consHits,if_neg (by simp [alarm]),ih]

theorem noHits {m u v w} (k : Slot m u v w) : hits k [] = 0 := rfl
variable {m u v w : ℕ}

theorem traceBits (k : Slot m u v w) (f : Fin w → List (Job u v w)) (test : Fin w → Bool)
    (eq : ∀ i, hits k (f i) = (test i).toNat) (unique : ∀ i j, test i → test j → i = j) :
    hits k ((bits w).flatMap f) ≤ 1 := by
  have same (l : List (Fin w)) : hits k (l.flatMap f) = (l.filter test).length := by
    induction l with
    | nil => rfl
    | cons i l ih => rw [List.flatMap_cons,add,eq,ih]; cases h : test i <;> simp [h,add_comm]
  rw [same]; apply sub _ _ _ unique; unfold bits; apply List.Nodup.filter; simp; exact List.nodup_finRange w

theorem readHits (k : Slot m u v w) (x : Fin u) : hits k ((bits w).flatMap (count x)) ≤ 1 := by
  apply traceBits k _ (fun i => decide (source x i = k))
  · intro i; by_cases e : source x i = k <;> simp [count,consHits,alarm,e,add,noVotes,noHits]
  intro i j a b; simpa [source] using ((of_decide_eq_true a).trans (of_decide_eq_true b).symm)

theorem emitHits (k : Slot m u v w) (x : Fin v) : hits k ((bits w).flatMap (fun i => [emit x i,check])) ≤ 1 := by
  apply traceBits k _ (fun i => decide (output x i = k))
  · intro i; by_cases e : output x i = k <;> simp [consHits,alarm,e,noHits]
  intro i j a b; simpa [output] using ((of_decide_eq_true a).trans (of_decide_eq_true b).symm)

theorem maxHits (k : Slot m u v w) (T : ℕ) : hits k (agenda u v w T) ≤ u + T*5 + v := by
  have seedZero : hits k ((bits w).flatMap (fun i => [seed i,check])) ≤ (bits w).length*0 :=
    each _ _ _ 0 (by intro; simp [consHits,alarm,noHits])
  have read := each k (List.finRange u) (fun x => (bits w).flatMap (count x)) _ (readHits k)
  have emitters := each k (List.finRange v) (fun x => (bits w).flatMap (fun i => [emit x i,check])) _ (emitHits k)
  simp only [List.length_finRange] at read emitters
  have wipeZero : hits k [wipe] = 0 := by simp [consHits,alarm,noHits]
  have stopZero : hits k [stop] = 0 := by simp [consHits,alarm,noHits]
  have cpu : hits k (List.replicate T (frame u v w)).flatten ≤ T*5 := by
    induction T with
    | zero => simp [hits]
    | succ T ih => rw [List.replicate_succ,List.flatten_cons,add,Nat.succ_mul]; have := frameHits k; omega
  simp only [agenda,add]; omega

end PopRAM.Harvest.Job

set_option autoImplicit false
namespace PopRAM.Harvest.Job
open Rom Classical
variable {m u v w : ℕ}
noncomputable section

def atTime (l : List (Job u v w)) (j : ℕ) := l[j]?.getD .stop

def calls (k : Slot m u v w) : List (Job u v w) → List ℕ
  | [] => []
  | a::l => if alarm k a then 0 :: (calls k l).map Nat.succ else (calls k l).map Nat.succ

theorem length (k : Slot m u v w) (l : List (Job u v w)) : (calls k l).length = hits k l := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases e : alarm k a <;> simp [calls,e,hits] at * <;> omega

theorem called (k : Slot m u v w) (l : List (Job u v w)) (j : ℕ) (hit : alarm k (atTime l j)) : j ∈ calls k l := by
  induction l generalizing j with
  | nil => simp [atTime,alarm] at hit
  | cons a l ih =>
    cases j with
    | zero => change alarm k a at hit; simp [calls,hit]
    | succ j =>
      have mem := ih j (by simpa [atTime] using hit)
      have found : j+1 ∈ (calls k l).map Nat.succ := List.mem_map.mpr ⟨j,mem,rfl⟩
      rw [calls]; split <;> simp [found]

def ringing (k : Slot m u v w) (l : List (Job u v w)) :=
  0 :: (2*l.length) :: ((calls k l).map (fun j => 2*j) ++ (calls k l).map (fun j => 2*j+1))

theorem rings {l : List (Job u v w)} {k : Slot m u v w} {j : ℕ} (le : j ≤ 2*l.length)
    (h : j = 0 ∨ 2*l.length ≤ j ∨ alarm k (atTime l (j/2))) : j ∈ ringing k l := by
  rcases h with rfl|e|on
  · simp [ringing]
  · rw [le.antisymm e]; simp [ringing]
  have mem := called _ _ _ on
  apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_append.mpr
  rcases Nat.even_or_odd j with a|a
  · left; exact List.mem_map.mpr ⟨_,mem,by obtain ⟨q,rfl⟩ := a; omega⟩
  right; exact List.mem_map.mpr ⟨_,mem,by obtain ⟨q,rfl⟩ := a; omega⟩

theorem short (k : Slot m u v w) (T : ℕ) : (ringing k (agenda u v w T)).length ≤ 2+2*(u+T*5+v) := by
  simp only [ringing,List.length_cons,List.length_append,List.length_map,length]
  have := maxHits k T; omega

end
end PopRAM.Harvest.Job

set_option autoImplicit false
namespace PopRAM.City
open Harvest Rom Slow

abbrev Token (w v : ℕ) := Fin w ⊕ Fin v

structure Person (code : List Instr) (m u v w : ℕ) where
  label : Option (Fin u)
  leader : Bool
  cpu : Header code m u v w
  plot : Plot (Token w v)
  marked : Bool
  charge : ℤ
  vote : Option Bool

abbrev Site (code : List Instr) (m u v w : ℕ) := Person code m u v w ⊕ (Slot m u v w × Tile m u v w)

inductive Packet (code : List Instr) (m u v w : ℕ) where
  | blank
  | decision (vote : Option Bool)
  | bit (b : Bool)
  | ask (head : Header code m u v w)
  | commit (msg : Message code m u v w)

abbrev Answer (m u v w : ℕ) := Bool ⊕ Tile m u v w

variable {m u v w : ℕ} {code : List Instr}

def raw (label : Option (Fin u)) (leader : Bool) : Person code m u v w :=
  ⟨label,leader,boot code m u v w,if leader then .seed none else if label.isSome then .other else .free,false,0,none⟩

def plot : Site code m u v w → Plot (Token w v)
  | .inl z => z.plot
  | .inr _ => .other

def load : Site code m u v w → Leveling.Load
  | .inl z => some z.charge
  | .inr _ => none

def report (z : Site code m u v w) : Option (Fin v) := match (plot z).fruit with
  | some (.inr j) => some j
  | _ => none

def fast : Site code m u v w → Prop
  | .inl _ => True
  | .inr _ => False

def bell (job : Job u v w) : Site code m u v w → Prop
  | .inl _ => True
  | .inr (k,_) => Job.alarm k job

def grow (x y : Person code m u v w) :=
  let z := Plot.grow x.plot y.plot
  ({x with plot := z.1},{y with plot := z.2})

def mix (x y : Person code m u v w) :=
  let z := Leveling.unit x.charge y.charge
  ({x with charge := z.1},{y with charge := z.2})

def exchange (job : Job u v w) (x y : Person code m u v w) :=
  match job with
  | .seed _ | .emit .. => grow x y
  | .compare .. | .vote => mix x y
  | _ => (x,y)

def fire (job : Job u v w) : Site code m u v w → Site code m u v w → Site code m u v w × Site code m u v w
  | .inl x,.inl y => let z := exchange job x y; (.inl z.1,.inl z.2)
  | x,y => (x,y)

end PopRAM.City

set_option autoImplicit false
namespace PopRAM.City
open Harvest Rom Slow
variable {m u v w : ℕ} {code : List Instr}

namespace Person

def seed (z : Person code m u v w) (i : Fin w) :=
  {z with plot := match z.plot with
    | .seed _ => .seed (some (.inl i))
    | .tree x _ => .tree x true
    | p => p}

def emit (z : Person code m u v w) (j : Fin v) (b : Bool) :=
  {z with cpu := boot code m u v w, plot := match z.plot with
    | .seed _ => .seed (if b then some (.inr j) else none)
    | .tree x _ => .tree x (decide (x = Sum.inr j))
    | p => p}

def included (z : Person code m u v w) (i : Fin w) := z.marked || decide (z.plot.fruit = some (.inl i))

def compare (z : Person code m u v w) (x : Fin u) (i : Fin w) :=
  {z with charge := ((if z.label = some x then 2 else 0) - (if z.included i then 2 else 0)) +
    (if z.leader then 1 else 0), vote := none}

def write (z : Person code m u v w) (i : Fin w) (b : Bool) :=
  {z with
    marked := if i.val = 0 then false else z.marked || (b && decide (z.plot.fruit = some (Sum.inl i)))
    charge := 0
    vote := none}

noncomputable section
open Classical

def street (hw : 0 < w) (job : Job u v w) (c : Packet code m u v w) (z : Person code m u v w) :
    Option (Person code m u v w) :=
  match job with
  | .seed i => some (z.seed i)
  | .check => if z.plot.tag = .need then none else some z
  | .compare x i => some (z.compare x i)
  | .vote => match c with
    | .decision v => if Permit z.vote v (some z.charge) then
        some {z with charge := if v.isSome then 0 else 2*z.charge, vote := v} else none
    | _ => none
  | .write _ i => match c with
    | .bit b => if z.vote = some b then some (z.write i b) else none
    | _ => none
  | .wipe => some (raw z.label z.leader)
  | .instruction t => if z.leader then match c with
    | .commit msg => (msg.head hw t z.cpu).map (fun h => {z with cpu := h})
    | _ => none
    else some z
  | .retire => some (if z.leader then {z with cpu := forward z.cpu} else z)
  | .emit j _ => match c with
    | .bit b => some (z.emit j b)
    | _ => none
  | .stop => some {z with cpu := boot code m u v w}

end
end Person
end PopRAM.City

set_option autoImplicit false
namespace PopRAM.City
open Harvest Rom Slow
variable {m u v w : ℕ} {code : List Instr}
noncomputable section
open Classical

def patch (hw : 0 < w) (job : Job u v w) (c : Packet code m u v w) (k : Slot m u v w) (x : Tile m u v w) :
    Option (Tile m u v w) :=
  if Job.alarm k job then
    match job,c with
    | .write j i,.bit b => some (.cell (.inl (.inr (.inl j),i)) b)
    | .instruction t,.commit msg => msg.patch hw t k x
    | .emit ..,.bit b => if x.bit = b then some x else none
    | _,_ => none
  else some x

def update (hw : 0 < w) (job : Job u v w) (c : Packet code m u v w) : Site code m u v w → Option (Site code m u v w)
  | .inl z => (z.street hw job c).map Sum.inl
  | .inr (k,x) => (patch hw job c k x).map (fun y => .inr (k,y))

def command (job : Job u v w) (x : Site code m u v w) (r : Option (Answer m u v w)) : Packet code m u v w :=
  match x with
  | .inl z => match job with
    | .vote => .decision (propose z.vote (some z.charge))
    | .write .. => .bit (z.vote.getD false)
    | .instruction _ => .commit ⟨z.cpu,r.bind Sum.getRight?⟩
    | .emit .. => .bit ((r.bind Sum.getLeft?).getD false)
    | _ => .blank
  | _ => .blank

def prompt (job : Job u v w) (x : Site code m u v w) : Packet code m u v w :=
  match job,x with
  | .instruction _,.inl z => .ask z.cpu
  | _,_ => .blank

def answer (hw : 0 < w) (job : Job u v w) (c : Packet code m u v w) (x : Site code m u v w) : Option (Answer m u v w) :=
  match job,x with
  | .instruction t,.inr (k,y) => match c with
    | .ask h => if select code hw t h.ip h.chip = some k then some (.inr y) else none
    | _ => none
  | .emit j i,.inr (k,y) => if Job.output j i = k then some (.inl y.bit) else none
  | _,_ => none

end
end PopRAM.City

set_option autoImplicit false
namespace PopRAM.City
open Harvest Rom Slow Release
variable {m u v w n : ℕ} {code : List Instr}

theorem inert (hw : 0 < w) (j : Job u v w) (c : Packet code m u v w) (x : Site code m u v w)
    (off : ¬bell j x) : update hw j c x = some x := by
  rcases x with x|⟨k,x⟩
  · exact (off trivial).elim
  change ¬Job.alarm k j at off; simp [update,patch,off]

theorem kind (hw : 0 < w) (j : Job u v w) (c : Packet code m u v w) (x y : Site code m u v w)
    (h : update hw j c x = some y) : (fast x → fast y) ∧ (bell j x → bell j y) := by
  rcases x with x|⟨k,x⟩
  · rw [update] at h; obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp h; exact ⟨id,id⟩
  rw [update] at h; obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp h; exact ⟨id,id⟩

noncomputable def program (code : List Instr) (m : ℕ) (hw : 0 < w) (jobs : List (Job u v w)) (stride : ℕ)
    (pos : 0 < stride) : Tape (Site code m u v w) (Packet code m u v w) (Answer m u v w) where
  length := jobs.length
  stride := stride
  pos := pos
  initial := .blank
  fast := fast
  bell j := bell (Job.atTime jobs j)
  fire j := fire (Job.atTime jobs j)
  update j := update hw (Job.atTime jobs j)
  command j := command (Job.atTime jobs j)
  prompt j := prompt (Job.atTime jobs j)
  answer j := answer hw (Job.atTime jobs j)
  openAt := by intro j x h; cases x <;> first | trivial | contradiction
  reacts := by
    intro j x y h; rcases x with x|⟨k,x⟩ <;> rcases y with y|⟨l,y⟩ <;> first | exact (h rfl).elim | exact ⟨trivial,trivial,trivial,trivial⟩
  asleep j := inert hw _
  stays j := kind hw _

def test (n : ℕ) (code : List Instr) (m u v w : ℕ) : Bus.Inspect n (Site code m u v w) where
  hire x := Plot.tag ∘ (plot ∘ x)
  load x := load ∘ x

def count (m u v w : ℕ) := Fintype.card (Slot m u v w)

theorem countFits (m u v : ℕ) (hw : 3 ≤ w) : count m u v w + 1 ≤ (m+u+v+4)*w := by
  unfold count Slot; rw [Fintype.card_sum,Fintype.card_bool,Layout.keys]; nlinarith

noncomputable def key (m u v w i : ℕ) : Slot m u v w :=
  if h : i < count m u v w then (Fintype.equivFin _).symm ⟨i,h⟩ else .inr false

def blank (m u v w : ℕ) := image m v (fun _ : Fin u => 0) (MState.init (w := w) [])

noncomputable def cell (code : List Instr) (m u v w i : ℕ) : Site code m u v w :=
  let d := key m u v w i
  .inr (d,blank m u v w d)

noncomputable def factory (code : List Instr) (m : ℕ) (hw : 0 < w) (jobs : List (Job u v w)) (stride : ℕ)
    (pos : 0 < stride) (width : ℕ) := (program code m hw jobs stride pos).factory width (count m u v w)
      (.inl (raw none true)) (fun i : Option (Fin u) => .inl (raw i false)) (cell code m u v w) report

end PopRAM.City

set_option autoImplicit false
namespace PopRAM.City
open Harvest Rom Slow Release Boot Finset

structure Map (m u v w n : ℕ) where
  lab : Fin n → Option (Fin u)
  a : Fin n
  p : Fin n → Option ℕ
  good : Assign lab a (count m u v w) p

namespace Map
variable {m u v w n : ℕ} {code : List Instr} (g : Map m u v w n)

def pop := univ.filter fun i => g.p i = none

def garden := available g.lab g.a g.p

def role (i : Fin n) := if i = g.a then some true else if i ∈ g.garden then some false else none

theorem head : g.p g.a = none := by
  cases e : g.p g.a with
  | none => rfl
  | some k => exact ((g.good.used _ _ e).1 rfl).elim

theorem leader : g.a ∈ g.pop := mem_filter.mpr ⟨mem_univ _,g.head⟩

theorem labelled (i) {x} (h : g.lab i = some x) : i ∈ g.pop := by
  apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
  cases e : g.p i with
  | none => rfl
  | some k => rw [(g.good.used _ _ e).2.1] at h; contradiction

theorem seed (i) : g.role i = some true ↔ i = g.a := by unfold role; split_ifs <;> simp_all

theorem tree (i) : g.role i = some false ↔ i ∈ g.garden := by
  have ne : i ∈ g.garden → i ≠ g.a := fun h => (mem_filter.mp h).2.1
  unfold role; split_ifs <;> simp_all

theorem openSpace (i) (off : i ∉ g.pop) : g.role i = none := by
  have oth : i ≠ g.a := fun e => off (e ▸ g.leader)
  have no : i ∉ g.garden := fun h => off (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.2.2⟩)
  simp [role,oth,no]

theorem seat (d : Slot m u v w) : ∃ i j, g.p i = some j ∧ key m u v w j = d := by
  let idx := Fintype.equivFin _ d
  obtain ⟨i,h,_⟩ := g.good.unique idx.val idx.isLt
  refine ⟨i,idx.val,h,?_⟩
  have lt : idx.val < count m u v w := idx.isLt
  rw [key,dif_pos lt]; exact (Fintype.equivFin _).symm_apply_apply _

theorem wide (many : n ≤ 2*g.garden.card) : n ≤ 2*g.pop.card := by
  have sub : g.garden ⊆ g.pop := by intro i hi; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.2.2⟩
  exact many.trans (Nat.mul_le_mul_left _ (card_le_card sub))

end Map
end PopRAM.City

set_option autoImplicit false
namespace PopRAM.City
open Harvest Rom Slow Release Boot Finset
variable {m u v w n : ℕ} {code : List Instr} (g : Map m u v w n)

def mark : Site code m u v w → Bool
  | .inl z => z.marked
  | .inr _ => false

def Map.control (i : Fin n) (h : Header code m u v w) := if i = g.a then h else boot code m u v w

def Map.Here (i : Fin n) (h : Header code m u v w) (st : Option Bool) (z : Person code m u v w) :=
  z.label = g.lab i ∧ z.leader = decide (i = g.a) ∧ z.cpu = g.control i h ∧ z.vote = st

structure Layout (h : Header code m u v w) (f : Rack m u v w) (st : Option Bool)
    (X : Fin n → Site code m u v w) : Prop where
  citizen : ∀ i ∈ g.pop, ∃ z, X i = .inl z ∧ g.Here i h st z
  memory : ∀ i j, g.p i = some j → X i = .inr (key m u v w j,f (key m u v w j))
  plots : ∀ i, (plot (X i)).classOf = g.role i

namespace Layout
variable {g} {h : Header code m u v w} {f : Rack m u v w} {st : Option Bool} {X : Fin n → Site code m u v w}
    (ok : Layout g h f st X)
include ok

theorem boss : ∃ z, X g.a = .inl z ∧ z.leader = true ∧ z.cpu = h ∧ z.vote = st := by
  obtain ⟨z,e,_,l,a,r⟩ := ok.citizen _ g.leader
  exact ⟨z,e,by simpa using l,by simpa [Map.control] using a,r⟩

theorem read (d : Slot m u v w) : ∃ i, X i = .inr (d,f d) := by
  obtain ⟨i,j,p,rfl⟩ := g.seat d; exact ⟨i,ok.memory _ _ p⟩

theorem locate {i d y} (atI : X i = .inr (d,y)) : y = f d := by
  cases e : g.p i with
  | some j => rw [ok.memory i j e] at atI; cases atI; rfl
  | none => obtain ⟨_,h,_⟩ := ok.citizen i (by simp [Map.pop,e]); rw [h] at atI; contradiction

theorem room : Plot.room (plot ∘ X) = g.garden := by
  ext i; simp [Plot.room,ok.plots,g.tree]

theorem present (i) : i ∈ g.pop ↔ ∃ x, load (X i) = some x := by
  cases e : g.p i with
  | some j => simp [Map.pop,e,ok.memory i j e,load]
  | none =>
    have yes : i ∈ g.pop := by simp [Map.pop,e]
    obtain ⟨z,atI,_⟩ := ok.citizen i yes
    simp [yes,atI,load]

theorem atLeader : ∃ x, load (X g.a) = some x := (ok.present _).mp g.leader

end Layout
end PopRAM.City

set_option autoImplicit false
namespace PopRAM.City
open Harvest Rom Finset
variable {m u v w n : ℕ} {code : List Instr} {g : Map m u v w n} {job : Job u v w}
    {h : Header code m u v w} {st : Option Bool} {f : Rack m u v w} {X : Fin n → Site code m u v w}

theorem fireClass (j : Job u v w) (x y : Site code m u v w) :
    (plot (fire j x y).1).classOf = (plot x).classOf ∧ (plot (fire j x y).2).classOf = (plot y).classOf := by
  rcases x with x|⟨k,x⟩ <;> rcases y with y|⟨l,y⟩ <;> try exact ⟨rfl,rfl⟩
  cases j <;> first | exact ⟨rfl,rfl⟩ | exact Plot.classify x.plot y.plot

theorem fireLeft (j : Job u v w) {i z} (ok : g.Here i h st z) (y : Site code m u v w) :
    ∃ u, (fire j (.inl z) y).1 = .inl u ∧ g.Here i h st u := by
  rcases y with y|⟨k,y⟩
  · cases j <;> exact ⟨_,rfl,ok⟩
  exact ⟨_,rfl,ok⟩

theorem fireRight (j : Job u v w) {i z} (ok : g.Here i h st z) (y : Site code m u v w) :
    ∃ u, (fire j y (.inl z)).2 = .inl u ∧ g.Here i h st u := by
  rcases y with y|⟨k,y⟩
  · cases j <;> exact ⟨_,rfl,ok⟩
  exact ⟨_,rfl,ok⟩

theorem Layout.react (ok : Layout g h f st X) (j : Job u v w) (q : Pair n) : Layout g h f st (step (fire j) X q) := by
  constructor
  · intro i hi; obtain ⟨z,atI,here⟩ := ok.citizen i hi
    unfold step; split
    · subst i; rw [atI]; exact fireLeft _ here _
    split
    · subst i; rw [atI]; exact fireRight _ here _
    exact ⟨z,atI,here⟩
  · intro i k hit; have atI := ok.memory i k hit
    unfold step; split
    · subst i; rw [atI]; rfl
    split
    · subst i; rw [atI]; cases X q.1.1 <;> rfl
    exact atI
  intro i; unfold step; split
  · subst i; exact (fireClass j _ _).1.trans (ok.plots _)
  split
  · subst i; exact (fireClass j _ _).2.trans (ok.plots _)
  exact ok.plots _

theorem fixedMark (j : Job u v w) (x y : Site code m u v w) :
    (mark (fire j x y).1,mark (fire j x y).2) = (mark x,mark y) := by
  rcases x with x|⟨k,x⟩ <;> rcases y with y|⟨l,y⟩ <;> try rfl
  cases j <;> rfl

theorem markReact (j : Job u v w) (X : Fin n → Site code m u v w) (q : Pair n) :
    mark ∘ step (fire j) X q = mark ∘ X := by
  rw [shadow (fire j) Release.Tape.quiet mark (fixedMark j),Release.Tape.rest]

end PopRAM.City

set_option autoImplicit false
namespace PopRAM.City
open Harvest Rom Finset
variable {m u v w n : ℕ} {code : List Instr} {g : Map m u v w n} {hw : 0 < w} {job : Job u v w}
    {c : Packet code m u v w} {h h' : Header code m u v w} {st st' : Option Bool} {f f' : Rack m u v w}
    {X Y : Fin n → Site code m u v w}

def Sent (hw : 0 < w) (job : Job u v w) (c : Packet code m u v w) (X Y : Fin n → Site code m u v w) :=
  ∀ i, update hw job c (X i) = some (Y i)

theorem Layout.possible (ok : Layout g h f st X)
    (persons : ∀ i ∈ g.pop, ∀ z, X i = .inl z → g.Here i h st z → ∃ r, z.street hw job c = some r)
    (file : ∀ k, ∃ y, patch hw job c k (f k) = some y) : ∃ Y, Sent hw job c X Y := by
  have each (i) : ∃ y, update hw job c (X i) = some y := by
    cases e : g.p i with
    | some j =>
      obtain ⟨y,done⟩ := file (key m u v w j)
      rw [ok.memory _ _ e,update,done]; exact ⟨_,rfl⟩
    | none =>
      have on : i ∈ g.pop := by simp [Map.pop,e]
      obtain ⟨z,atI,here⟩ := ok.citizen i on
      obtain ⟨r,done⟩ := persons _ on _ atI here
      rw [atI,update,done]; exact ⟨_,rfl⟩
  choose Y works using each; exact ⟨Y,works⟩

theorem Sent.person (e : Sent hw job c X Y) {i z} (on : X i = .inl z) :
    ∃ u, z.street hw job c = some u ∧ Y i = .inl u := by
  have r := e i; rw [on,update] at r
  obtain ⟨u,h,eq⟩ := Option.map_eq_some_iff.mp r; exact ⟨u,h,eq.symm⟩

theorem Sent.file (e : Sent hw job c X Y) (ok : Layout g h f st X) : ∃ f' : Rack m u v w, ∀ k, patch hw job c k (f k) = some (f' k) := by
  have each (k) : ∃ z, patch hw job c k (f k) = some z := by
    obtain ⟨i,atI⟩ := ok.read k
    have r := e i; rw [atI,update] at r
    obtain ⟨u,h,_⟩ := Option.map_eq_some_iff.mp r; exact ⟨u,h⟩
  choose file works using each; exact ⟨file,works⟩

theorem Sent.layout (e : Sent hw job c X Y) (ok : Layout g h f st X) (file : ∀ k, patch hw job c k (f k) = some (f' k))
    (persons : ∀ i ∈ g.pop, ∀ z r, X i = .inl z → g.Here i h st z → z.street hw job c = some r →
      g.Here i h' st' r ∧ r.plot.classOf = g.role i) : Layout g h' f' st' Y := by
  have mem (i j) (hit : g.p i = some j) : Y i = .inr (key m u v w j,f' (key m u v w j)) := by
    have step := e i; rw [ok.memory i j hit,update,file] at step; exact (Option.some.inj step).symm
  have agents (i) (hi : i ∈ g.pop) : ∃ r, Y i = .inl r ∧ g.Here i h' st' r ∧ r.plot.classOf = g.role i := by
    obtain ⟨z,atI,hz⟩ := ok.citizen i hi
    obtain ⟨r,action,after⟩ := e.person atI
    exact ⟨r,after,persons i hi z r atI hz action⟩
  refine ⟨fun i hi => (agents i hi).imp (fun _ v => ⟨v.1,v.2.1⟩),mem,?_⟩
  intro i; cases p : g.p i with
  | none => obtain ⟨r,a,_,hr⟩ := agents i (by simp [Map.pop,p]); rw [a]; exact hr
  | some j => rw [mem i j p,g.openSpace i (by simp [Map.pop,p])]; rfl

end PopRAM.City

set_option autoImplicit false
namespace PopRAM.City
open Harvest Rom Finset
variable {m u v w n t : ℕ} {code : List Instr} {g : Map m u v w n} {hw : 0 < w}
    {h b : Header code m u v w} {f f' : Rack m u v w} {X Y : Fin n → Site code m u v w}
    {msg : Message code m u v w}

theorem ramPatch (hw : 0 < w) (msg : Message code m u v w) (t : ℕ) (d : Slot m u v w) (x : Tile m u v w) :
    patch hw (.instruction t) (.commit msg) d x = msg.patch hw t d x := by
  classical
  by_cases bell : Bell t d
  · simp [patch,Job.alarm,bell]
  simp [patch,Job.alarm,bell,Message.patch]

theorem Layout.ramSend (ok : Layout g h f none X) (write : msg.write hw t h f b f') :
    ∃ Y, Sent hw (.instruction t) (.commit msg) X Y := by
  apply ok.possible
  · intro i hi z atI hz
    obtain ⟨lab,lead,cpu,_⟩ := hz
    by_cases head : i = g.a
    · simp [Person.street,lead,cpu,Map.control,head,write.1]
    simp [Person.street,lead,head]
  intro d; rw [ramPatch]; exact ⟨_,write.2 d⟩

theorem Layout.ramRead (ok : Layout g h f none X) {c : Packet code m u v w}
    (sent : Sent hw (.instruction t) c X Y) : ∃ msg b f', c = .commit msg ∧ msg.write hw t h f b f' ∧
      Layout g b f' none Y := by
  obtain ⟨z,atA,leader,cpu,_⟩ := ok.boss
  obtain ⟨y,action,_⟩ := sent.person atA
  cases c <;> simp only [Person.street,leader,if_true,cpu] at action <;> try contradiction
  rename_i msg
  obtain ⟨b,issue,_⟩ := Option.map_eq_some_iff.mp action
  obtain ⟨f',file⟩ := Sent.file sent ok
  refine ⟨msg,b,f',rfl,⟨issue,fun k => by rw [←ramPatch]; exact file k⟩,Sent.layout sent ok file ?_⟩
  intro i hi x r atI here step
  have same := ok.plots i; rw [atI] at same
  obtain ⟨lab,lead,chip,vote⟩ := here
  by_cases l : i = g.a
  · simp [Person.street,chip,lead,Map.control,l,issue] at step
    subst r; exact ⟨⟨lab,by simp [l],by simp [Map.control,l],vote⟩,same⟩
  simp [Person.street,lead,l] at step; subst r
  exact ⟨⟨lab,lead,by simpa [Map.control,l] using chip,vote⟩,same⟩

theorem Layout.retire (ok : Layout g h f none X) {c : Packet code m u v w} (sent : Sent hw .retire c X Y) :
    Layout g (forward h) f none Y := by
  refine sent.layout ok (fun k => by simp [patch,Job.alarm]) ?_
  intro i hi x r atI here step
  have same := ok.plots i; rw [atI] at same
  obtain ⟨lab,lead,chip,vote⟩ := here
  by_cases l : i = g.a <;> simp [Person.street,lead,l] at step <;> subst r
  · exact ⟨⟨lab,by simp [l],by simp [chip,Map.control,l],vote⟩,same⟩
  exact ⟨⟨lab,lead,by simpa [Map.control,l] using chip,vote⟩,same⟩

end PopRAM.City

set_option autoImplicit false
namespace PopRAM.City
open Harvest Rom Finset Release Drift
variable {m u v w n : ℕ} {code : List Instr}

def hires : Job u v w → Prop
  | .seed _ | .emit .. => True
  | _ => False

def votes : Job u v w → Prop
  | .compare .. | .vote => True
  | _ => False

theorem crops {j : Job u v w} (on : hires j) (x y : Site code m u v w) :
    (plot (fire j x y).1, plot (fire j x y).2) = Plot.grow (plot x) (plot y) := by
  have l (p : Plot (Token w v)) : Plot.grow p .other = (p,.other) := by unfold Plot.grow; split <;> simp_all
  rcases x with x|⟨k,x⟩ <;> rcases y with y|⟨d,y⟩
  · cases j <;> first | rfl | contradiction
  · exact (l _).symm
  · rfl
  rfl

theorem bare {j : Job u v w} (off : ¬hires j) (x y : Site code m u v w) :
    (plot (fire j x y).1,plot (fire j x y).2) = Tape.quiet (plot x) (plot y) := by
  rcases x with x|⟨k,x⟩ <;> rcases y with y|⟨d,y⟩ <;> try rfl
  cases j <;> first | rfl | exact (off trivial).elim

theorem currents {j : Job u v w} (on : votes j) (x y : Site code m u v w) :
    (load (fire j x y).1,load (fire j x y).2) = Leveling.mix (load x) (load y) := by
  rcases x with x|⟨k,x⟩ <;> rcases y with y|⟨d,y⟩ <;> try rfl
  cases j <;> first | rfl | contradiction

theorem calm {j : Job u v w} (off : ¬votes j) (x y : Site code m u v w) :
    (load (fire j x y).1,load (fire j x y).2) = Tape.quiet (load x) (load y) := by
  rcases x with x|⟨k,x⟩ <;> rcases y with y|⟨d,y⟩ <;> try rfl
  cases j <;> first | rfl | exact (off trivial).elim

structure Ripe (X : Fin n → Site code m u v w) : Prop where
  ready : Plot.done (plot ∘ X)
  close : Leveling.Close (load ∘ X)

structure Weather (j : Job u v w) (X : Fin n → Site code m u v w) : Prop where
  space : hires j → Recruit.Plenty (Plot.tag ∘ (plot ∘ X))
  paid : ¬hires j → Plot.done (plot ∘ X)
  fit : votes j → Leveling.Fit (load ∘ X)
  close : ¬votes j → Leveling.Close (load ∘ X)

variable {X Y : Fin n → Site code m u v w} {j : Job u v w}

theorem Ripe.step (ok : Ripe X) (j : Job u v w) (p : Pair n) : Ripe (step (fire j) X p) := by
  constructor
  · by_cases h : hires j
    · rw [shadow _ _ _ (crops h)]; exact ok.ready.closed _
    rw [shadow _ _ _ (bare h),Tape.rest]; exact ok.ready
  by_cases h : votes j
  · rw [shadow _ _ _ (currents h)]; exact ok.close.next _
  rw [shadow _ _ _ (calm h),Tape.rest]; exact ok.close

theorem Weather.step (ok : Weather j X) (p : Pair n) : Weather j (step (fire j) X p) := by
  constructor
  · intro on; rw [shadow _ _ _ (crops on),Plot.stepTag]; exact Recruit.closed _ (ok.space on) _
  · intro off; rw [shadow _ _ _ (bare off),Tape.rest]; exact ok.paid off
  · intro on; rw [shadow _ _ _ (currents on)]; have fit := ok.fit on
    refine ⟨by rw [(Leveling.mass _ _).2]; exact fit.dense,?_⟩
    intro i; have h := Leveling.interval _ _ (fit.small p.1.1) (fit.small p.1.2)
    unfold PopRAM.step; split
    · exact h.1
    split
    · exact h.2
    exact fit.small _
  intro off; rw [shadow _ _ _ (calm off),Tape.rest]; exact ok.close off

theorem Weather.reach (ok : Weather j X) (path : Reachable (fire j) X Y) : Weather j Y := by
  induction path with
  | refl => exact ok
  | tail _ e ih => obtain ⟨p,rfl⟩ := e; exact ih.step p

end PopRAM.City

set_option autoImplicit false
namespace PopRAM.City
open Harvest Rom Finset Release Drift
variable {m u v w n t : ℕ} {code : List Instr} {X Y : Fin n → Site code m u v w} {j : Job u v w}

theorem paidSlots (Z : Fin n → Plot (Token w v)) (h : Recruit.Plenty (Plot.tag ∘ Z)) :
    n + 4*(Plot.ledger Z).card ≤ 4*(Plot.room Z).card := by
  have := Plot.capacity Z; unfold Recruit.Plenty at h; omega

theorem Weather.pass {b : Bus (Site code m u v w) (Packet code m u v w) (Answer m u v w)}
    (ok : Weather j X) (real : b.pair t = fire j) (delay : b.blend t = fire j)
    (sample : b.Sample (test n code m u v w) t X Y) : Ripe Y := by
  have endp : Weather j Y := by
    obtain ⟨ω,B,tests,path⟩ := sample; rw [real,delay] at path
    have middle : Weather j (run (fire j) X ω B) := by
      clear path tests; induction B with
      | zero => exact ok
      | succ B ih => rw [run]; exact ih.step _
    exact middle.reach path
  constructor
  · by_cases on : hires j
    · exact arrives plot (fun _ => rfl) (by rw [real]; exact crops on) (by rw [delay]; exact crops on)
        (paidSlots _ (ok.space on)) sample
    exact endp.paid on
  by_cases on : votes j
  · exact levels load (fun _ => rfl) (by rw [real]; exact currents on) (by rw [delay]; exact currents on)
      (ok.fit on) sample
  exact endp.close on

theorem Ripe.weather (ok : Ripe X) (a : ¬hires j) (b : ¬votes j) : Weather j X :=
  ⟨fun h => (a h).elim,fun _ => ok.ready,fun h => (b h).elim,fun _ => ok.close⟩

theorem still (a : ¬hires j) (b : ¬votes j) : fire (code := code) (m := m) j = Tape.quiet := by
  funext x y; rcases x with x|⟨k,x⟩ <;> rcases y with y|⟨l,y⟩ <;> try rfl
  cases j <;> first | rfl | exact (a trivial).elim | exact (b trivial).elim

end PopRAM.City

set_option autoImplicit false
namespace PopRAM.City
open Harvest Rom Release
variable {m u v w n : ℕ} {code : List Instr} {a : Fin n} {hw : 0 < w} {X Y : Fin n → Site code m u v w}
    {j : Job u v w} {c : Packet code m u v w} {ans : Option (Answer m u v w)}

def Face (x y : Site code m u v w) := match x,y with
  | .inl s,.inl t => s.cpu = t.cpu
  | .inr p,.inr q => p = q
  | _,_ => False

theorem Face.refl (x : Site code m u v w) : Face x x := by cases x <;> rfl

theorem Face.trans {x y z : Site code m u v w} (l : Face x y) (r : Face y z) : Face x z := by
  cases x <;> cases y <;> cases z <;> simp [Face] at * <;> exact l.trans r

theorem kept (j : Job u v w) (x y : Site code m u v w) : Face x (fire j x y).1 ∧ Face y (fire j x y).2 := by
  rcases x with x|⟨k,x⟩ <;> rcases y with y|⟨l,y⟩ <;> try exact ⟨Face.refl _,Face.refl _⟩
  cases j <;> exact ⟨rfl,rfl⟩

def Same (X Y : Fin n → Site code m u v w) := ∀ i, Face (X i) (Y i)

theorem faces (path : Reachable (fire j) X Y) : Same X Y := by
  induction path with
  | refl => exact fun _ => Face.refl _
  | tail _ act ih =>
    obtain ⟨q,rfl⟩ := act; intro i; refine (ih i).trans ?_; unfold step; split
    · subst i; exact (kept ..).1
    split
    · subst i; exact (kept ..).2
    exact Face.refl _

theorem Face.prompt {x y : Site code m u v w} (h : Face x y) (j : Job u v w) : City.prompt j x = City.prompt j y := by
  cases x <;> cases y <;> cases j <;> simp [Face,City.prompt] at * <;> assumption

theorem Face.data {x y : Site code m u v w} (h : Face x y) (hw : 0 < w) (j : Job u v w) (c : Packet code m u v w) :
    answer hw j c x = answer hw j c y ∧ (bell j x ↔ bell j y) := by
  rcases x with x|p <;> rcases y with y|q <;> try contradiction
  · cases j <;> exact ⟨rfl,Iff.rfl⟩
  change p = q at h; subst q; exact ⟨rfl,Iff.rfl⟩

structure Quiz (hw : 0 < w) (j : Job u v w) (c : Packet code m u v w) (ans : Option (Answer m u v w))
    (X : Fin n → Site code m u v w) : Prop where
  correct : ∀ i r, answer hw j c (X i) = some r → ans = some r
  source : ∀ r, ans = some r → ∃ i, answer hw j c (X i) = some r ∧ bell j (X i)

theorem Quiz.change (old : Quiz hw j c ans X) (h : Same X Y) : Quiz hw j c ans Y := by
  constructor
  · intro i r e; exact old.correct i r (((h i).data hw j c).1.trans e)
  intro r e; obtain ⟨i,q,b⟩ := old.source r e
  have eq := (h i).data hw j c; exact ⟨i,eq.1.symm.trans q,eq.2.mp b⟩

end PopRAM.City

set_option autoImplicit false
namespace PopRAM.City
open Harvest Rom Release
variable {m u v w n : ℕ} {code : List Instr}

def Compact (h : Header code m u v w) := ∃ a : Fin 4, h.chip = .fetch a

def Cheap (c : Packet code m u v w) := c = .blank ∨ (∃ b, c = .bit b) ∨ ∃ s, c = .decision s

def Little (r : Option (Answer m u v w)) := r = none ∨ ∃ b, r = some (.inl b)

def Mild (X : Fin n → Site code m u v w) := ∀ i, -32 ≤ Leveling.value (load (X i)) ∧ Leveling.value (load (X i)) ≤ 32

def Sterile (X : Fin n → Site code m u v w) := ∀ i, (plot (X i)).balance = 0

inductive Signal (hw : 0 < w) (X : Fin n → Site code m u v w) (j : Job u v w) (h : Header code m u v w) :
    Packet code m u v w → Option (Answer m u v w) → Prop where
  | small {c ans} : Compact h → Cheap c → Little ans → Signal hw X j h c ans
  | ask (t : ℕ) (d : Label code m u v) : j = .instruction t → Sterile X →
      h = (unpack code hw t d).ctrl → Signal hw X j h (.ask h) ((unpack code hw t d).echo.map Sum.inr)
  | issued (t : ℕ) (d : Label code m u v) : j = .instruction t → Sterile X →
      (unpack code hw t d).head hw t (unpack code hw t d).ctrl = some h →
      Signal hw X j h (.commit (unpack code hw t d)) none

def Shown (g : Map m u v w n) (hw : 0 < w) (j : Job u v w) (c : Packet code m u v w)
    (ans : Option (Answer m u v w)) (X : Fin n → Site code m u v w) :=
  ∃ h f st, Layout g h f st X ∧ Seated f ∧ Mild X ∧ Signal hw X j h c ans

variable {g : Map m u v w n} {hw : 0 < w} {j : Job u v w} {c : Packet code m u v w}
    {ans : Option (Answer m u v w)} {X Y : Fin n → Site code m u v w}

theorem Mild.step (ok : Mild X) (j : Job u v w) (p : Pair n) : Mild (step (fire j) X p) := by
  change ∀ i, -32 ≤ Leveling.value ((load ∘ PopRAM.step (fire j) X p) i) ∧ Leveling.value ((load ∘ PopRAM.step (fire j) X p) i) ≤ 32
  by_cases on : votes j
  · rw [shadow _ _ _ (currents on)]; intro i
    have bounds := Leveling.interval _ _ (ok p.1.1) (ok p.1.2)
    unfold PopRAM.step; split
    · exact bounds.1
    split
    · exact bounds.2
    exact ok i
  rw [shadow _ _ _ (calm on),Tape.rest]; exact ok

theorem Sterile.step (ok : Sterile X) (j : Job u v w) (p : Pair n) : Sterile (step (fire j) X p) := by
  change ∀ i, ((plot ∘ PopRAM.step (fire j) X p) i).balance = 0
  by_cases on : hires j
  · rw [shadow _ _ _ (crops on)]
    have eq := Plot.conserve (plot (X p.1.1)) (plot (X p.1.2))
    rw [ok,ok,zero_add] at eq
    have both {a b : Multiset (Token w v)} (e : a+b=0) : a=0 ∧ b=0 := by
      have t := congrArg Multiset.card e
      rw [Multiset.card_add,Multiset.card_zero] at t
      exact ⟨Multiset.card_eq_zero.mp (by omega),Multiset.card_eq_zero.mp (by omega)⟩
    have pair := both eq
    intro i; unfold PopRAM.step; split
    · exact pair.1
    split
    · exact pair.2
    exact ok i
  rw [shadow _ _ _ (bare on),Tape.rest]; exact ok

theorem Shown.step (ok : Shown g hw j c ans X) (l : Job u v w) (p : Pair n) : Shown g hw j c ans (step (fire l) X p) := by
  obtain ⟨h,f,s,y,seat,low,packet⟩ := ok
  refine ⟨_,_,_,y.react l p,seat,low.step l p,?_⟩
  cases packet with
  | small a b d => exact .small a b d
  | ask t d e clean a => exact .ask t d e (clean.step l p) a
  | issued t d e clean a => exact .issued t d e (clean.step l p) a

end PopRAM.City

set_option autoImplicit false
namespace PopRAM.City
open Harvest Rom Release
variable {m u v w n : ℕ} {code : List Instr}

abbrev Town (code : List Instr) (m u v w n : ℕ) := Fin n → Site code m u v w

def Possible (g : Map m u v w n) (hw : 0 < w) (j : Job u v w) (X : Town code m u v w n) :=
  ∃ ans, Quiz hw j (prompt j (X g.a)) ans X ∧ Shown g hw j (prompt j (X g.a)) ans X ∧
    (Ripe X → let d := command j (X g.a) ans
              ∃ Y, Sent hw j d X Y ∧ Weather j Y ∧ Shown g hw j d none Y)

def Walk (g : Map m u v w n) (hw : 0 < w) (goal : Town code m u v w n → Prop) :
    List (Job u v w) → Town code m u v w n → Prop
  | [],X => goal X
  | j::l,X => Possible g hw j X ∧ ∀ c Y Z, Sent hw j c X Y → Reachable (fire j) Y Z → Walk g hw goal l Z

def Chain (g : Map m u v w n) (hw : 0 < w) (l : List (Job u v w)) (P Q : Town code m u v w n → Prop) :=
  ∀ X, P X → Walk g hw Q l X

variable {g : Map m u v w n} {hw : 0 < w} {j : Job u v w} {l r : List (Job u v w)}
    {P Q S : Town code m u v w n → Prop} {X Y : Town code m u v w n}

theorem Walk.append (run : Walk g hw Q l X) (after : Chain g hw r Q S) : Walk g hw S (l++r) X := by
  induction l generalizing X with
  | nil => exact after X run
  | cons j l ih =>
    rw [Walk] at run; rw [List.cons_append,Walk]
    exact ⟨run.1,fun c _ _ e path => ih (run.2 c _ _ e path)⟩

theorem Chain.nil (h : ∀ X, P X → Q X) : Chain g hw [] P Q := h

theorem Chain.single (start : ∀ X, P X → Possible g hw j X)
    (step : ∀ X c Y Z, P X → Sent hw j c X Y → Reachable (fire j) Y Z → Q Z) : Chain g hw [j] P Q := by
  intro X h; rw [Walk]; exact ⟨start X h,fun c Y Z e path => step X c Y Z h e path⟩

theorem Chain.seq (left : Chain g hw l P Q) (right : Chain g hw r Q S) : Chain g hw (l++r) P S :=
  fun X p => (left X p).append right

theorem Chain.weaken (run : Chain g hw l P Q) (h : ∀ X, Q X → S X) : Chain g hw l P S := by
  simpa using run.seq (Chain.nil h)

theorem Chain.pre (run : Chain g hw l Q S) (h : ∀ X, P X → Q X) : Chain g hw l P S :=
  fun X p => run X (h X p)

theorem Chain.flat {A : Type} (f : A → List (Job u v w)) (xs : List A) (I : ℕ → Town code m u v w n → Prop)
    (i : ℕ) (step : ∀ j : Fin xs.length, Chain g hw (f xs[j]) (I (i+j.val)) (I (i+j.val+1))) :
    Chain g hw (xs.flatMap f) (I i) (I (i+xs.length)) := by
  induction xs generalizing i with
  | nil => simp; exact Chain.nil (fun _ h => h)
  | cons a l ih =>
    have first : Chain g hw (f a) (I i) (I (i+1)) := step ⟨0,by simp⟩
    have rest := ih (i+1) (by intro j; simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using step j.succ)
    rw [List.flatMap_cons,List.length_cons,show i+(l.length+1)=i+1+l.length by omega]
    exact first.seq rest

end PopRAM.City

set_option autoImplicit false
namespace PopRAM.City
open Harvest Release
variable {m u v w n i stride : ℕ} {code : List Instr} {g : Map m u v w n} {hw : 0 < w}
    {j : Job u v w} {c : Packet code m u v w} {r s : Option (Answer m u v w)} {jobs : List (Job u v w)}
    {goal : Town code m u v w n → Prop} {X Y Z : Town code m u v w n}

theorem Quiz.unique (a : Quiz hw j c r X) (b : Quiz hw j c s X) : r = s := by
  cases r with
  | some x => obtain ⟨i,h,_⟩ := a.source x rfl; exact (b.correct i x h).symm
  | none =>
    cases s with
    | none => rfl
    | some y => obtain ⟨i,h,_⟩ := b.source y rfl; exact a.correct i y h

theorem jobsAt (jobs : List (Job u v w)) (lt : i < jobs.length) :
    jobs.drop i = Job.atTime jobs i :: jobs.drop (i+1) := by
  rw [List.drop_eq_getElem_cons lt]; simp [Job.atTime,lt]

theorem Walk.next (run : Walk g hw goal (jobs.drop i) X) (lt : i < jobs.length)
    (sent : Sent hw (Job.atTime jobs i) c X Y) (path : Reachable (fire (Job.atTime jobs i)) Y Z) :
    Walk g hw goal (jobs.drop (i+1)) Z := by
  rw [jobsAt jobs lt,Walk] at run; exact run.2 c Y Z sent path

theorem Walk.current (run : Walk g hw goal (jobs.drop i) X) (finish : ∀ X, goal X → Possible g hw .stop X)
    (le : i ≤ jobs.length) : Possible g hw (Job.atTime jobs i) X := by
  rcases le.eq_or_lt with rfl|lt
  · rw [List.drop_length,Walk] at run; simpa [Job.atTime] using finish X run
  rw [jobsAt jobs lt,Walk] at run; exact run.1

theorem success (g : Map m u v w n) (hw : 0 < w) (jobs : List (Job u v w)) (pos : 0 < stride)
    (goal : Town code m u v w n → Prop) : (program code m hw jobs stride pos).Success
      (fun i => Walk g hw goal (jobs.drop i)) := by
  intro i lt c x y z h e path; exact h.next lt e path

structure Script (g : Map m u v w n) (hw : 0 < w) (jobs : List (Job u v w)) (goal : Town code m u v w n → Prop)
    (init : Town code m u v w n) : Prop where
  run : Walk g hw goal jobs init
  first : prompt (Job.atTime jobs 0) (init g.a) = .blank
  silent : Quiz hw (Job.atTime jobs 0) .blank none init
  ripe : Ripe init
  finish : ∀ X, goal X → Possible g hw .stop X

end PopRAM.City

set_option autoImplicit false
namespace PopRAM.City
open Harvest Release
variable {m u v w n : ℕ} {code : List Instr} (g : Map m u v w n) (hw : 0 < w) (jobs : List (Job u v w))
    (goal : Town code m u v w n → Prop)

def prior {code : List Instr} {m : ℕ} (jobs : List (Job u v w)) (i : ℕ) :=
  if i = 0 then Tape.quiet else fire (code := code) (m := m) (Job.atTime jobs (i-1))

def Future (i : ℕ) (X : Town code m u v w n) := ∀ Y, Reachable (prior jobs i) X Y → Walk g hw goal (jobs.drop i) Y

structure Stable (i : ℕ) (c : Packet code m u v w) (r : Option (Answer m u v w)) (X : Town code m u v w n) : Prop where
  plan : Future g hw jobs goal i X
  ripe : Ripe X
  label : c = prompt (Job.atTime jobs i) (X g.a)
  quiz : Quiz hw (Job.atTime jobs i) c r X
  picture : Shown g hw (Job.atTime jobs i) c r X
  start : i = 0 → r = none

structure Moving (i : ℕ) (c : Packet code m u v w) (X : Town code m u v w n) : Prop where
  plan : Future g hw jobs goal (i+1) X
  weather : Weather (Job.atTime jobs i) X
  picture : Shown g hw (Job.atTime jobs i) c none X

variable {g hw jobs goal} {X Y : Town code m u v w n} {i : ℕ} {c : Packet code m u v w} {r : Option (Answer m u v w)}

theorem Future.pass (h : Future g hw jobs goal i X) (e : Reachable (prior jobs i) X Y) : Future g hw jobs goal i Y :=
  fun _ rest => h _ (e.trans rest)

theorem past (e : Reachable (prior jobs (code := code) (m := m) i) X Y) : Same X Y := by
  unfold prior at e; split at e
  · have eq := Tape.fixed e; subst Y; exact fun _ => Face.refl _
  exact faces e

theorem Stable.step (h : Stable g hw jobs goal i c r X) (q : Pair n) :
    Stable g hw jobs goal i c r (step (prior jobs i) X q) := by
  have path : Reachable (prior jobs i) X (PopRAM.step (prior jobs i) X q) := Relation.ReflTransGen.single ⟨q,rfl⟩
  have same := past path
  refine ⟨h.plan.pass path,?_,h.label.trans ((same _).prompt _),h.quiz.change same,?_,h.start⟩
  · unfold prior; split
    · rw [Tape.rest]; exact h.ripe
    exact h.ripe.step ..
  unfold prior; split
  · rw [Tape.rest]; exact h.picture
  exact h.picture.step ..

theorem Moving.step (h : Moving g hw jobs goal i c X) (q : Pair n) :
    Moving g hw jobs goal i c (step (fire (Job.atTime jobs i)) X q) := by
  refine ⟨h.plan.pass ?_,h.weather.step q,h.picture.step _ q⟩
  simp only [prior,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
  exact Relation.ReflTransGen.single ⟨q,rfl⟩

end PopRAM.City

set_option autoImplicit false
namespace PopRAM.City
open Harvest Rom Release 
variable {m u v w n : ℕ} {code : List Instr} {g : Map m u v w n} {hw : 0 < w}
    {X Y Z : Town code m u v w n}

variable {stride : ℕ} {i : ℕ} {jobs : List (Job u v w)} {goal : Town code m u v w n → Prop}
    {init : Town code m u v w n} {c : Packet code m u v w} {ans : Option (Answer m u v w)}

theorem motion {δ : Site code m u v w → Site code m u v w → Site code m u v w × Site code m u v w}
    (ω : ℕ → Pair n) (B : ℕ) : Reachable δ X (run δ X ω B) := by
  induction B with
  | zero => exact .refl
  | succ b ih => exact .tail ih ⟨ω b,rfl⟩

variable (s : Script g hw jobs goal init)
include s

theorem Script.base : Stable g hw jobs goal 0 .blank none init := by
  have plan : Future g hw jobs goal 0 init := by
    intro y path; simp only [prior,if_true] at path
    rw [←Tape.fixed path,List.drop_zero]; exact s.run
  obtain ⟨r,quiz,showing,_⟩ := (plan init .refl).current s.finish (Nat.zero_le _)
  rw [s.first] at quiz showing
  rw [quiz.unique s.silent] at showing
  exact ⟨plan,s.ripe,s.first.symm,s.silent,showing,fun _ => rfl⟩

theorem Script.enter (lt : i < jobs.length) (x : Stable g hw jobs goal i c ans X) :
    ∃ Y, Sent hw (Job.atTime jobs i) (command (Job.atTime jobs i) (X g.a) ans) X Y ∧
      Moving g hw jobs goal i (command (Job.atTime jobs i) (X g.a) ans) Y := by
  have run := x.plan X .refl
  obtain ⟨r,quiz,_,start⟩ := run.current s.finish lt.le
  have old := x.quiz; rw [x.label] at old
  rw [quiz.unique old] at start
  obtain ⟨y,e,a,b⟩ := start x.ripe
  refine ⟨y,e,?_,a,b⟩
  intro z path; simp only [prior,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel] at path
  exact run.next lt e path

theorem Script.finishAt (pos : 0 < stride) (lt : i < jobs.length) (x : Moving g hw jobs goal i c X)
    (ok : (program code m hw jobs stride pos).bus.Sample (test n code m u v w) (2*i+1) X Y) :
    ∃ r, Stable g hw jobs goal (i+1) (prompt (Job.atTime jobs (i+1)) (Y g.a)) r Y := by
  let p := program code m hw jobs stride pos
  have ripe := x.weather.pass (p.odd i) (p.active i) ok
  obtain ⟨ω,B,_,path⟩ := ok
  rw [p.odd,p.active] at path
  have next : Reachable (prior jobs (i+1)) X Y := by
    simp only [prior,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    exact (motion ω B).trans path
  have plan := x.plan.pass next
  obtain ⟨r,q,view,_⟩ := (plan Y .refl).current s.finish lt
  exact ⟨r,plan,ripe,rfl,q,view,by simp⟩

omit s in
def Script.verify (s : Script g hw jobs goal init) (pos : 0 < stride) :
    (program code m hw jobs stride pos).Proof g.a init (test n code m u v w) where
  stable := Stable g hw jobs goal
  moving := Moving g hw jobs goal
  base := s.base
  hold _ _ _ _ x q := x.step q
  keep _ _ _ x q := x.step q
  respond _ _ _ _ x i r _ := x.quiz.correct i r
  reply := by
    intro j c r x h
    obtain ⟨i,e,a⟩ := h.quiz.source r rfl
    refine ⟨Nat.pos_of_ne_zero (fun z => by have := h.start z; contradiction),i,?_⟩
    intro y path
    have same := (past (jobs := jobs) (i := j) path i).data hw (Job.atTime jobs j) c
    exact ⟨same.1.symm.trans e,same.2.mp a⟩
  enter _ _ _ _ lt x := s.enter lt x
  finish _ _ _ _ lt x ok := s.finishAt pos lt x ok

theorem Script.trust (pos : 0 < stride) {log : ℕ → Packet code m u v w}
    (path : (program code m hw jobs stride pos).bus.toEngine.script.Replay log 0 (2*jobs.length) init Y) : goal Y := by
  have z := Tape.trust _ (j := 0) (k := jobs.length) (success g hw jobs pos goal) path
    (Nat.zero_add _) (by simpa using s.run)
  change Walk g hw goal (jobs.drop jobs.length) Y at z
  rw [List.drop_length,Walk] at z; exact z

end PopRAM.City

set_option autoImplicit false
namespace PopRAM.City
open Harvest Rom Release 
variable {m u v w n : ℕ} {code : List Instr} {g : Map m u v w n} {hw : 0 < w}
    {X Y Z : Town code m u v w n}

variable {j : Job u v w} {c : Packet code m u v w} {h : Header code m u v w} {f : Rack m u v w}

def Zeroed (X : Town code m u v w n) := ∀ i, Leveling.value (load (X i)) = 0

theorem Zeroed.mild (ok : Zeroed X) : Mild X := by intro i; rw [ok i]; omega

theorem Zeroed.close (ok : Zeroed X) : Leveling.Close (load ∘ X) := by
  intro i l a b ha hb
  have r := ok i; have s := ok l
  change load (X i) = _ at ha; change load (X l) = _ at hb
  rw [ha] at r; rw [hb] at s
  change a = 0 at r; change b = 0 at s; omega

theorem Sterile.done (ok : Sterile X) : Plot.done (plot ∘ X) := by
  intro i; have e := ok i
  change (plot (X i)).tag ≠ .need
  cases t : plot (X i) <;> rw [t] at e
  case seed a => cases a <;> simp [Plot.balance,Plot.tag] at *
  case tree a b => cases b <;> simp [Plot.balance,Plot.tag] at *
  all_goals simp [Plot.tag]

structure Clear (X : Town code m u v w n) : Prop where
  clean : Sterile X
  flat : Zeroed X
  fresh : ∀ i, mark (X i) = false

theorem Clear.ripe (ok : Clear X) : Ripe X := ⟨ok.clean.done,ok.flat.close⟩

def CpuOnly : Job u v w → Prop
  | .instruction _ | .retire => True
  | _ => False

theorem Sent.keep (e : Sent hw j c X Y) (only : CpuOnly j) (i : Fin n) :
    plot (Y i) = plot (X i) ∧ load (Y i) = load (X i) ∧ mark (Y i) = mark (X i) := by
  cases atI : X i with
  | inr p =>
    obtain ⟨k,x⟩ := p; have eq := e i; rw [atI,update] at eq
    obtain ⟨_,_,r⟩ := Option.map_eq_some_iff.mp eq; rw [←r]; exact ⟨rfl,rfl,rfl⟩
  | inl z =>
    obtain ⟨u,r,a⟩ := e.person atI; rw [a]
    cases j <;> try contradiction
    · by_cases yes : z.leader = true
      · cases c <;> simp only [Person.street,yes,if_true] at r <;> try contradiction
        obtain ⟨b,_,rfl⟩ := Option.map_eq_some_iff.mp r; exact ⟨rfl,rfl,rfl⟩
      simp [Person.street,yes] at r; subst u; exact ⟨rfl,rfl,rfl⟩
    simp only [Person.street,Option.some.injEq] at r; split at r <;> subst u <;> exact ⟨rfl,rfl,rfl⟩

theorem Clear.next (ok : Clear X) (e : Sent hw j c X Y) (only : CpuOnly j) : Clear Y := by
  constructor
  · intro i; rw [(e.keep only i).1]; exact ok.clean i
  · intro i; rw [(e.keep only i).2.1]; exact ok.flat i
  intro i; rw [(e.keep only i).2.2]; exact ok.fresh i

theorem quietPath (a : ¬hires j) (b : ¬votes j) (path : Reachable (fire j) X Y) : X = Y := by
  rw [still a b] at path; exact Tape.fixed path

theorem Layout.retireSend (ok : Layout g h f none X) (hw : 0 < w) (c : Packet code m u v w) :
    ∃ Y, Sent hw .retire c X Y := by
  apply ok.possible
  · intro i hi z atI hz; exact ⟨_,rfl⟩
  intro d; simp [patch,Job.alarm]

theorem Layout.retirePossible (ok : Layout g h f none X) (clean : Clear X) (seat : Seated f)
    (compact : Compact h) : Possible g hw .retire X := by
  have pr : prompt .retire (X g.a) = .blank := by cases X g.a <;> rfl
  refine ⟨none,?_,?_,?_⟩
  · constructor
    · intro i r e; cases t : X i <;> simp [t,answer] at e
    intro r e; contradiction
  · rw [pr]; exact ⟨_,_,_,ok,seat,clean.flat.mild,.small compact (.inl rfl) (.inl rfl)⟩
  intro _
  have cmd : command .retire (X g.a) none = .blank := by cases X g.a <;> rfl
  simp only [cmd]
  obtain ⟨Y,e⟩ := ok.retireSend hw .blank
  have later := clean.next e trivial
  exact ⟨Y,e,later.ripe.weather (by simp [hires]) (by simp [votes]),_,_,_,ok.retire e,seat,
    later.flat.mild,.small ⟨0,rfl⟩ (.inl rfl) (.inl rfl)⟩

end PopRAM.City

set_option autoImplicit false
namespace PopRAM.City
open Harvest Rom Release 
variable {m u v w n : ℕ} {code : List Instr} {g : Map m u v w n} {hw : 0 < w}
    {X Y Z : Town code m u v w n}

variable {h : Header code m u v w} {f : Rack m u v w} {input : Fin u → ℕ}
    {T b t : ℕ} {endState : MState w}

theorem Layout.ramQuiz (ok : Layout g h f none X)
    (run : Running code m v input hw endState T b t h f) :
    Quiz hw (.instruction t) (.ask h) ((pickup code hw t h.ip h.chip f).map Sum.inr) X := by
  classical
  constructor
  · intro i r e
    rcases atI : X i with z|⟨k,x⟩ <;> simp only [atI,answer] at e
    · contradiction
    have file := ok.locate atI
    by_cases same : select code hw t h.ip h.chip = some k
    · simpa [pickup,same,file] using (show (if select code hw t h.ip h.chip = some k then
        some (Sum.inr x : Answer m u v w) else none) = some r from e)
    simp [same] at e
  intro r e
  cases q : select code hw t h.ip h.chip with
  | none => simp [pickup,q] at e
  | some d =>
    obtain ⟨i,atI⟩ := ok.read d
    have ring := (run.band.selection run.seated.full q).1
    refine ⟨i,?_,?_⟩
    · rw [atI]; simpa [answer,q,pickup] using e
    rw [atI]; exact ring

theorem Layout.ramPossible (ok : Layout g h f none X)
    (run : Running code m v input hw endState T b t h f) (clean : Clear X) : Possible g hw (.instruction t) X := by
  obtain ⟨z,atA,_,cpu,_⟩ := ok.boss
  have ask : prompt (.instruction t) (X g.a) = .ask h := by rw [atA,prompt,cpu]
  let ans : Option (Answer m u v w) := (pickup code hw t h.ip h.chip f).map Sum.inr
  have cmd : command (.instruction t) (X g.a) ans = .commit (packet code hw t h.ip h.chip f) := by
    rw [atA,command,cpu]; unfold ans packet
    cases pickup code hw t h.ip h.chip f <;> rfl
  obtain ⟨d,packed⟩ := run.band.packed run.seated
  unfold Possible; rw [ask]
  refine ⟨ans,ok.ramQuiz run,⟨_,_,_,ok,run.seated,clean.flat.mild,?_⟩,?_⟩
  · have a := Signal.ask (hw := hw) (j := Job.instruction t) (h := h) t d rfl clean.clean (by rw [packed]; rfl)
    rw [packed] at a; exact a
  intro _
  simp only [cmd]
  obtain ⟨q,r,valid,after⟩ := run.possible
  obtain ⟨Y,e⟩ := ok.ramSend valid
  have next := clean.next e trivial
  obtain ⟨msg,q',r',matchMsg,valid',status⟩ := ok.ramRead e
  cases matchMsg
  obtain ⟨rfl,rfl⟩ := Message.deterministic _ _ _ valid valid'
  refine ⟨Y,e,next.ripe.weather (by simp [hires]) (by simp [votes]),_,_,_,status,
    after.seated,next.flat.mild,?_⟩
  rw [←packed]
  exact .issued t d rfl next.clean (by rw [packed]; exact valid.1)

theorem compactEnd (run : Running code m v input hw endState T b (width w) h f) : Compact h := by
  cases run.band with
  | stopped s atS halt ip rest => exact ⟨0,rest⟩
  | live s z i j atS after ip op dest frame => exact ⟨j,frame.done.1⟩

end PopRAM.City

set_option autoImplicit false
namespace PopRAM.City
open Harvest Rom Release 
variable {m u v w n : ℕ} {code : List Instr} {g : Map m u v w n} {hw : 0 < w}
    {X Y Z : Town code m u v w n}

variable (g : Map m u v w n) (hw : 0 < w) (input : Fin u → ℕ) (endState : MState w) (T : ℕ)

def Engine (b t : ℕ) (X : Town code m u v w n) :=
  Clear X ∧ ∃ h f, Layout g h f none X ∧ Running code m v input hw endState T b t h f

def Printed (X : Town code m u v w n) :=
  Clear X ∧ Slow.CPU.Valid input endState ∧ ∃ h, Compact h ∧ Layout g h (image m v input endState) none X

def Cycle (b : ℕ) (X : Town code m u v w n) :=
  if b < T then Engine g hw input endState T b 0 X else Printed g input endState X

variable {g hw input endState T} {b t : ℕ}

theorem pulse (b t : ℕ) : Chain g hw [.instruction t] (Engine (code := code) g hw input endState T b t)
    (Engine g hw input endState T b (t+1)) := by
  apply Chain.single
  · rintro X ⟨clean,h,f,ok,run⟩; exact ok.ramPossible run clean
  rintro X c Y Z ⟨clean,h,f,ok,run⟩ e path
  have eq := quietPath (by simp [hires]) (by simp [votes]) path; subst Z
  obtain ⟨msg,q,r,_,valid,status⟩ := ok.ramRead e
  exact ⟨clean.next e trivial,q,r,status,run.checked valid⟩

theorem train (b k : ℕ) : Chain g hw ((List.range k).map Job.instruction)
    (Engine (code := code) g hw input endState T b 0) (Engine g hw input endState T b k) := by
  induction k with
  | zero => exact Chain.nil (fun _ h => h)
  | succ k ih => rw [List.range_succ,List.map_append]; exact ih.seq (pulse b k)

theorem retireCycle (lt : b < T) : Chain g hw [.retire]
    (Engine (code := code) g hw input endState T b (width w)) (Cycle g hw input endState T (b+1)) := by
  apply Chain.single
  · rintro X ⟨clean,h,f,ok,run⟩; exact ok.retirePossible clean run.seated (compactEnd run)
  rintro X c Y Z ⟨clean,h,f,ok,run⟩ e path
  have eq := quietPath (by simp [hires]) (by simp [votes]) path; subst Z
  have next := ok.retire e
  rw [Cycle]; split
  · rename_i more; exact ⟨clean.next e trivial,_,_,next,run.cycle more⟩
  obtain ⟨rfl,valid⟩ := run.endAt (by omega)
  exact ⟨clean.next e trivial,valid,_,⟨0,rfl⟩,next⟩

theorem frame (lt : b < T) : Chain g hw (Job.frame u v w)
    (Cycle (code := code) g hw input endState T b) (Cycle g hw input endState T (b+1)) := by
  have e : Cycle (code := code) g hw input endState T b = Engine g hw input endState T b 0 := by
    funext X; simp [Cycle,lt]
  rw [e]; exact (train b (width w)).seq (retireCycle lt)

theorem series (k : ℕ) (le : k ≤ T) : Chain g hw (List.replicate k (Job.frame u v w)).flatten
    (Cycle (code := code) g hw input endState T 0) (Cycle g hw input endState T k) := by
  induction k with
  | zero => exact Chain.nil (fun _ h => h)
  | succ k ih =>
    rw [List.replicate_succ',List.flatten_append,List.flatten_singleton]
    exact (ih (by omega)).seq (frame le)

theorem compute (pos : 0 < T) (run : runSteps w code m (List.ofFn input) T = some endState)
    (prints : endState.nPrint ≤ v) :
    Chain g hw (List.replicate T (Job.frame u v w)).flatten
      (fun X => Clear X ∧ Layout g (boot code m u v w) (image m v input (MState.init (List.ofFn input))) none X)
      (Printed g input endState) := by
  have all := series (code := code) (g := g) (hw := hw) (input := input) (endState := endState) T (le_refl T)
  apply Chain.pre (all.weaken (fun X h => by simpa [Cycle] using h))
  intro X start; rw [Cycle,if_pos pos]
  exact ⟨start.1,_,_,start.2,Running.init hw pos run prints⟩

end PopRAM.City

set_option autoImplicit false
namespace PopRAM.City
open Harvest Rom Release 
variable {m u v w n : ℕ} {code : List Instr} {g : Map m u v w n} {hw : 0 < w}
    {X Y Z : Town code m u v w n}

def below (k : ℕ) (h : k ≤ w) := ((List.finRange k).map (Fin.castLE h)).reverse

theorem down_one {k : ℕ} (h : k+1 ≤ w) :
    below (k+1) h = ⟨k,h⟩ :: below k (by omega : k ≤ w) := by
  unfold below
  rw [List.finRange_succ_last,List.map_append,List.map_map,List.reverse_append]; rfl

theorem bits_eq (hw : 0 < w) : Job.bits w = below (w-1) (Nat.sub_le w 1) := by
  cases w with
  | zero => omega
  | succ k =>
    have e : ((List.finRange k).map Fin.castSucc).filter (fun i => decide (i.val+1 < k+1)) =
        (List.finRange k).map Fin.castSucc := by
      apply List.filter_eq_self.mpr; intro i mem
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem; simp
    unfold Job.bits below
    rw [List.filter_reverse,List.finRange_succ_last,List.filter_append,e]
    simp only [List.filter_cons,Fin.val_last,lt_self_iff_false,decide_false,Bool.false_eq_true,ite_false,List.filter_nil,List.append_nil]
    rfl

theorem Chain.down (hw : 0 < w) (f : Fin w → List (Job u v w)) (I : ℕ → Town code m u v w n → Prop)
    (one : ∀ i : Fin w, i.val+1 < w → Chain g hw (f i) (I (i.val+1)) (I i.val)) :
    Chain g hw ((Job.bits w).flatMap f) (I (w-1)) (I 0) := by
  have loop (k : ℕ) (h : k < w) : Chain g hw ((below k h.le).flatMap f) (I k) (I 0) := by
    induction k with
    | zero => exact Chain.nil (fun _ h => h)
    | succ k ih =>
      rw [down_one,List.flatMap_cons]
      exact (one ⟨k,h.le⟩ h).seq (ih (by omega))
  rw [bits_eq hw]; exact loop _ (by omega)

theorem Chain.up {k : ℕ} (f : Fin k → List (Job u v w)) (I : ℕ → Town code m u v w n → Prop)
    (one : ∀ i, Chain g hw (f i) (I i.val) (I (i.val+1))) :
    Chain g hw ((List.finRange k).flatMap f) (I 0) (I k) := by
  have h := Chain.flat (g := g) (hw := hw) f (List.finRange k) I 0 (by
    intro j
    let i : Fin k := ⟨j.val,by simpa using j.isLt⟩
    simpa [i] using! one i)
  simpa using h

end PopRAM.City

set_option autoImplicit false
namespace PopRAM.City
open Harvest Rom Release Finset
variable {m u v w n : ℕ} {code : List Instr} {g : Map m u v w n} {hw : 0 < w}
    {X Y Z : Town code m u v w n}

variable {A : Type} [DecidableEq A]

def plant (seed : Option A) (copy : A → Bool) : Plot A → Plot A
  | .seed _ => .seed seed
  | .tree t _ => .tree t (copy t)
  | p => p

theorem plantClass (seed : Option A) (copy : A → Bool) (p : Plot A) :
    (plant seed copy p).classOf = p.classOf := by cases p <;> rfl

theorem plantOne (seed : Option A) (copy : A → Bool) (p : Plot A) (a : A) :
    (plant seed copy p).balance.count a =
      (if p.classOf = some true then (decide (seed = some a)).toNat else 0) +
      (1 + (copy a).toNat) * (decide (p.fruit = some a)).toNat := by
  cases p with
  | other | free => simp [plant,Plot.balance,Plot.fruit,Plot.classOf]
  | seed o =>
    cases seed with
    | none => simp [plant,Plot.balance,Plot.fruit,Plot.classOf]
    | some t =>
      by_cases eq : t = a
      · simp [plant,Plot.balance,Plot.fruit,Plot.classOf,eq]
      · simp [plant,Plot.balance,Plot.fruit,Plot.classOf,eq,Ne.symm eq]
  | tree t b =>
    by_cases eq : t = a
    · subst t; cases e : copy a <;> simp [plant,Plot.balance,Plot.fruit,Plot.classOf,e]
    cases e : copy t <;> simp [plant,Plot.balance,Plot.fruit,Plot.classOf,e,eq,Ne.symm eq]

def stock (p : Fin n → Plot A) (a : A) := (univ.filter fun i => (p i).fruit = some a).card

theorem stock_sum (p : Fin n → Plot A) (a : A) :
    stock p a = ∑ i, (decide ((p i).fruit = some a)).toNat := by
  simp only [stock,card_filter]; apply sum_congr rfl; intro i _; split <;> simp_all

theorem stock_count {p : Fin n → Plot A} (done : Plot.done p) (a : A) :
    stock p a = (Plot.ledger p).count a := by
  rw [stock_sum,Plot.ledger,Multiset.count_sum']
  apply sum_congr rfl; intro i _
  rw [done.stock]
  cases h : (p i).fruit with
  | none => simp
  | some t =>
    by_cases eq : t = a
    · simp [eq]
    · simp [eq,Ne.symm eq]

theorem plantCount (seed : Option A) (copy : A → Bool) (p : Fin n → Plot A) (a : A)
    (leader : Fin n) (head : ∀ i, (p i).classOf = some true ↔ i = leader) :
    (Plot.ledger (plant seed copy ∘ p)).count a =
      (decide (seed = some a)).toNat + (1 + (copy a).toNat)*stock p a := by
  simp only [Plot.ledger,Multiset.count_sum',Function.comp_apply,plantOne,head,sum_add_distrib,
    stock_sum,mul_sum]
  simp

theorem ledgerCard {p : Fin n → Plot (Token w v)} :
    (Plot.ledger p).card = (∑ i : Fin w, (Plot.ledger p).count (.inl i)) +
      ∑ j : Fin v, (Plot.ledger p).count (.inr j) := by
  rw [←Multiset.sum_count_eq_card (s := univ) (m := Plot.ledger p) (fun a _ => mem_univ a),
    Fintype.sum_sum_type]

end PopRAM.City

set_option autoImplicit false
namespace PopRAM.City
open Harvest Rom Release 
variable {m u v w n : ℕ} {code : List Instr} {g : Map m u v w n} {hw : 0 < w}
    {X Y Z : Town code m u v w n}

variable {h : Header code m u v w} {f : Rack m u v w} {j : Job u v w} {c : Packet code m u v w}
    {stockpile : Token w v → ℕ}

structure Field (g : Map m u v w n) (h : Header code m u v w) (f : Rack m u v w)
    (stockpile : Token w v → ℕ) (X : Town code m u v w n) : Prop where
  layout : Layout g h f none X
  devices : Seated f
  compact : Compact h
  power : Zeroed X
  fresh : ∀ i, mark (X i) = false
  counts : ∀ a, (Plot.ledger (plot ∘ X)).count a = stockpile a

def Grown (g : Map m u v w n) (h : Header code m u v w) (f : Rack m u v w)
    (stockpile : Token w v → ℕ) (X : Town code m u v w n) :=
  Field g h f stockpile X ∧ Plot.done (plot ∘ X)

theorem Field.grow (old : Field g h f stockpile X) (on : hires j)
    (path : Reachable (fire j) X Y) : Field g h f stockpile Y := by
  induction path with
  | refl => exact old
  | tail _ e ih =>
    obtain ⟨q,rfl⟩ := e
    have off : ¬votes j := by cases j <;> simp [hires,votes] at *
    refine ⟨ih.layout.react j q,ih.devices,ih.compact,?_,?_,?_⟩
    · intro i; change Leveling.value ((load ∘ step (fire j) _ q) i) = 0
      rw [shadow _ _ _ (calm off),Tape.rest]; exact ih.power i
    · intro i; change (mark ∘ step (fire j) _ q) i = false; rw [markReact]; exact ih.fresh i
    intro a; rw [shadow _ _ _ (crops on),Plot.stepLedger]; exact ih.counts a

theorem Sent.check (e : Sent hw .check c X Y) : Y = X ∧ Plot.done (plot ∘ X) := by
  have each (i) : Y i = X i ∧ (plot (X i)).tag ≠ .need := by
    have a := e i
    rcases atI : X i with z|⟨k,x⟩ <;> rw [atI] at a
    · change Y i = _ ∧ z.plot.tag ≠ .need
      by_cases due : z.plot.tag = .need
      · simp [update,Person.street,due] at a
      exact ⟨by simpa [update,Person.street,due] using a.symm,due⟩
    exact ⟨by simpa [update,patch,Job.alarm] using a.symm,by simp [plot,Plot.tag]⟩
  exact ⟨funext fun i => (each i).1,fun i => (each i).2⟩

theorem Field.shown (old : Field g h f stockpile X) (hw : 0 < w) (j : Job u v w)
    (cmd : Cheap c) {r : Option (Answer m u v w)} (reply : Little r) : Shown g hw j c r X :=
  ⟨_,_,_,old.layout,old.devices,old.power.mild,.small old.compact cmd reply⟩

theorem certify (h : Header code m u v w) (f : Rack m u v w) (s : Token w v → ℕ) :
    Chain g hw [.check] (Field g h f s) (Grown g h f s) := by
  apply Chain.single
  · intro X old
    have pr : prompt .check (X g.a) = .blank := by cases X g.a <;> rfl
    have cmd : command .check (X g.a) none = .blank := by cases X g.a <;> rfl
    refine ⟨none,?_,?_,?_⟩
    · constructor
      · intro i r e; cases t : X i <;> simp [t,answer] at e
      intro r e; contradiction
    · rw [pr]; exact old.shown hw _ (.inl rfl) (.inl rfl)
    intro ripe; simp only [cmd]
    refine ⟨X,?_,ripe.weather (by simp [hires]) (by simp [votes]),old.shown hw _ (.inl rfl) (.inl rfl)⟩
    intro i; have ok := ripe.ready i
    change (plot (X i)).tag ≠ .need at ok
    rcases e : X i with z|⟨k,x⟩
    · rw [e] at ok; change z.plot.tag ≠ .need at ok
      simp [update,Person.street,ok]
    simp [update,patch,Job.alarm]
  intro X c Y Z old sent path
  have a := quietPath (by simp [hires]) (by simp [votes]) path
  obtain ⟨rfl,done⟩ := sent.check; subst Z; exact ⟨old,done⟩

end PopRAM.City

set_option autoImplicit false
namespace PopRAM.City
open Harvest Rom Release 
variable {m u v w n : ℕ} {code : List Instr} {g : Map m u v w n} {hw : 0 < w}
    {X Y Z : Town code m u v w n}

variable {h h' : Header code m u v w} {f : Rack m u v w} {j : Job u v w} {c : Packet code m u v w}
    {s r : Token w v → ℕ} {seed : Option (Token w v)} {copy : Token w v → Bool}

def Crop (seed : Option (Token w v)) (copy : Token w v → Bool) (s : Token w v → ℕ) (a : Token w v) :=
  (decide (seed = some a)).toNat + (1+(copy a).toNat)*s a

def Yield (g : Map m u v w n) (h h' : Header code m u v w) (seed : Option (Token w v))
    (copy : Token w v → Bool) (j : Job u v w) (hw : 0 < w) (c : Packet code m u v w) :=
  ∀ i ∈ g.pop, ∀ z y, g.Here i h none z → z.street hw j c = some y →
    g.Here i h' none y ∧ y.plot = plant seed copy z.plot ∧ y.charge = z.charge ∧ y.marked = z.marked

theorem Sent.planted (e : Sent hw j c X Y) (old : Grown g h f s X)
    (compact : Compact h') (file : ∀ k, patch hw j c k (f k) = some (f k))
    (effect : Yield g h h' seed copy j hw c) :
    Field g h' f (Crop seed copy s) Y := by
  obtain ⟨p,done⟩ := old
  have layout : Layout g h' f none Y := by
    apply e.layout p.layout file
    intro i hi x y atI here sent
    obtain ⟨next,plotEq,_⟩ := effect _ hi _ _ here sent
    have r := p.layout.plots i; rw [atI] at r
    exact ⟨next,by rw [plotEq,plantClass]; exact r⟩
  have same (i) : plot (Y i) = plant seed copy (plot (X i)) ∧ load (Y i) = load (X i) ∧ mark (Y i) = mark (X i) := by
    cases a : g.p i with
    | some k => rw [layout.memory _ _ a,p.layout.memory _ _ a]; exact ⟨rfl,rfl,rfl⟩
    | none =>
      have on : i ∈ g.pop := by simp [Map.pop,a]
      obtain ⟨x,b,here⟩ := p.layout.citizen i on
      obtain ⟨y,step,d⟩ := e.person b
      obtain ⟨_,pr,charge,color⟩ := effect i on _ _ here step
      rw [b,d]; exact ⟨pr,congrArg some charge,color⟩
  refine ⟨layout,p.devices,compact,?_,?_,?_⟩
  · intro i; rw [(same i).2.1]; exact p.power i
  · intro i; rw [(same i).2.2]; exact p.fresh i
  intro a
  have eq : plot ∘ Y = plant seed copy ∘ (plot ∘ X) := funext fun i => (same i).1
  rw [eq,plantCount _ _ _ _ g.a (by intro i; simp [p.layout.plots,g.seed]),stock_count done,p.counts]
  rfl

def Enough (g : Map m u v w n) (s : Token w v → ℕ) :=
  n + 4*((∑ i : Fin w, s (.inl i)) + ∑ j : Fin v, s (.inr j)) ≤ 4*g.garden.card

theorem Field.weather (p : Field g h f s X) (on : hires j) (cap : Enough g s) : Weather j X := by
  have off : ¬votes j := by cases j <;> simp [hires,votes] at *
  refine ⟨fun _ => Plot.plenty ?_,fun z => (z on).elim,fun z => (off z).elim,fun _ => p.power.close⟩
  rw [p.layout.room,ledgerCard]; simp only [p.counts]; exact cap

theorem growPair (on : hires j) (cap : Enough g r)
    (advance : ∀ X c Y, Grown g h f s X → Sent hw j c X Y → Field g h' f r Y)
    (start : ∀ X, Grown g h f s X → ∃ ans, Quiz hw j (prompt j (X g.a)) ans X ∧
      Little ans ∧ Cheap (prompt j (X g.a)) ∧ Cheap (command j (X g.a) ans) ∧
      ∃ Y, Sent hw j (command j (X g.a) ans) X Y) :
    Chain g hw [j,.check] (Grown g h f s) (Grown g h' f r) := by
  suffices a : Chain g hw [j] (Grown g h f s) (Field g h' f r) from a.seq (certify h' f r)
  apply Chain.single
  · intro X p; obtain ⟨ans,q,l,b,d,Y,e⟩ := start X p
    have next := advance X _ Y p e
    exact ⟨ans,q,p.1.shown _ _ b l,fun _ => ⟨Y,e,next.weather on cap,next.shown _ _ d (.inl rfl)⟩⟩
  intro X c Y Z p e path; exact (advance X c Y p e).grow on path

end PopRAM.City

set_option autoImplicit false
namespace PopRAM.City
open Harvest Rom Release 
variable {m u v w n : ℕ} {code : List Instr} {g : Map m u v w n} {hw : 0 < w}
    {X Y Z : Town code m u v w n}

def weights (w v k : ℕ) : Token w v → ℕ
  | .inl i => if k ≤ i.val ∧ i.val+1 < w then 2^(i.val-k) else 0
  | .inr _ => 0

theorem empty (w v : ℕ) : weights w v (w-1) = fun _ => 0 := by
  funext a; rcases a with i|i
  · rw [weights,if_neg (by omega)]
  rfl

theorem doubles (i : Fin w) (lt : i.val+1 < w) :
    weights w v i.val = Crop (some (.inl i)) (fun _ => true) (weights w v (i.val+1)) := by
  funext a; rcases a with x|x
  · rcases lt_trichotomy x.val i.val with l|e|r
    · have ne : i ≠ x := Fin.ne_of_val_ne l.ne'
      simp [weights,Crop,ne,not_le.mpr l,show ¬i.val+1 ≤ x.val by omega]
    · have eq : x = i := Fin.ext e; subst x; simp [weights,Crop,lt]
    have ne : i ≠ x := Fin.ne_of_val_ne r.ne
    by_cases good : x.val+1 < w
    · simp [Crop,weights,ne,good,r.le,show i.val+1 ≤ x.val from r,
        show x.val-i.val=x.val-(i.val+1)+1 by omega,pow_succ,mul_comm]
    simp [Crop,weights,ne,good]
  simp [Crop,weights]

theorem mass (w v k : ℕ) (le : k ≤ w-1) :
    (∑ i : Fin w, weights w v k (.inl i)) + 1 = 2^(w-1-k) := by
  induction le using Nat.decreasingInduction with
  | self => simp [empty]
  | of_succ k lt ih =>
    let i : Fin w := ⟨k,by omega⟩
    have step (x : Fin w) : weights w v k (.inl x) =
        (if i = x then 1 else 0) + 2*weights w v (k+1) (.inl x) := by
      have eq := congrFun (doubles (v := v) i (by change k+1 < w; omega)) (.inl x)
      change weights w v i.val (.inl x) = (if i = x then 1 else 0) + 2*weights w v (i.val+1) (.inl x)
      rw [eq]; by_cases e : i = x <;> simp [Crop,e]
    rw [show w-1-k=w-1-(k+1)+1 by omega,pow_succ,←ih]
    simp only [step,Finset.sum_add_distrib,←Finset.mul_sum]
    simp; ring

def Room (g : Map m u v w n) := n + 4*((v+1)*2^(w-1)) ≤ 4*g.garden.card

theorem Room.seed (b : Room g) (i : Fin w) (lt : i.val+1 < w) : Enough g (weights w v i.val) := by
  have e := mass w v i.val (by omega)
  have small := Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.sub_le (w-1) i.val)
  have more : 2^(w-1) ≤ (v+1)*2^(w-1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos v)
  have zero : (∑ j : Fin v, weights w v i.val (.inr j)) = 0 := by simp [weights]
  unfold Enough; rw [zero]; unfold Room at b; omega

theorem seeding (room : Room g) (i : Fin w) (lt : i.val+1 < w) (h : Header code m u v w) (f : Rack m u v w) :
    Chain g hw [.seed i,.check] (Grown g h f (weights w v (i.val+1))) (Grown g h f (weights w v i.val)) := by
  apply growPair (j := .seed i) trivial (room.seed i lt)
  · intro X c Y old e; rw [doubles i lt]
    apply e.planted old old.1.compact (by intro k; simp [patch,Job.alarm])
    intro l hi z y here act; rw [Person.street] at act; cases act
    exact ⟨here,by simp [Person.seed,plant]; cases z.plot <;> rfl,rfl,rfl⟩
  intro X old
  have cmd : command (.seed i) (X g.a) none = .blank := by cases X g.a <;> rfl
  have pr : prompt (.seed i) (X g.a) = .blank := by cases X g.a <;> rfl
  refine ⟨none,?_,.inl rfl,.inl pr,.inl cmd,?_⟩
  · constructor
    · intro a r e; cases t : X a <;> simp [t,answer] at e
    intro r e; contradiction
  apply old.1.layout.possible
  · intro l _ z _ _; exact ⟨_,rfl⟩
  intro k; simp [patch,Job.alarm]

theorem nursery (room : Room g) (hw : 0 < w) (h : Header code m u v w) (f : Rack m u v w) :
    Chain g hw ((Job.bits w).flatMap (fun i => [.seed i,.check])) (Grown g h f (fun _ => 0)) (Grown g h f (weights w v 0)) := by
  simpa only [empty] using Chain.down hw (fun i => [.seed i,.check]) (fun k => Grown g h f (weights w v k))
    (fun i lt => seeding room i lt h f)

end PopRAM.City

set_option autoImplicit false
namespace PopRAM.City
open Harvest Rom Release 
variable {m u v w n : ℕ} {code : List Instr} {g : Map m u v w n} {hw : 0 < w}
    {X Y Z : Town code m u v w n}

variable {h : Header code m u v w} {f : Rack m u v w} {j : Fin v} {i : Fin w} {b : Bool}
    {c : Packet code m u v w} {s : Token w v → ℕ}

def clone (j : Fin v) (t : Token w v) := decide (t = .inr j)
def bonus (j : Fin v) (b : Bool) : Option (Token w v) := if b then some (.inr j) else none

theorem emitPatch (f : Rack m u v w) (hw : 0 < w) (j : Fin v) (i : Fin w)
    (b : Bool) (bit : (f (Job.output j i)).bit = b) (k : Slot m u v w) :
    patch hw (.emit j i) (.bit b : Packet code m u v w) k (f k) = some (f k) := by
  by_cases e : Job.output j i = k
  · subst k; simp [patch,Job.alarm,bit]
  simp [patch,Job.alarm,e]

theorem Layout.emission (ok : Layout g h f none X) (send : Sent hw (.emit j i) c X Y) :
    c = .bit (f (Job.output j i)).bit := by
  obtain ⟨file,pass⟩ := send.file ok
  have act := pass (Job.output j i)
  cases c <;> simp [patch,Job.alarm] at act
  rw [act.1]

theorem Layout.emitQuiz (ok : Layout g h f none X) (j : Fin v) (i : Fin w) :
    Quiz hw (.emit j i) .blank (some (.inl (f (Job.output j i)).bit)) X := by
  constructor
  · intro l r e
    rcases atI : X l with z|⟨k,y⟩ <;> simp only [atI,answer] at e
    · contradiction
    split at e
    · rename_i eq; rw [ok.locate atI,←eq] at e; exact e
    contradiction
  intro r e; obtain ⟨l,atI⟩ := ok.read (Job.output j i)
  exact ⟨l,by simpa [atI,answer] using e,by rw [atI]; exact rfl⟩

theorem emitting (h : Header code m u v w) (f : Rack m u v w) (j : Fin v) (i : Fin w) (b : Bool)
    (bit : (f (Job.output j i)).bit = b) (cap : Enough g (Crop (bonus j b) (clone j) s)) :
    Chain g hw [.emit j i,.check] (Grown g h f s)
      (Grown g (boot code m u v w) f (Crop (bonus j b) (clone j) s)) := by
  apply growPair (j := .emit j i) trivial cap
  · intro X c Y old e
    have eq := old.1.layout.emission e; rw [bit] at eq; subst c
    apply e.planted old ⟨0,rfl⟩ (emitPatch f hw j i b bit)
    intro l hi x y here act; rw [Person.street] at act; cases act
    obtain ⟨lab,lead,_,vote⟩ := here
    refine ⟨⟨lab,lead,?_,vote⟩,?_,rfl,rfl⟩
    · simp [Map.control,Person.emit]
    simp [Person.emit,plant,bonus,clone]; cases x.plot <;> rfl
  intro X old
  obtain ⟨z,atA,_,_,_⟩ := old.1.layout.boss
  have q := old.1.layout.emitQuiz (hw := hw) j i; rw [bit] at q
  simp only [atA,prompt]
  refine ⟨some (.inl b),q,.inr ⟨b,rfl⟩,.inl rfl,.inr (.inl ⟨b,rfl⟩),?_⟩
  apply old.1.layout.possible
  · intro l _ z _ _; exact ⟨z.emit j b,rfl⟩
  exact fun k => ⟨_,emitPatch f hw j i b bit k⟩

end PopRAM.City

set_option autoImplicit false
namespace PopRAM.City
open Harvest Rom Release Finset
variable {m u v w n : ℕ} {code : List Instr} {g : Map m u v w n} {hw : 0 < w}
    {X Y Z : Town code m u v w n}

def row (w : ℕ) (out : Fin v → ℕ) (n : ℕ) : Token w v → ℕ
  | .inl _ => 0
  | .inr j => if j.val < n then out j else 0

def digits (w : ℕ) (out : Fin v → ℕ) (j : Fin v) (k : ℕ) : Token w v → ℕ
  | .inl _ => 0
  | .inr x => if x = j then out j / 2^k else row w out j.val (.inr x)

variable {out : Fin v → ℕ} {f : Rack m u v w}

theorem rowStart (small : ∀ j, out j < 2^(w-1)) (j : Fin v) :
    digits w out j (w-1) = row w out j.val := by
  funext a; rcases a with x|x
  · rfl
  by_cases e : x = j
  · subst x; simp [digits,row,countStart (small j)]
  simp [digits,e]

theorem rowEnd (out : Fin v → ℕ) (j : Fin v) : digits w out j 0 = row w out (j.val+1) := by
  funext a; rcases a with x|x
  · rfl
  by_cases e : x = j
  · subst x; simp [digits,row]
  have diff : x.val ≠ j.val := mt Fin.ext e
  simp [digits,e,row,show x.val < j.val+1 ↔ x.val < j.val by omega]

theorem rowStep (out : Fin v → ℕ) (j : Fin v) (k : ℕ) :
    digits w out j k = Crop (bonus j ((out j).testBit k)) (clone j) (digits w out j (k+1)) := by
  funext a; rcases a with x|x
  · cases e : (out j).testBit k <;> simp [digits,Crop,bonus,clone,e]
  by_cases same : x = j
  · subst x; have eq := twice (out j) k
    cases e : (out j).testBit k <;> simp [digits,Crop,bonus,clone,e] at eq ⊢ <;> omega
  cases e : (out j).testBit k <;> simp [digits,Crop,bonus,clone,e,same,Ne.symm same]

theorem Room.rowCap (room : Room g) (small : ∀ j, out j < 2^(w-1)) (j : Fin v) (k : ℕ) :
    Enough g (digits w out j k) := by
  have lim (x : Fin v) : digits w out j k (.inr x) ≤ 2^(w-1) := by
    simp only [digits,row]; split
    · exact (Nat.div_le_self ..).trans (small j).le
    split
    · exact (small x).le
    exact Nat.zero_le _
  have bound : (∑ x : Fin v, digits w out j k (.inr x)) ≤ ∑ _ : Fin v, 2^(w-1) := Finset.sum_le_sum (fun x _ => lim x)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at bound
  have zero : (∑ i : Fin w, digits w out j k (.inl i)) = 0 := by simp [digits]
  unfold Enough; rw [zero,zero_add]
  exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4
    (bound.trans (Nat.mul_le_mul_right _ (Nat.le_succ v)))) _) room

def Sheets (g : Map m u v w n) (code : List Instr) (f : Rack m u v w)
    (s : Token w v → ℕ) (X : Town code m u v w n) := ∃ h, Grown g h f s X

theorem line (room : Room g) (small : ∀ j, out j < 2^(w-1)) (hw : 0 < w)
    (bits : ∀ j i, (f (Job.output j i)).bit = (out j).testBit i.val) (j : Fin v) :
    Chain g hw ((Job.bits w).flatMap fun i => [.emit j i,.check])
      (Sheets g code f (row w out j.val)) (Sheets g code f (row w out (j.val+1))) := by
  rw [←rowStart small,←rowEnd]
  apply Chain.down hw _ (fun k => Sheets g code f (digits w out j k))
  intro i lt X start; obtain ⟨h,s⟩ := start
  have cap := room.rowCap small j i.val; rw [rowStep] at cap
  have chain := emitting (g := g) (hw := hw) h f j i _ (bits j i) cap
  apply (chain.weaken (S := Sheets g code f (digits w out j i.val)) ?_) X s
  intro Z e; rw [rowStep]; exact ⟨_,e⟩

end PopRAM.City

set_option autoImplicit false
namespace PopRAM.City
open Harvest Rom Release Finset
variable {m u v w n : ℕ} {code : List Instr} {g : Map m u v w n} {hw : 0 < w}
    {X Y Z : Town code m u v w n}

variable {f : Rack m u v w} {s : Token w v → ℕ} {c : Packet code m u v w}
    {out : Fin v → ℕ} {h : Header code m u v w}

theorem halt (old : Grown g h f s X) (send : Sent hw .stop c X Y) :
    Grown g (boot code m u v w) f s Y := by
  obtain ⟨p,done⟩ := old
  have eq : Layout g (boot code m u v w) f none Y := by
    apply send.layout p.layout (by intro k; simp [patch,Job.alarm])
    intro i hi z r a here act
    have label := p.layout.plots i; rw [a] at label
    rw [Person.street] at act; cases act
    exact ⟨⟨here.1,here.2.1,by simp [Map.control],here.2.2.2⟩,label⟩
  have same (i) : plot (Y i) = plot (X i) ∧ load (Y i) = load (X i) ∧ mark (Y i) = mark (X i) := by
    cases d : g.p i with
    | some j => rw [eq.memory _ _ d,p.layout.memory _ _ d]; exact ⟨rfl,rfl,rfl⟩
    | none =>
      obtain ⟨z,hz,_⟩ := p.layout.citizen i (by simp [Map.pop,d])
      obtain ⟨r,act,a⟩ := send.person hz; rw [Person.street] at act; cases act
      rw [hz,a]; exact ⟨rfl,rfl,rfl⟩
  have plots : plot ∘ Y = plot ∘ X := funext fun i => (same i).1
  refine ⟨⟨eq,p.devices,⟨0,rfl⟩,?_,?_,by rw [plots]; exact p.counts⟩,by rw [plots]; exact done⟩
  · intro i; rw [(same i).2.1]; exact p.power i
  intro i; rw [(same i).2.2]; exact p.fresh i

theorem lastReady (old : Sheets g code f s X) : Possible g hw .stop X := by
  obtain ⟨h,p⟩ := old
  have pr : prompt .stop (X g.a) = .blank := by cases X g.a <;> rfl
  have cmd : command .stop (X g.a) none = .blank := by cases X g.a <;> rfl
  refine ⟨none,?_,p.1.shown _ _ (.inl pr) (.inl rfl),?_⟩
  · constructor
    · intro i r e; cases t : X i <;> simp [t,answer] at e
    intro r e; contradiction
  intro _; simp only [cmd]
  have available : ∃ Y, Sent hw .stop .blank X Y := by
    apply p.1.layout.possible
    · intro i _ z _ _; exact ⟨_,rfl⟩
    intro k; simp [patch,Job.alarm]
  obtain ⟨Y,e⟩ := available
  have grown := halt p e
  have ripe : Ripe Y := ⟨grown.2,grown.1.power.close⟩
  exact ⟨Y,e,ripe.weather (by simp [hires]) (by simp [votes]),grown.1.shown _ _ (.inl rfl) (.inl rfl)⟩

theorem endJob (s : Token w v → ℕ) (f : Rack m u v w) :
    Chain g hw [.stop] (Sheets g code f s) (Sheets g code f s) := by
  apply Chain.single (fun _ => lastReady)
  rintro X c Y Z ⟨h,old⟩ e path
  have eq := quietPath (by simp [hires]) (by simp [votes]) path; subst Z
  exact ⟨_,halt old e⟩

theorem reported (endJob : Sheets g code f (row w out v) X) (j : Fin v) :
    (univ.filter fun i => report (X i) = some j).card = out j := by
  obtain ⟨h,p,done⟩ := endJob
  have eq : (univ.filter fun i => report (X i) = some j).card = stock (plot ∘ X) (.inr j) := by
    unfold stock; apply congrArg Finset.card; apply Finset.ext; intro i
    rw [Finset.mem_filter,Finset.mem_filter]; simp only [Function.comp_apply,report]
    rcases e : (plot (X i)).fruit with _|x
    · simp
    cases x <;> simp
  rw [eq,stock_count done,p.counts]; simp [row]

end PopRAM.City

set_option autoImplicit false
namespace PopRAM.City
open Harvest Rom Release 
variable {m u v w n : ℕ} {code : List Instr} {g : Map m u v w n} {hw : 0 < w}
    {X Y Z : Town code m u v w n}

variable {P : PProgram} {input : Fin (P.TR w) → ℕ} {endState : MState w}

def roll (u v w : ℕ) : List (Job u v w) :=
  (List.finRange v).flatMap (fun x => (Job.bits w).flatMap (fun i => [.emit x i,.check]))

theorem rollAll {out : Fin v → ℕ} {f : Rack m u v w} (room : Room g) (small : ∀ j, out j < 2^(w-1)) (hw : 0 < w)
    (bits : ∀ j i, (f (Job.output j i)).bit = (out j).testBit i.val) :
    Chain g hw (roll u v w ++ [.stop]) (Sheets g code f (fun _ => 0)) (Sheets g code f (row w out v)) := by
  have eq : row w out 0 = fun _ => 0 := by funext a; cases a <;> simp [row]
  rw [←eq]; apply Chain.seq _ (endJob _ _)
  exact Chain.up _ (fun k => Sheets g code f (row w out k)) (line room small hw bits)

theorem outputRange (done : Slow.Complete P w input endState) (valid : Slow.CPU.Valid input endState)
    (j : Fin (P.TP w)) : P.out w input j < 2^(w-1) := by
  have lt : j.val < endState.output.length := by rw [valid.output,done.prints]; exact j.isLt
  have cap := done.range (endState.output.getD j.val 0) (by simp [List.getD,lt])
  rw [done.out]
  have cast : ((2^(w-1) : ℕ) : ℤ) = 2^(w-1) := by push_cast; rfl
  omega

theorem output {g : Map (P.rho w) (P.TR w) (P.TP w) w n} (room : Room g) (hw : 0 < w)
    (done : Slow.Complete P w input endState) :
    Chain g hw (roll (P.TR w) (P.TP w) w ++ [.stop])
      (Printed (code := P.code w) g input endState)
      (Sheets g (P.code w) (image (P.rho w) (P.TP w) input endState) (row w (P.out w input) (P.TP w))) := by
  rintro X ⟨clean,valid,h,compact,layout⟩
  have bits (j : Fin (P.TP w)) (i : Fin w) :
      (image (P.rho w) (P.TP w) input endState (Job.output j i)).bit = (P.out w input j).testBit i.val := by
    unfold Job.output; rw [outputBit done valid]; rfl
  apply rollAll room (outputRange done valid) hw bits X
  refine ⟨h,⟨layout,seats _ _ _ _,compact,clean.flat,clean.fresh,?_⟩,clean.clean.done⟩
  intro a; have eq := clean.clean; unfold Sterile at eq; simp [Plot.ledger,eq]

end PopRAM.City

set_option autoImplicit false
namespace PopRAM.City
open Harvest Rom Release 
variable {m u v w n : ℕ} {code : List Instr} {g : Map m u v w n} {hw : 0 < w}
    {X Y Z : Town code m u v w n}

variable (m v w : ℕ) (input : Fin u → ℕ)

def page (a b : ℕ) : Rack m u v w
  | .inl (.inl (.inr (.inl x),i)) =>
      .cell (.inl (.inr (.inl x),i)) (if x.val < a ∨ x.val = a ∧ b ≤ i.val then
        (input x).testBit i.val else false)
  | d => blank m u v w d

theorem seatedPage (a b : ℕ) : Seated (page m v w input a b) := by
  have ok : Seated (blank m u v w) := seats _ _ _ _
  intro d; rcases d with (⟨x,i⟩|k)|d
  · rcases x with l|l|l
    · exact ok _
    · rfl
    exact ok _
  · exact ok _
  exact ok _

theorem pageZero : page m v w input 0 w = blank m u v w := by
  funext d
  rcases d with (⟨x,i⟩|k)|d
  · rcases x with l|l|l <;> try rfl
    simp [page,blank,image,Slow.Layout.memory,Slow.CPU.mirror,not_le.mpr i.isLt]
  · rfl
  rfl

theorem pageDone : page m v w input u w = image m v input (MState.init (List.ofFn input)) := by
  funext d
  rcases d with (⟨x,i⟩|k)|d
  · rcases x with l|l|l <;> try rfl
    simp only [page,image,Slow.Layout.memory,Slow.CPU.mirror,BitVec.getLsbD_ofNat]
    simp [i.isLt,l.isLt]
  · rfl
  cases d <;> rfl

theorem pageFull (x : Fin u) : page m v w input x.val 0 = page m v w input (x.val+1) w := by
  funext d
  rcases d with (⟨z,i⟩|k)|d
  · rcases z with l|l|l <;> try rfl
    simp [page,not_le.mpr i.isLt,show l.val < x.val+1 ↔ l.val < x.val ∨ l.val = x.val by omega]
  · rfl
  rfl

theorem pageFirst (x : Fin u) (small : input x < 2^(w-1)) :
    page m v w input x.val (w-1) = page m v w input x.val w := by
  funext d
  rcases d with (⟨z,i⟩|k)|d
  · rcases z with l|l|l <;> try rfl
    by_cases eq : l = x
    · subst l; by_cases gt : w-1 ≤ i.val
      · have off : (input x).testBit i.val = false := by
          have lt := small.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) gt)
          have h := Nat.toNat_testBit (input x) i.val
          rw [Nat.div_eq_of_lt lt] at h
          cases e : (input x).testBit i.val <;> simp [e] at h ⊢
        simp [page,off]
      simp [page,gt,not_le.mpr i.isLt]
    simp [page,show l.val ≠ x.val from mt Fin.ext eq]
  · rfl
  rfl

theorem pagePatch (hw : 0 < w) (x : Fin u) (i : Fin w) (d : Slot m u v w) :
    patch hw (.write x i) (.bit ((input x).testBit i.val) : Packet code m u v w) d
      (page m v w input x.val (i.val+1) d) = some (page m v w input x.val i.val d) := by
  by_cases eq : Job.source x i = d
  · subst d; simp [patch,Job.alarm,Job.source,page]
  rw [patch,if_neg (show ¬Job.alarm d (.write x i) from eq)]
  rcases d with (⟨z,k⟩|l)|d
  · rcases z with r|r|r <;> try rfl
    by_cases same : r = x
    · subst r
      have ne : i.val ≠ k.val := by intro e; apply eq; rw [Fin.ext e]; rfl
      simp [page,show i.val+1 ≤ k.val ↔ i.val ≤ k.val by omega]
    simp [page,show r.val ≠ x.val from mt Fin.ext same]
  · rfl
  rfl

end PopRAM.City

set_option autoImplicit false
namespace PopRAM.City
open Harvest Rom Release Finset
variable {m u v w n : ℕ} {code : List Instr} {g : Map m u v w n} {hw : 0 < w}
    {X Y Z : Town code m u v w n}

def marked (X : Town code m u v w n) := univ.filter fun l => mark (X l) = true

def group (X : Town code m u v w n) (i : Fin w) := univ.filter fun l => (plot (X l)).fruit = some (.inl i)

def voters (X : Town code m u v w n) (i : Fin w) := marked X ∪ group X i

structure Pattern (X : Town code m u v w n) (r k : ℕ) : Prop where
  complete : Plot.done (plot ∘ X)
  ledger : ∀ a, (Plot.ledger (plot ∘ X)).count a = weights w v 0 a
  coins : ∀ i : Fin w, i.val+1 < w → (group X i).card = 2^i.val
  cutoff : ∀ i : Fin w, i.val < k → Disjoint (marked X) (group X i)
  markedSize : (marked X).card = if k = 0 then 0 else high r k

variable {r k : ℕ} {i : Fin w}

theorem Pattern.amount (ok : Pattern X r (i.val+1)) (lt : i.val+1 < w) :
    (voters X i).card = high r (i.val+1)+2^i.val := by
  rw [voters,card_union_of_disjoint (ok.cutoff _ (Nat.lt_succ_self _)),ok.markedSize,ok.coins i lt,if_neg (by omega)]

theorem Pattern.same (ok : Pattern X r k) (plots : plot ∘ Y = plot ∘ X) (marks : mark ∘ Y = mark ∘ X) : Pattern Y r k := by
  have a : marked Y = marked X := by ext l; simp [marked,show mark (Y l) = mark (X l) from congrFun marks l]
  have b : group Y = group X := by
    funext i; ext l; simp [group,show plot (Y l) = plot (X l) from congrFun plots l]
  exact ⟨by rw [plots]; exact ok.complete,by rw [plots]; exact ok.ledger,by rw [b]; exact ok.coins,by rw [a,b]; exact ok.cutoff,
    by rw [a]; exact ok.markedSize⟩

theorem Pattern.advance (ok : Pattern X r (i.val+1)) (lt : i.val+1 < w) (plots : plot ∘ Y = plot ∘ X)
    (marks : marked Y = if i.val = 0 then ∅ else if r.testBit i.val then voters X i else marked X) :
    Pattern Y r i.val := by
  have b : group Y = group X := by
    funext j; ext l; simp [group,show plot (Y l) = plot (X l) from congrFun plots l]
  refine ⟨by rw [plots]; exact ok.complete,by rw [plots]; exact ok.ledger,by rw [b]; exact ok.coins,?_,?_⟩
  · intro j low; rw [marks,b,if_neg (by omega)]
    have dis := ok.cutoff j (by omega)
    split
    · apply disjoint_union_left.mpr; refine ⟨dis,?_⟩
      apply disjoint_left.mpr; intro l a c
      have eq := (mem_filter.mp a).2.symm.trans (mem_filter.mp c).2
      have := Sum.inl.inj (Option.some.inj eq); subst j; omega
    exact dis
  rw [marks]; by_cases z : i.val = 0
  · simp [z]
  rw [if_neg z,if_neg z,Harvest.split r i.val]
  cases d : r.testBit i.val <;> simp [ok.amount lt,ok.markedSize]

theorem Pattern.fresh (ok : Pattern X r 0) (i) : mark (X i) = false := by
  have eq : marked X = ∅ := card_eq_zero.mp (by simp [ok.markedSize])
  cases m : mark (X i) with
  | false => rfl
  | true => have a : i ∈ marked X := mem_filter.mpr ⟨mem_univ _,m⟩; simp [eq] at a

theorem Field.pattern {h : Header code m u v w} {f : Rack m u v w} (old : Field g h f (weights w v 0) X)
    (done : Plot.done (plot ∘ X)) (small : r < 2^(w-1)) : Pattern X r (w-1) := by
  have a : marked X = ∅ := by ext l; simp [marked,old.fresh]
  refine ⟨done,old.counts,?_,by simp [a],by simp [a,top small]⟩
  intro i lt; change stock (plot ∘ X) (.inl i) = _
  rw [stock_count done,old.counts]; simp [weights,lt]

end PopRAM.City

set_option autoImplicit false
namespace PopRAM.City
open Harvest Rom Release 
variable {m u v w n : ℕ} {code : List Instr} {g : Map m u v w n} {hw : 0 < w}
    {X Y Z : Town code m u v w n}

structure Counting (g : Map m u v w n) (f : Rack m u v w) (r : ℕ) (i : Fin w) (j : ℕ) (X : Town code m u v w n) : Prop where
  marks : Pattern X r (i.val+1)
  seated : Seated f
  active : ∃ st, Layout g (boot code m u v w) f st X ∧
    Weigh (score r (high r (i.val+1)+2^i.val)) j (load ∘ X) st

variable {r l : ℕ} {i : Fin w} {j : Job u v w} {f : Rack m u v w}

theorem Counting.react (p : Counting g f r i l X) (on : votes j) (path : Reachable (fire j) X Y) :
    Counting g f r i l Y := by
  have off : ¬hires j := by cases j <;> simp [votes,hires] at *
  induction path with
  | refl => exact p
  | tail _ e ih =>
    obtain ⟨q,rfl⟩ := e
    obtain ⟨m,s,st,lay,a⟩ := ih
    exact ⟨m.same (by rw [shadow _ _ _ (bare off),Tape.rest]) (markReact ..),s,st,
      lay.react j q,by rw [shadow _ _ _ (currents on)]; exact a.step _⟩

theorem Counting.shown (p : Counting g f r i l X) (hw : 0 < w) (j : Job u v w)
    {c : Packet code m u v w} (cheap : Cheap c) : Shown g hw j c none X := by
  obtain ⟨_,s,st,lay,a⟩ := p
  exact ⟨_,_,_,lay,s,a.fit.small,.small ⟨0,rfl⟩ cheap (.inl rfl)⟩

theorem Counting.weather (p : Counting g f r i l X) (on : votes j) : Weather j X := by
  have off : ¬hires j := by cases j <;> simp [votes,hires] at *
  obtain ⟨marks,s,st,lay,a⟩ := p
  exact ⟨fun h => (off h).elim,fun _ => marks.complete,fun _ => a.fit,fun h => (h on).elim⟩

theorem noQuestion (X : Town code m u v w n) (hw : 0 < w) (a : Fin n)
    (j : Job u v w) (stop : (∀ t, j ≠ .instruction t) ∧ ∀ x i, j ≠ .emit x i) :
    Quiz hw j (prompt j (X a)) none X ∧ Cheap (prompt j (X a)) := by
  rcases stop with ⟨l,r⟩
  constructor
  · constructor
    · intro i b h; cases j <;> first | exact (l _ rfl).elim | exact (r _ _ rfl).elim | (cases atI : X i <;> simp [atI,answer] at h)
    intro b h; contradiction
  left; cases j <;> first | exact (l _ rfl).elim | cases X a <;> rfl

end PopRAM.City

set_option autoImplicit false
namespace PopRAM.City
open Harvest Rom Release 
variable {m u v w n : ℕ} {code : List Instr} {g : Map m u v w n} {hw : 0 < w}
    {X Y Z : Town code m u v w n}

variable {j : Job u v w} {f : Rack m u v w} {st s : Option Bool} {c : Packet code m u v w}
    {r k : ℕ}

theorem Sent.shift (e : Sent hw j c X Y) (old : Layout g (boot code m u v w) f st X)
    (marks : Pattern X r k) (off : ∀ d : Slot m u v w, ¬Job.alarm d j) (loads : Fin n → Leveling.Load)
    (skip : ∀ i, i ∉ g.pop → loads i = none)
    (act : ∀ i ∈ g.pop, ∀ z y, X i = .inl z → g.Here i (boot code m u v w) st z → z.street hw j c = some y →
      g.Here i (boot code m u v w) s y ∧ y.plot = z.plot ∧ y.marked = z.marked ∧ some y.charge = loads i) :
    Layout g (boot code m u v w) f s Y ∧ Pattern Y r k ∧ load ∘ Y = loads := by
  have next : Layout g (boot code m u v w) f s Y := by
    apply e.layout old (by intro d; simp [patch,off])
    intro i hi z y atI here action
    obtain ⟨valid,eq,_⟩ := act i hi z y atI here action
    have p := old.plots i; rw [atI] at p; exact ⟨valid,by rw [eq]; exact p⟩
  have all (i) : plot (Y i) = plot (X i) ∧ mark (Y i) = mark (X i) ∧ load (Y i) = loads i := by
    cases h : g.p i with
    | none =>
      have mem : i ∈ g.pop := by simp [Map.pop,h]
      obtain ⟨z,atI,here⟩ := old.citizen i mem
      obtain ⟨y,a,b⟩ := e.person atI
      obtain ⟨_,p,l,v⟩ := act i mem z y atI here a
      rw [b,atI]; exact ⟨p,l,v⟩
    | some d =>
      rw [old.memory i d h,next.memory i d h,skip i (by simp [Map.pop,h])]
      exact ⟨rfl,rfl,rfl⟩
  exact ⟨next,marks.same (funext fun i => (all i).1) (funext fun i => (all i).2.1),
    funext fun i => (all i).2.2⟩

theorem Layout.off {h : Header code m u v w} (old : Layout g h f st X)
    {i} (away : i ∉ g.pop) : load (X i) = none ∧ mark (X i) = false ∧ (plot (X i)).fruit = none := by
  cases e : g.p i with
  | none => simp [Map.pop,e] at away
  | some d => rw [old.memory _ _ e]; exact ⟨rfl,rfl,rfl⟩

end PopRAM.City

set_option autoImplicit false
namespace PopRAM.City
open Harvest Rom Release Finset
variable {m u v w n : ℕ} {code : List Instr} {g : Map m u v w n} {hw : 0 < w}
    {X Y Z : Town code m u v w n}

variable {i : Fin w} {x : Fin u} {f : Rack m u v w} {r : ℕ}

def labels (g : Map m u v w n) (x : Fin u) := univ.filter fun l => g.lab l = some x

structure Column (g : Map m u v w n) (f : Rack m u v w) (r k : ℕ) (X : Town code m u v w n) : Prop where
  layout : Layout g (boot code m u v w) f none X
  seats : Seated f
  flat : Zeroed X
  marks : Pattern X r k

theorem Column.weigh (p : Column g f r (i.val+1) X) (size : (labels g x).card = r)
    (wide : n ≤ 2*g.pop.card) (lt : i.val+1 < w) {c} (send : Sent hw (.compare x i) c X Y) :
    Counting g f r i 0 Y := by
  have inside : voters X i ⊆ g.pop := by
    intro a h; by_contra away
    obtain ⟨_,m,v⟩ := p.layout.off away
    simp [voters,marked,group,m,v] at h
  have lab : labels g x ⊆ g.pop := fun a h => g.labelled a (mem_filter.mp h).2
  have scale := initial g.a g.pop _ _ g.leader lab inside wide
  rw [size,p.marks.amount lt] at scale
  let loads := startLoad g.a g.pop (labels g x) (voters X i)
  have act (a) (ha : a ∈ g.pop) (z y : Person code m u v w) (atA : X a = .inl z)
      (here : g.Here a (boot code m u v w) none z) (run : z.street hw (.compare x i) c = some y) :
      g.Here a (boot code m u v w) none y ∧ y.plot = z.plot ∧ y.marked = z.marked ∧ some y.charge = loads a := by
    rw [Person.street] at run; cases run
    obtain ⟨label,leader,ctrl,_⟩ := here
    refine ⟨⟨label,leader,ctrl,rfl⟩,rfl,rfl,?_⟩
    simp only [loads,startLoad,labels,voters,marked,group,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,atA]
    simp [ha,mark,plot,Person.compare,Person.included,label,leader]
  obtain ⟨valid,marks,e⟩ := send.shift p.layout p.marks (by simp [Job.alarm]) loads
    (by intro a off; simp [loads,startLoad,off]) act
  exact ⟨marks,p.seats,none,valid,by rw [e]; exact scale⟩

theorem comparing (size : (labels g x).card = r) (wide : n ≤ 2*g.pop.card) (lt : i.val+1 < w) :
    Chain g hw [.compare x i] (Column (code := code) g f r (i.val+1)) (Counting g f r i 0) := by
  apply Chain.single
  · intro X p
    obtain ⟨q,cheap⟩ := noQuestion X hw g.a (.compare x i) (by simp)
    refine ⟨none,q,⟨_,_,_,p.layout,p.seats,p.flat.mild,.small ⟨0,rfl⟩ cheap (.inl rfl)⟩,?_⟩
    intro _
    have cmd : command (.compare x i) (X g.a) none = .blank := by cases X g.a <;> rfl
    simp only [cmd]
    have possible : ∃ Y, Sent hw (.compare x i) .blank X Y := by
      apply p.layout.possible
      · intro a ha z _ _; exact ⟨_,rfl⟩
      intro d; simp [patch,Job.alarm]
    obtain ⟨Y,e⟩ := possible
    have after := p.weigh size wide lt e
    exact ⟨Y,e,after.weather trivial,after.shown hw _ (.inl rfl)⟩
  intro X c Y Z p e path; exact (p.weigh size wide lt e).react (j := .compare x i) trivial path

end PopRAM.City

set_option autoImplicit false
namespace PopRAM.City
open Harvest Rom Release 
variable {m u v w n : ℕ} {code : List Instr} {g : Map m u v w n} {hw : 0 < w}
    {X Y Z : Town code m u v w n}

variable {i : Fin w} {f : Rack m u v w} {r j : ℕ} {st s : Option Bool} {c : Packet code m u v w}

theorem Layout.decision (old : Layout g (boot code m u v w) f st X) (e : Sent hw .vote c X Y) :
    ∃ s, c = .decision s ∧ ∀ l, Permit st s (load (X l)) := by
  obtain ⟨z,atA,_,_,status⟩ := old.boss
  obtain ⟨y,act,_⟩ := e.person atA
  cases c <;> simp only [Person.street] at act <;> try contradiction
  rename_i s
  have test : Permit st s (some z.charge) := by
    rw [←status]; split at act
    · assumption
    contradiction
  refine ⟨s,rfl,?_⟩
  intro l; by_cases active : l ∈ g.pop
  · obtain ⟨x,a,_,_,_,v⟩ := old.citizen l active
    obtain ⟨b,step,_⟩ := e.person a; rw [a,load,←v]; rw [Person.street] at step; split at step
    · assumption
    contradiction
  rw [(old.off active).1]; cases st
  · trivial
  exact test

theorem Counting.decision (p : Counting g f r i j X) (hn : 2 ≤ n) (e : Sent hw .vote c X Y) :
    Counting g f r i (j+1) Y := by
  obtain ⟨pattern,seat,st,layout,scale⟩ := p
  obtain ⟨s,rfl,accept⟩ := layout.decision e
  have action (l) (_ : l ∈ g.pop) (z y : Person code m u v w) (atL : X l = .inl z)
      (here : g.Here l (boot code m u v w) st z) (run : z.street hw .vote (.decision s) = some y) :
      g.Here l (boot code m u v w) s y ∧ y.plot = z.plot ∧ y.marked = z.marked ∧
        some y.charge = (next s ∘ (load ∘ X)) l := by
    rw [Person.street] at run; split at run
    · cases run; simp only [Function.comp_apply,atL]
      exact ⟨⟨here.1,here.2.1,here.2.2.1,rfl⟩,trivial,trivial,by cases s <;> rfl⟩
    contradiction
  obtain ⟨new,other,eq⟩ := e.shift layout pattern (by simp [Job.alarm]) (next s ∘ (load ∘ X))
    (by intro l off; simp only [Function.comp_apply,(layout.off off).1]; cases s <;> rfl) action
  exact ⟨other,seat,s,new,by rw [eq]; exact tally scale hn s accept⟩

theorem Layout.agree (old : Layout g (boot code m u v w) f st X) (hw : 0 < w) (ripe : Ripe X) :
    ∃ Y, Sent hw .vote (command .vote (X g.a) none) X Y := by
  obtain ⟨z,atA,_,_,status⟩ := old.boss
  have lead : (load ∘ X) g.a = some z.charge := by rw [Function.comp_apply,atA]; rfl
  have can := consent ripe.close lead st
  rw [atA,command,status]
  apply old.possible
  · intro l _ a atL here; have ok := can l
    rw [lead,Function.comp_apply,atL,load] at ok
    rw [Person.street,here.2.2.2,if_pos ok]; exact ⟨_,rfl⟩
  intro d; simp [patch,Job.alarm]

end PopRAM.City

set_option autoImplicit false
namespace PopRAM.City
open Harvest Rom Release 
variable {m u v w n : ℕ} {code : List Instr} {g : Map m u v w n} {hw : 0 < w}
    {X Y Z : Town code m u v w n}

variable {i : Fin w} {f : Rack m u v w} {r j : ℕ}

theorem voting (hn : 2 ≤ n) : Chain g hw [.vote] (Counting (code := code) g f r i j) (Counting g f r i (j+1)) := by
  apply Chain.single
  · intro X p
    obtain ⟨q,cheap⟩ := noQuestion X hw g.a .vote (by simp)
    refine ⟨none,q,p.shown hw _ cheap,?_⟩
    intro ripe
    obtain ⟨st,layout,_⟩ := p.active
    obtain ⟨Y,e⟩ := layout.agree hw ripe
    have after := p.decision hn e
    have small : Cheap (command .vote (X g.a) none) := by
      cases X g.a
      · exact .inr (.inr ⟨_,rfl⟩)
      exact .inl rfl
    exact ⟨Y,e,after.weather trivial,after.shown hw _ small⟩
  intro X c Y Z p e path; exact (p.decision hn e).react (j := .vote) trivial path

theorem countAll (hn : 2 ≤ n) (k : ℕ) : Chain g hw (List.replicate k .vote)
    (Counting (code := code) g f r i 0) (Counting g f r i k) := by
  induction k with
  | zero => exact Chain.nil (fun _ h => h)
  | succ k ih => rw [List.replicate_succ']; exact ih.seq (voting hn)

theorem Counting.chosen (p : Counting g f r i (3*w+6) X) (bound : n < 2^(3*w)) :
    Layout g (boot code m u v w) f (some (r.testBit i.val)) X := by
  obtain ⟨st,layout,scale⟩ := p.active
  obtain ⟨s,rfl,_⟩ := scale.finish (different _ _) bound
  have eq : s = r.testBit i.val := by
    apply Bool.eq_iff_iff.mpr; exact (result scale).trans (decideBit ..).symm
  rw [←eq]; exact layout

theorem Layout.verifyBit {b : Bool} {x : Fin u} {c} (ok : Layout g (boot code m u v w) f (some b) X)
    (sent : Sent hw (.write x i) c X Y) : c = .bit b := by
  obtain ⟨z,a,_,_,vote⟩ := ok.boss
  obtain ⟨y,e,_⟩ := sent.person a
  cases c <;> simp only [Person.street,vote] at e <;> try contradiction
  split at e
  · rename_i eq; cases eq; rfl
  contradiction

end PopRAM.City

set_option autoImplicit false
namespace PopRAM.City
open Harvest Rom Release Finset
variable {m u v w n : ℕ} {code : List Instr} {g : Map m u v w n} {hw : 0 < w}
    {X Y Z : Town code m u v w n}

variable {i : Fin w} {x : Fin u} {input : Fin u → ℕ}

theorem save (p : Counting g (page m v w input x.val (i.val+1)) (input x) i (3*w+6) X)
    (bound : n < 2^(3*w)) (lt : i.val+1 < w) {c} (sent : Sent hw (.write x i) c X Y) :
    Column g (page m v w input x.val i.val) (input x) i.val Y := by
  have old := p.chosen bound
  have eq := old.verifyBit sent; subst c
  have layout : Layout g (boot code m u v w) (page m v w input x.val i.val) none Y := by
    apply sent.layout old (pagePatch m v w input hw x i)
    intro l hl z y atL here step
    have zone := old.plots l; rw [atL] at zone
    simp [Person.street,here.2.2.2] at step; subst y
    exact ⟨⟨here.1,here.2.1,here.2.2.1,rfl⟩,zone⟩
  have each (l) : plot (Y l) = plot (X l) ∧ Leveling.value (load (Y l)) = 0 ∧
      mark (Y l) = (if i.val = 0 then false else mark (X l) ||
        ((input x).testBit i.val && decide ((plot (X l)).fruit = some (.inl i)))) := by
    cases h : g.p l with
    | none =>
      obtain ⟨z,atL,_,_,_,vote⟩ := old.citizen l (by simp [Map.pop,h])
      obtain ⟨y,e,a⟩ := sent.person atL
      simp [Person.street,vote] at e; subst y; rw [atL,a]
      exact ⟨rfl,rfl,rfl⟩
    | some d =>
      rw [layout.memory _ _ h,old.memory _ _ h]
      exact ⟨rfl,rfl,by simp [mark,plot,Plot.fruit]⟩
  refine ⟨layout,seatedPage _ _ _ _ _ _,fun l => (each l).2.1,p.marks.advance lt (funext fun l => (each l).1) ?_⟩
  ext l; by_cases zero : i.val = 0 <;> cases b : (input x).testBit i.val <;>
    simp [marked,voters,group,(each l).2.2,zero,b]

theorem writing (bound : n < 2^(3*w)) (lt : i.val+1 < w) :
    Chain g hw [.write x i] (Counting (code := code) g (page m v w input x.val (i.val+1)) (input x) i (3*w+6))
      (Column g (page m v w input x.val i.val) (input x) i.val) := by
  apply Chain.single
  · intro X p
    obtain ⟨q,cheap⟩ := noQuestion X hw g.a (.write x i) (by simp)
    refine ⟨none,q,p.shown hw _ cheap,?_⟩
    intro _
    have old := p.chosen bound
    obtain ⟨z,atA,_,_,vote⟩ := old.boss
    have cmd : command (.write x i) (X g.a) none = .bit ((input x).testBit i.val) := by rw [atA,command,vote]; rfl
    simp only [cmd]
    have can : ∃ Y, Sent hw (.write x i) (.bit ((input x).testBit i.val)) X Y := by
      apply old.possible
      · intro l _ a _ here; simp [Person.street,here.2.2.2]
      exact fun k => ⟨_,pagePatch m v w input hw x i k⟩
    obtain ⟨Y,e⟩ := can
    have after := save p bound lt e
    have ripe : Ripe Y := ⟨after.marks.complete,after.flat.close⟩
    exact ⟨Y,e,ripe.weather (by simp [hires]) (by simp [votes]),_,_,_,after.layout,after.seats,after.flat.mild,
      .small ⟨0,rfl⟩ (.inr (.inl ⟨_,rfl⟩)) (.inl rfl)⟩
  intro X c Y Z p e path; have eq := quietPath (by simp [hires]) (by simp [votes]) path; subst Z
  exact save p bound lt e

end PopRAM.City

set_option autoImplicit false
namespace PopRAM.City
open Harvest Rom Release 
variable {m u v w n : ℕ} {code : List Instr} {g : Map m u v w n} {hw : 0 < w}
    {X Y Z : Town code m u v w n}

variable {input : Fin u → ℕ}

structure Conditions (g : Map m u v w n) (input : Fin u → ℕ) : Prop where
  big : 2 ≤ n
  bound : n < 2^(3*w)
  wide : n ≤ 2*g.pop.card
  counts : HasCounts g.lab input
  small : ∀ x, input x < 2^(w-1)

theorem Conditions.one (ok : Conditions g input) (x : Fin u) (i : Fin w) (lt : i.val+1 < w) :
    Chain g hw (Job.count x i) (Column (code := code) g (page m v w input x.val (i.val+1)) (input x) (i.val+1))
      (Column g (page m v w input x.val i.val) (input x) i.val) := by
  have first := comparing (code := code) (hw := hw) (f := page m v w input x.val (i.val+1))
    (x := x) (r := input x) (ok.counts x) ok.wide lt
  exact first.seq ((countAll ok.big (3*w+6)).seq (writing ok.bound lt))

def Sheet (g : Map m u v w n) (code : List Instr) (input : Fin u → ℕ) (k : ℕ) :=
  Grown g (boot code m u v w) (page m v w input k w) (weights w v 0)

theorem Conditions.word (ok : Conditions g input) (hw : 0 < w) (x : Fin u) :
    Chain g hw ((Job.bits w).flatMap (Job.count x)) (Sheet g code input x.val) (Sheet g code input (x.val+1)) := by
  have steps := Chain.down hw (Job.count x)
    (fun b => Column (code := code) g (page m v w input x.val b) (input x) b) (ok.one x)
  rw [pageFirst m v w input x (ok.small x),pageFull] at steps
  apply Chain.pre (steps.weaken ?_)
  · intro X p; exact ⟨p.1.layout,p.1.devices,p.1.power,p.1.pattern p.2 (ok.small x)⟩
  intro X p
  exact ⟨⟨p.layout,p.seats,⟨0,rfl⟩,p.flat,p.marks.fresh,p.marks.ledger⟩,p.marks.complete⟩

theorem Conditions.census (ok : Conditions g input) (hw : 0 < w) :
    Chain g hw ((List.finRange u).flatMap (fun x => (Job.bits w).flatMap (Job.count x)))
      (Grown g (boot code m u v w) (blank m u v w) (weights w v 0))
      (Grown g (boot code m u v w) (image m v input (MState.init (List.ofFn input))) (weights w v 0)) := by
  have all := Chain.up (fun x => (Job.bits w).flatMap (Job.count x)) (Sheet g code input) (ok.word hw)
  unfold Sheet at all; rw [pageZero,pageDone] at all; exact all

end PopRAM.City

set_option autoImplicit false
namespace PopRAM.City
open Harvest Rom Release 
variable {m u v w n : ℕ} {code : List Instr} {g : Map m u v w n} {hw : 0 < w}
    {X Y Z : Town code m u v w n}

variable {h : Header code m u v w} {f : Rack m u v w} {c : Packet code m u v w}

noncomputable def origin (g : Map m u v w n) (code : List Instr) (f : Rack m u v w) (l : Fin n) : Site code m u v w :=
  match g.p l with
  | none => .inl (raw (g.lab l) (decide (l=g.a)))
  | some j => .inr (key m u v w j,f (key m u v w j))

theorem Map.originLayout (g : Map m u v w n) (code : List Instr) (f : Rack m u v w) :
    Layout g (boot code m u v w) f none (origin g code f) := by
  constructor
  · intro i hi
    have e := (Finset.mem_filter.mp hi).2
    refine ⟨raw (g.lab i) (decide (i = g.a)),by rw [origin,e],rfl,rfl,?_,rfl⟩
    simp [raw,control]
  · intro i j e; rw [origin,e]
  intro i; cases eq : g.p i with
  | some j => rw [origin,eq,g.openSpace i (by simp [Map.pop,eq])]; rfl
  | none =>
    by_cases e : i = g.a
    · simp [origin,eq,e,head,raw,plot,Plot.classOf,role]
    cases lab : g.lab i <;> simp [origin,eq,e,lab,raw,plot,Plot.classOf,role,garden,Boot.available]

theorem Map.clear (g : Map m u v w n) (code : List Instr) (f : Rack m u v w) :
    Clear (origin g code f) := by
  constructor
  · intro i; cases eq : g.p i with
    | some j => rw [origin,eq]; rfl
    | none => rw [origin,eq]; simp only [plot,raw]; split_ifs <;> rfl
  · intro i; cases eq : g.p i <;> rw [origin,eq] <;> rfl
  intro i; cases eq : g.p i <;> rw [origin,eq] <;> rfl

theorem Map.originField (g : Map m u v w n) (code : List Instr) (seat : Seated f) :
    Grown g (boot code m u v w) f (fun _ => 0) (origin g code f) := by
  have clear := g.clear code f
  refine ⟨⟨g.originLayout code f,seat,⟨0,rfl⟩,clear.flat,clear.fresh,?_⟩,clear.clean.done⟩
  intro a
  have eq := clear.clean; unfold Sterile at eq
  simp [Plot.ledger,eq]

theorem Layout.wipe (old : Layout g h f none X) (sent : Sent hw .wipe c X Y) : Y = origin g code f := by
  funext l; cases p : g.p l with
  | none =>
    obtain ⟨z,hz,label,lead,_⟩ := old.citizen l (by simp [Map.pop,p])
    obtain ⟨r,e,a⟩ := sent.person hz; rw [Person.street] at e; cases e
    rw [a,origin,p,label,lead]
  | some d =>
    have run := sent l; rw [old.memory _ _ p] at run
    simpa [update,patch,Job.alarm,origin,p] using run.symm

end PopRAM.City

set_option autoImplicit false
namespace PopRAM.City
open Harvest Rom Release 
variable {m u v w n : ℕ} {code : List Instr} {g : Map m u v w n} {hw : 0 < w}
    {X Y Z : Town code m u v w n}

theorem wipe (h : Header code m u v w) (f : Rack m u v w) (s : Token w v → ℕ) :
    Chain g hw [.wipe] (Grown g h f s)
      (fun X => Clear X ∧ Layout g (boot code m u v w) f none X) := by
  apply Chain.single
  · intro X p; obtain ⟨q,cheap⟩ := noQuestion X hw g.a .wipe (by simp)
    refine ⟨none,q,p.1.shown _ _ cheap (.inl rfl),?_⟩
    intro _
    have cmd : command .wipe (X g.a) none = .blank := by cases X g.a <;> rfl
    simp only [cmd]
    have can : ∃ Y, Sent hw .wipe .blank X Y := by
      apply p.1.layout.possible
      · intro l _ z _ _; exact ⟨_,rfl⟩
      intro d; simp [patch,Job.alarm]
    obtain ⟨Y,e⟩ := can
    have eq := p.1.layout.wipe e; subst Y
    exact ⟨_,e,(g.clear _ _).ripe.weather (by simp [hires]) (by simp [votes]),
      (g.originField _ p.1.devices).1.shown _ _ (.inl rfl) (.inl rfl)⟩
  intro X c Y Z p e path
  rw [←quietPath (by simp [hires]) (by simp [votes]) path,p.1.layout.wipe e]
  exact ⟨g.clear _ _,g.originLayout _ _⟩

theorem Map.init (g : Map m u v w n) (code : List Instr) (hw : 0 < w) (jobs : List (Job u v w))
    (stride) (pos : 0 < stride) (d) :
    (factory code m hw jobs stride pos d).init g.lab g.a g.p = origin g code (blank m u v w) := by
  funext i; rw [Boot.Factory.init]; by_cases e : i = g.a
  · subst i; rw [if_pos rfl,origin,g.head,g.good.blank]; simp; rfl
  rw [if_neg e,origin]; cases a : g.p i
  · simp only [decide_eq_false e]; rfl
  rfl

theorem beginning (u v T w : ℕ) (hw : 2 ≤ w) :
    ∃ i, Job.atTime (Job.agenda u v w T) 0 = .seed i := by
  obtain ⟨k,rfl⟩ : ∃ k, w = k+2 := ⟨w-2,by omega⟩
  rw [Job.agenda,bits_eq (by omega)]
  have eq : k+2-1 = k+1 := rfl
  simp only [eq,down_one,List.flatMap_cons,List.cons_append]
  exact ⟨_,rfl⟩

variable {P : PProgram} {input : Fin (P.TR w) → ℕ} {endState : MState w}
    {city : Map (P.rho w) (P.TR w) (P.TP w) w n}

def goal (g : Map (P.rho w) (P.TR w) (P.TP w) w n) (input : Fin (P.TR w) → ℕ) (s : MState w) :=
  Sheets g (P.code w) (image (P.rho w) (P.TP w) input s) (row w (P.out w input) (P.TP w))

theorem assembly (hw : 0 < w) (enough : Room city) (data : Conditions city input)
    (done : Slow.Complete P w input endState) :
    Walk city hw (goal (P := P) city input endState) (Job.agenda (P.TR w) (P.TP w) w (P.T w))
      (origin city (P.code w) (blank (P.rho w) (P.TR w) (P.TP w) w)) := by
  have time : 0 < P.T w := by have := P.tram_pos w; unfold PProgram.T; omega
  have first := nursery enough hw (boot (P.code w) _ _ _ w) (blank (P.rho w) (P.TR w) (P.TP w) w)
  have init := city.originField (P.code w) (f := blank _ _ _ _) (seats _ _ _ _)
  have scan := first.seq (data.census hw)
  have start := scan.seq (wipe _ _ _)
  have engine := start.seq (compute time done.endState done.prints.le)
  rw [Job.agenda,List.append_assoc _ _ [Job.stop]]
  exact (engine.seq (output enough hw done)) _ init

theorem script (hw : 0 < w) (big : 2 ≤ w) (enough : Room city) (data : Conditions city input)
    (done : Slow.Complete P w input endState) :
    Script city hw (Job.agenda (P.TR w) (P.TP w) w (P.T w)) (goal (P := P) city input endState)
      (origin city (P.code w) (blank (P.rho w) (P.TR w) (P.TP w) w)) := by
  obtain ⟨i,first⟩ := beginning (P.TR w) (P.TP w) (P.T w) w big
  refine ⟨assembly hw enough data done,?_,?_,(city.clear _ _).ripe,fun _ => lastReady⟩
  · rw [first]; simp [prompt]
  rw [first]
  constructor
  · intro l r e; simp [answer] at e
  intro r e; contradiction

end PopRAM.City

set_option autoImplicit false
namespace PopRAM.City
open Harvest Rom Release 
variable {m u v w n : ℕ} {code : List Instr} {g : Map m u v w n} {hw : 0 < w}
    {X Y Z : Town code m u v w n}

abbrev SlotWord (m u v w : ℕ) := (Key m u v w × Bool) ⊕ (Option (Fin u) ⊕ Option (Fin v))
abbrev Detail := Bool × Fin 65 × Option Bool
abbrev Plain (code : List Instr) (w v : ℕ) :=
  (Pointer code × Fin 4) × (Bool × Option (Token w v) × Bool) ×
  (Option Bool ⊕ Option Bool) × Option Bool
abbrev Radio (code : List Instr) (m u v w : ℕ) :=
  Plain code w v ⊕ (Bool × Bool × Label code m u v)
abbrev Wire (code : List Instr) (m u v w : ℕ) :=
  (Radio code m u v w × Bool × Detail) ⊕ (Fin u × Detail)

abbrev Alphabet (code : List Instr) (m u v w T stride : ℕ) :=
  (Fin (2*(Job.agenda u v w T).length+1) × Fin (3*stride) × Wire code m u v w) ⊕
    (SlotWord m u v w × Fin (2+2*(u+T*5+v)))

def unpackSlot : SlotWord m u v w → Slot m u v w × Tile m u v w
  | .inl (d,b) => (.inl d,.cell d b)
  | .inr (.inl x) => (.inr false,.reader x)
  | .inr (.inr x) => (.inr true,.printer x)

theorem unpacked {d : Slot m u v w} {x : Tile m u v w} (e : slot x = some d) :
    ∃ s, unpackSlot s = (d,x) := by
  cases x <;> simp only [slot] at e <;> try contradiction
  all_goals cases e
  all_goals first | exact ⟨.inl (_, _),rfl⟩ | exact ⟨.inr (.inl _),rfl⟩ | exact ⟨.inr (.inr _),rfl⟩

def unpackPlot : Bool × Option (Token w v) × Bool → Plot (Token w v)
  | (true,s,_) => .seed s
  | (false,none,_) => .free
  | (false,some a,b) => .tree a b

theorem normalPlot {p : Plot (Token w v)} (ok : p.classOf ≠ none) : ∃ d, unpackPlot d = p := by
  cases p with
  | other => exact (ok rfl).elim
  | seed x => exact ⟨(true,x,false),rfl⟩
  | free => exact ⟨(false,none,false),rfl⟩
  | tree x b => exact ⟨(false,some x,b),rfl⟩

theorem defaultPlot {p : Plot (Token w v)} {l : Bool} (ok : p.classOf = some l) (zero : p.balance = 0) :
    p = if l then .seed none else .free := by
  cases p with
  | other => contradiction
  | seed x => cases x <;> simp [Plot.balance,Plot.classOf] at ok zero <;> simp [←ok]
  | free => cases ok; rfl
  | tree x b => cases b <;> simp [Plot.balance] at zero

def restore (label : Option (Fin u)) (l : Bool) (h : Header code m u v w) (p : Plot (Token w v)) (d : Detail) :
    Person code m u v w := ⟨label,l,h,p,d.1,(d.2.1.val : ℤ)-32,d.2.2⟩

theorem details (z : Person code m u v w) (small : -32 ≤ z.charge ∧ z.charge ≤ 32) :
    ∃ d, restore z.label z.leader z.cpu z.plot d = z := by
  refine ⟨(z.marked,⟨(z.charge+32).toNat,by omega⟩,z.vote),?_⟩
  have e : ((z.charge+32).toNat : ℤ)-32 = z.charge := by omega
  simp only [restore,e]

end PopRAM.City

set_option autoImplicit false
namespace PopRAM.City
open Harvest Rom Release 
variable {m u v w n : ℕ} {code : List Instr} {g : Map m u v w n} {hw : 0 < w}
    {X Y Z : Town code m u v w n}

def smallPacket : Option Bool ⊕ Option Bool → Packet code m u v w
  | .inl none => .blank
  | .inl (some b) => .bit b
  | .inr d => .decision d

def index : Job u v w → ℕ
  | .instruction t => t
  | _ => 0

def head (l : Bool) (h : Header code m u v w) := if l then h else boot code m u v w

noncomputable def tune (hw : 0 < w) (j : Job u v w) (l : Bool) : Radio code m u v w →
    Header code m u v w × Plot (Token w v) × Packet code m u v w × Option (Answer m u v w)
  | .inl ((ip,a),p,c,r) => (head l ⟨ip,.fetch a⟩,unpackPlot p,smallPacket c,r.map Sum.inl)
  | .inr (issue,echo,d) =>
    let msg := unpack code hw (index j) d
    let addr := if issue then (msg.head hw (index j) msg.ctrl).getD msg.ctrl else msg.ctrl
    let pack := if issue then Packet.commit msg else .ask msg.ctrl
    (head l addr,if l then .seed none else .free,pack,if echo then msg.echo.map Sum.inr else none)

theorem tiny {c : Packet code m u v w} (cheap : Cheap c) : ∃ d, smallPacket d = c := by
  rcases cheap with rfl|⟨b,rfl⟩|⟨s,rfl⟩
  · exact ⟨.inl none,rfl⟩
  · exact ⟨.inl (some b),rfl⟩
  exact ⟨.inr s,rfl⟩

theorem hear {ans r : Option (Answer m u v w)} (little : Little ans) (ok : r = none ∨ r = ans) :
    ∃ b : Option Bool, b.map Sum.inl = r := by
  rcases ok with rfl|rfl
  · exact ⟨none,rfl⟩
  rcases little with rfl|⟨b,rfl⟩
  · exact ⟨none,rfl⟩
  exact ⟨some b,rfl⟩

theorem Signal.radio {j : Job u v w} {h : Header code m u v w} {c : Packet code m u v w}
    {ans r : Option (Answer m u v w)} (s : Signal hw X j h c ans)
    (i : Fin n) (l : Bool) (kind : (plot (X i)).classOf = some l) (ok : r = none ∨ r = ans) :
    ∃ d, tune hw j l d = (head l h,plot (X i),c,r) := by
  cases s with
  | small compact cheap little =>
    obtain ⟨a,fetch⟩ := compact
    obtain ⟨p,eq⟩ := normalPlot (show (plot (X i)).classOf ≠ none by rw [kind]; simp)
    obtain ⟨k,rfl⟩ := tiny cheap
    obtain ⟨b,rfl⟩ := hear little ok
    exact ⟨.inl ((h.ip,a),p,k,b),by rw [tune,eq,←fetch]⟩
  | ask t d e clean same =>
    subst j; subst h
    have eq := defaultPlot kind (clean i)
    rcases ok with rfl|rfl
    · exact ⟨.inr (false,false,d),by rw [eq]; rfl⟩
    exact ⟨.inr (false,true,d),by rw [eq]; rfl⟩
  | issued t d e clean same =>
    subst j; have eq := defaultPlot kind (clean i)
    have b : r = none := ok.elim id id
    refine ⟨.inr (true,false,d),?_⟩
    simp [tune,index,eq,same,b]

end PopRAM.City

set_option autoImplicit false
namespace PopRAM.City
open Harvest Rom Release 
variable {m u v w n : ℕ} {code : List Instr} {g : Map m u v w n} {hw : 0 < w}
    {X Y Z : Town code m u v w n}

abbrev Letter (code : List Instr) (m u v w : ℕ) :=
  Option (Fin u) × Release.Frame (Site code m u v w) (Packet code m u v w) (Answer m u v w)

noncomputable def decode (code : List Instr) (m u v : ℕ) (hw : 0 < w) (T stride : ℕ) :
    Alphabet code m u v w T stride → Letter code m u v w
  | .inl (k,f,.inl (a,l,d)) =>
    let p := tune hw (Job.atTime (Job.agenda u v w T) (k.val/2)) l a
    let z := restore none l p.1 p.2.1 d
    (none,⟨l,true,k.val*stride + f.val - stride,⟨k.val,.inl z⟩,some p.2.2.1,p.2.2.2⟩)
  | .inl (k,_,.inr (x,d)) =>
    let z := restore (some x) false (boot code m u v w) .other d
    (some x,⟨false,false,0,⟨k.val,.inl z⟩,none,none⟩)
  | .inr (s,j) =>
    let p := unpackSlot s
    let k := ((Job.ringing p.1 (Job.agenda u v w T))[j.val]?).getD 0
    (none,⟨false,false,0,⟨k,.inr p⟩,none,none⟩)

theorem recordSlot {k T stride : ℕ} {x : Tile m u v w} {a : Slot m u v w} (hw : 0 < w)
    (seat : slot x = some a) (ring : k ∈ Job.ringing a (Job.agenda u v w T)) :
    ∃ e, decode code m u v hw T stride e = (none,⟨false,false,0,⟨k,.inr (a,x)⟩,none,none⟩) := by
  obtain ⟨s,eq⟩ := unpacked seat
  obtain ⟨j,lt,atJ⟩ := List.mem_iff_getElem.mp ring
  refine ⟨.inr (s,⟨j,lt.trans_le (Job.short a T)⟩),?_⟩
  simp [decode,eq,List.getElem?_eq_getElem lt,atJ]

theorem Map.hub (g : Map m u v w n) {i} (yes : i ∈ Boot.Factory.hubs g.lab g.a g.p) :
    g.lab i = none ∧ i ∈ g.pop ∧ g.role i = some (decide (i=g.a)) := by
  rcases Finset.mem_insert.mp yes with rfl|free
  · exact ⟨g.good.blank,g.leader,by simp [role]⟩
  obtain ⟨_,ne,l,p⟩ := Finset.mem_filter.mp free
  exact ⟨l,by simp [pop,p],by rw [decide_eq_false ne]; exact (g.tree i).mpr free⟩

theorem Map.input (g : Map m u v w n) {i} (off : i ∉ Boot.Factory.hubs g.lab g.a g.p) (mem : i ∈ g.pop) :
    i ≠ g.a ∧ (∃ x, g.lab i = some x) ∧ g.role i = none := by
  have ne : i ≠ g.a := fun eq => off (Finset.mem_insert.mpr (.inl eq))
  have no : i ∉ g.garden := fun e => off (Finset.mem_insert.mpr (.inr e))
  refine ⟨ne,?_,by simp [role,ne,no]⟩
  cases h : g.lab i with
  | some x => exact ⟨x,rfl⟩
  | none => exact (no (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne,h,(Finset.mem_filter.mp mem).2⟩)).elim

end PopRAM.City

set_option autoImplicit false
namespace PopRAM.City
open Harvest Rom Release 
variable {m u v w n : ℕ} {code : List Instr} {g : Map m u v w n} {hw : 0 < w}
    {X Y Z : Town code m u v w n}

variable {T stride k : ℕ} {c : Packet code m u v w} {ans : Option (Answer m u v w)}

theorem Shown.display (pos : 0 < stride) (le : k ≤ 2*(Job.agenda u v w T).length)
    (s : Shown g hw (Job.atTime (Job.agenda u v w T) (k/2)) c ans X) :
    (program code m hw (Job.agenda u v w T) stride pos).Display g.lab g.a g.p
      (decode code m u v hw T stride) k c ans X := by
  obtain ⟨h,f,st,lay,seat,low,sig⟩ := s
  have small (i) (z : Person code m u v w) (atI : X i = .inl z) : -32 ≤ z.charge ∧ z.charge ≤ 32 := by
    have t := low i; rw [atI] at t; exact t
  constructor
  · intro i hub b lo hi r ans
    change k*stride ≤ b+stride at lo
    change b+stride < k*stride+3*stride at hi
    obtain ⟨lab,mem,role⟩ := g.hub hub
    obtain ⟨z,atI,label,leader,ctrl,_⟩ := lay.citizen i mem
    obtain ⟨d,dx⟩ := details z (small i z atI)
    obtain ⟨a,eq⟩ := sig.radio i _ ((lay.plots i).trans role) ans
    have chip : z.cpu = head (decide (i=g.a)) h := by simpa [Map.control,head] using ctrl
    rw [atI] at eq; rw [label,leader,chip,lab] at dx
    let off : Fin (3*stride) := ⟨b+stride-k*stride,by omega⟩
    have sync : k*stride + off.val - stride = b := by unfold off; simp only; omega
    refine ⟨.inl (⟨k,by omega⟩,off,.inl (a,decide (i=g.a),d)),?_⟩
    simp only [decode,eq,sync,plot,dx,atI,lab]
  intro i off wake
  cases p : g.p i with
  | some j =>
    have atI := lay.memory i j p
    rw [atI] at wake ⊢
    rw [(g.good.used i j p).2.1]
    exact recordSlot hw (seat _) (Job.rings le wake)
  | none =>
    have mem : i ∈ g.pop := by simp [Map.pop,p]
    obtain ⟨ne,⟨x,lab⟩,role⟩ := g.input off mem
    obtain ⟨z,atI,label,leader,ctrl,_⟩ := lay.citizen i mem
    obtain ⟨d,dx⟩ := details z (small i z atI)
    have kind := (lay.plots i).trans role; rw [atI,plot] at kind
    have zone : z.plot = .other := by cases e : z.plot <;> rw [e] at kind <;> first | rfl | contradiction
    rw [label,leader,ctrl,lab,zone] at dx
    simp only [Map.control,if_neg ne,decide_eq_false ne] at dx
    refine ⟨.inl (⟨k,by omega⟩,⟨0,by omega⟩,.inr (x,d)),?_⟩
    simp only [decode,dx,lab,atI]

end PopRAM.City

set_option autoImplicit false
namespace PopRAM.City
open Harvest Rom Release 
variable {m u v w n : ℕ} {code : List Instr} {g : Map m u v w n} {hw : 0 < w}
    {X Y Z : Town code m u v w n}

variable {T stride d : ℕ} {endGoal : Town code m u v w n → Prop}
    {init : Town code m u v w n}

theorem fit (pos : 0 < stride) (s : Script g hw (Job.agenda u v w T) endGoal init)
    (start : ∀ i ∈ Boot.Factory.hubs g.lab g.a g.p, fast (init i)) :
    (s.verify pos).Fits g.lab g.p (decode code m u v hw T stride) := by
  refine ⟨start,?_,?_⟩
  · intro j le c ans x h
    change Stable g hw (Job.agenda u v w T) endGoal j c ans x at h
    change j ≤ (Job.agenda u v w T).length at le
    apply Shown.display pos (by omega); rw [show 2*j/2=j by omega]; exact h.picture
  intro j lt c x h
  change Moving g hw (Job.agenda u v w T) endGoal j c x at h
  change j < (Job.agenda u v w T).length at lt
  apply Shown.display pos (by omega); rw [show (2*j+1)/2=j by omega]; exact h.picture

theorem compile (pos : 0 < stride) (d : ℕ)
    (s : Script g hw (Job.agenda u v w T) endGoal (origin g code (blank m u v w))) :
    Nonempty ((factory code m hw (Job.agenda u v w T) stride pos d).Program (test n code m u v w)
      (decode code m u v hw T stride) g.lab g.a g.p) := by
  let f := factory code m hw (Job.agenda u v w T) stride pos d
  have eq : f.init g.lab g.a g.p = origin g code (blank m u v w) := g.init code hw _ stride pos d
  have run : Script g hw (Job.agenda u v w T) endGoal (f.init g.lab g.a g.p) := by rw [eq]; exact s
  have base : ∀ i ∈ Boot.Factory.hubs g.lab g.a g.p, fast (f.init g.lab g.a g.p i) := by
    intro i hi
    obtain ⟨_,mem,_⟩ := g.hub hi
    rw [eq,origin,(Finset.mem_filter.mp mem).2]; trivial
  have check := fit pos run base
  exact ⟨Tape.Proof.compile (p := program code m hw (Job.agenda u v w T) stride pos)
    (width := d) (slots := count m u v w) (first := .inl (raw none true))
    (raw := fun i => .inl (raw i false)) (memory := cell code m u v w) (report := report)
    (run.verify pos) check⟩

end PopRAM.City

set_option autoImplicit false
namespace PopRAM.City
open Harvest Rom Release 
variable {m u v w n : ℕ} {code : List Instr} {g : Map m u v w n} {hw : 0 < w}
    {X Y Z : Town code m u v w n}

def radioCost (L : ℕ) := (L+1)*(320+12*Fintype.card Slow.Part)
def cost (L : ℕ) := radioCost L*780+390

theorem plainSize (code : List Instr) (w v : ℕ) :
    Fintype.card (Plain code w v) = (code.length+1)*(288*(w+v+1)) := by
  simp only [Plain,Pointer,Token,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    Fintype.card_sum,Fintype.card_option]
  ring

theorem radioSize {L : ℕ} (len : code.length ≤ L) (m u v w : ℕ) :
    Fintype.card (Radio code m u v w) ≤ radioCost L*(m+u+v+4+w) := by
  let a := Fintype.card Slow.Part
  let R := m+u+v+4+w
  have eq : Fintype.card (Radio code m u v w) =
      (code.length+1)*(288*(w+v+1)+4*((4+(m+1+(m+u+v+1)*a))*3+(u+1+(v+1)))) := by
    unfold Radio
    rw [Fintype.card_sum,plainSize,Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,labelCount]
    unfold a; ring
  rw [eq,radioCost,Nat.mul_assoc (L+1)]
  apply Nat.mul_le_mul (Nat.succ_le_succ len)
  have p := Nat.mul_le_mul_right a (show m+u+v+1 ≤ R by unfold R; omega)
  change _ ≤ (320+12*a)*R
  rw [Nat.add_mul 320,mul_assoc 12,mul_comm a R]; unfold R at *; omega

theorem wireSize {L : ℕ} (len : code.length ≤ L) (m u v w : ℕ) :
    Fintype.card (Wire code m u v w) ≤ cost L*(m+u+v+4+w) := by
  have z := radioSize len m u v w
  have det : Fintype.card Detail = 390 := by simp [Detail]
  unfold Wire
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod (α := Bool),Fintype.card_prod (α := Fin u),
      Fintype.card_bool,det,Fintype.card_fin]
  unfold cost
  rw [Nat.add_mul (radioCost L*780),mul_comm (radioCost L) 780,mul_assoc 780]; omega

theorem slotSize (m u v : ℕ) (hw : 0 < w) :
    Fintype.card (SlotWord m u v w) ≤ 3*(m+u+v+4)*w := by
  simp only [SlotWord,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_option,Fintype.card_fin]
  nlinarith [Nat.le_mul_of_pos_right (u+v+2) hw]

def budget (L stride : ℕ) := 47*3*stride*cost L+48+47*stride

theorem states (P : PProgram) (hw : 0 < w) {L : ℕ} (len : (P.code w).length ≤ L) (stride : ℕ) :
    Fintype.card (Alphabet (P.code w) (P.rho w) (P.TR w) (P.TP w) w (P.T w) stride) ≤
      budget L stride*(P.rho' w+w)*w*P.S w := by
  have t : P.T w ≤ P.S w := by
    have := Nat.le_mul_of_pos_right (P.TR w) hw; unfold PProgram.T PProgram.S; omega
  have u : 2+2*(P.TR w+P.T w*5+P.TP w) ≤ 16*P.S w := by
    have := P.tram_pos w; unfold PProgram.T at t ⊢; omega
  have pos : 0 < P.S w := by have := P.tram_pos w; unfold PProgram.S; omega
  have slots := (slotSize (P.rho w) (P.TR w) (P.TP w) hw).trans
    (Nat.mul_le_mul_right w (Nat.mul_le_mul_left 3 (Nat.le_add_right (P.rho' w) w)))
  have a : 2*(Job.agenda (P.TR w) (P.TP w) w (P.T w)).length+1 ≤ 47*w*P.S w := by
    nlinarith [Job.bound P hw,Nat.mul_pos hw pos]
  have letters := wireSize len (P.rho w) (P.TR w) (P.TP w) w
  unfold Alphabet
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,Fintype.card_prod (α := SlotWord _ _ _ _),
    Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
  apply (Nat.add_le_add (Nat.mul_le_mul a (Nat.mul_le_mul_left (3*stride) letters)) (Nat.mul_le_mul slots u)).trans
  apply le_trans _ (Nat.mul_le_mul_right (P.S w) (Nat.mul_le_mul_right w (Nat.mul_le_mul_right
    (P.rho' w+w) (Nat.le_add_right (47*3*stride*cost L+48) (47*stride)))))
  unfold PProgram.rho'
  exact le_of_eq (by ring)

end PopRAM.City

set_option autoImplicit false
namespace PopRAM.City
open Harvest Rom Release 
variable {m u v w n : ℕ} {code : List Instr} {g : Map m u v w n} {hw : 0 < w}
    {X Y Z : Town code m u v w n}

variable {P : PProgram} {input : Fin (P.TR w) → ℕ} {c : ℕ}
    {lab : Fin (P.nPop c w) → Option (Fin (P.TR w))} {endState : MState w}

def jobs (P : PProgram) (w : ℕ) := Job.agenda (P.TR w) (P.TP w) w (P.T w)

theorem plan (hc : 2 ≤ c) (all : Slow.Room P c w) (hw : 0 < w)
    (valid : input ∈ P.adm w) (counts : HasCounts lab input) (done : Slow.Complete P w input endState)
    (a p) (assigned : Boot.Assign lab a (count (P.rho w) (P.TR w) (P.TP w) w) p) :
    let g : Map (P.rho w) (P.TR w) (P.TP w) w (P.nPop c w) := ⟨lab,a,p,assigned⟩
    Script g hw (jobs P w) (goal (P := P) g input endState) (origin g (P.code w) (blank _ _ _ _)) := by
  intro g
  have cap : count (P.rho w) (P.TR w) (P.TP w) w + 1 ≤ P.rho' w*w := countFits _ _ _ all.width
  have room : Room g := Boot.warehouse hw hc cap valid counts assigned
  have half : P.nPop c w ≤ 2*g.garden.card := by
    have sup := Boot.supply P hc cap valid counts
    have diff := Boot.vacancy assigned.blank
    have left := assigned.left
    change P.nPop c w ≤ 2*(Boot.available lab a p).card
    omega
  exact script hw (le_trans (by decide : 2 ≤ 3) all.width) room
    ⟨all.many,all.fits,g.wide half,counts,P.adm_lt w input valid⟩ done

theorem sound (hc : 2 ≤ c) (all : Slow.Room P c w) (hw : 0 < w)
    (valid : input ∈ P.adm w) (counts : HasCounts lab input) (done : Slow.Complete P w input endState)
    {stride : ℕ} (pos : 0 < stride) (d : ℕ) :
    (factory (P.code w) (P.rho w) hw (jobs P w) stride pos d).trustworthy lab (P.out w input) := by
  intro a p assigned log _ Y path
  let g : Map (P.rho w) (P.TR w) (P.TP w) w (P.nPop c w) := ⟨lab,a,p,assigned⟩
  have s := plan hc all hw valid counts done a p assigned
  have eq := g.init (P.code w) hw (jobs P w) stride pos d
  change (factory (P.code w) (P.rho w) hw (jobs P w) stride pos d).init lab a p = _ at eq
  rw [eq] at path
  exact reported (s.trust pos path)

theorem duration (P : PProgram) (hw : 0 < w) {stride} (pos : 0 < stride) (L d : ℕ) :
    (factory (P.code w) (P.rho w) hw (jobs P w) stride pos d).bus.limit ≤ budget L stride*w*P.S w := by
  change 2*(jobs P w).length*stride ≤ _
  calc
    _ ≤ 2*(23*w*P.S w)*stride := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Job.bound P hw))
    _ = 46*stride*w*P.S w := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by unfold budget; omega))

end PopRAM.City

set_option autoImplicit false
namespace PopRAM.City
open Harvest Rom Release 
variable {m u v w n : ℕ} {code : List Instr} {g : Map m u v w n} {hw : 0 < w}
    {X Y Z : Town code m u v w n}

theorem ready (P : PProgram) : Boot.Ready P := by
  intro c hc η positive scale
  obtain ⟨L,short⟩ := P.code_len
  obtain ⟨w₁,valid⟩ := P.good
  obtain ⟨A,w₂,room⟩ := Slow.resources P hc
  let stride := 4*scale.r+1
  have pos : 0 < stride := Nat.succ_pos _
  refine ⟨budget L stride,w₁+w₂,?_⟩
  intro w hw
  have enough := (room w (by omega)).1
  have big := enough.width
  have wide : 0 < w := by omega
  let f := factory (P.code w) (P.rho w) wide (jobs P w) stride pos (scale.width w)
  let testAll := test (P.nPop c w) (P.code w) (P.rho w) (P.TR w) (P.TP w) w
  let read := decode (P.code w) (P.rho w) (P.TR w) (P.TP w) wide (P.T w) stride
  refine ⟨{ Q := Site (P.code w) (P.rho w) (P.TR w) (P.TP w) w
            C := Packet (P.code w) (P.rho w) (P.TR w) (P.TP w) w
            R := Answer (P.rho w) (P.TR w) (P.TP w) w
            D := Alphabet (P.code w) (P.rho w) (P.TR w) (P.TP w) w (P.T w) stride
            f := f
            survey := f.survey testAll
            read := read
            width := rfl
            memory := countFits _ _ _ big
            duration := duration P wide pos L _
            states := states P wide (short w) stride
            works := ?_ }⟩
  intro input ok lab labels
  obtain ⟨endState,done⟩ := Slow.complete P input (valid w (by omega) input ok input le_rfl)
  refine ⟨sound hc enough wide ok labels done pos _,?_⟩
  apply f.efficient (test := testAll) (read := read) (Nat.lt_succ_self (4*scale.r))
  intro a p assigned
  exact compile pos (scale.width w) (plan hc enough wide ok labels done a p assigned)

theorem built (P : PProgram) : Coding.Built P := Boot.built (ready P)

end PopRAM.City

open PopRAM

theorem solution (P : PProgram) :
    ∀ C : ℕ, 2 ≤ C → ∀ η : ℝ, 0 < η → ∃ K w₀ : ℕ, ∀ w ≥ w₀,
      ∃ Sim : SimProtocol (P.TR w) (P.TP w), ∃ Anom : Set Sim.Q,
        Fintype.card Sim.Q ≤ K * (P.rho' w + w) * w * P.S w ∧
        ∀ k ∈ P.adm w, ∀ lab : Fin (P.nPop C w) → Option (Fin (P.TR w)), HasCounts lab k →
          sched (P.nPop C w)
              {ω | ¬ ∃ t : ℕ, t ≤ K * P.nPop C w * (P.rho' w * w + w ^ 2 * P.S w) ∧
                run Sim.δ (Sim.init lab) ω t ∈ Sim.Correct (P.out w k) ∧
                ∀ s ≤ t, ∀ a, run Sim.δ (Sim.init lab) ω s a ∉ Anom}
            ≤ whpBound (P.nPop C w) η ∧
          ∀ c : Fin (P.nPop C w) → Sim.Q, Reachable Sim.δ (Sim.init lab) c →
            ∫⁻ ω, (hit Sim.δ c (Sim.Correct (P.out w k) ∪ {c' | ∃ a, c' a ∈ Anom}) ω : ℝ≥0∞)
                ∂(sched (P.nPop C w))
              ≤ (P.nPop C w : ℝ≥0∞) ^ K := Coding.improved (City.built P)
