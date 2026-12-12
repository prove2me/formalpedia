-- Prove2me | solution 1 for PopRAM.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-12T17:01:01.510583+00:00
-- url     : https://prove2.me/submissions/0049308f-15ed-43e8-a6b5-6fffbaf0bda8

import Mathlib
import Definitions.hex_b1.hex_a6.Def_PopRAM_Protocol
import Definitions.hex_cc.hex_9d.Def_PopRAM_WeightCreation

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
namespace PopRAM.Weights
open WCState Drift
variable {n w : ℕ} {a : Fin n} {c : Fin n → WCState}

abbrev tick (w : ℕ) (c : Fin n → WCState) (q : Pair n) := step (wcδ w) c q
abbrev pool (c : Fin n → WCState) := Finset.univ.filter (fun b => c b = .free)
def owner : WCState → Bool
  | .lead0 | .lead1 => true
  | _ => false

def space (w : ℕ) : WCState → ℕ
  | .lead0 => 2^(w-1)
  | .free => 0
  | .pstar k => 2^(k+1)-1
  | .p _ i => 2^i
  | _ => 1

def leaves (w j : ℕ) : WCState → ℕ
  | .lead0 => if j ≤ w-2 then 2^j else 0
  | .pstar k => if j ≤ k then 2^j else 0
  | .p k i => if j = k then 2^i else 0
  | _ => 0

def Preserved (w : ℕ) (f : WCState → ℕ) := ∀ x y, f (wcδ w x y).1 + f (wcδ w x y).2 = f x + f y

private theorem spacePay (hw : 3 ≤ w) : Preserved w (space w) := by
  intro x y
  cases x <;> cases y <;> try rfl
  · simp only [wcδ,space,show w-2+1 = w-1 by omega]; have : 0 < 2^(w-1) := by positivity
    omega
  · simp only [wcδ,space,show w-2+1 = w-1 by omega]; have : 0 < 2^(w-1) := by positivity
    omega
  · rename_i k; cases k with
    | zero => rfl
    | succ k => cases k with
      | zero => rfl
      | succ k =>
        simp only [wcδ,show 1 < k+1+1 by omega,↓reduceIte,space,Nat.add_sub_cancel,pow_succ]
        have : 0 < 2^k := by positivity
        omega
  · rename_i k i; cases i with
    | zero => rfl
    | succ i => simp [wcδ,space,pow_succ]; omega

private theorem leafPay (w j : ℕ) : Preserved w (leaves w j) := by
  intro x y; cases x <;> cases y <;> try rfl
  · simp [wcδ,leaves]
  · simp [wcδ,leaves]
  · rename_i k; cases k with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => cases j with
        | zero => rfl
        | succ j => cases j <;> simp [wcδ,leaves]
      | succ k =>
        simp only [wcδ,show 1 < k+1+1 by omega,↓reduceIte,leaves,Nat.add_sub_cancel]
        by_cases h : j = k+1+1
        · subst j; simp
        · simp [h,show j ≤ k+1+1 ↔ j ≤ k+1 by omega]
  · rename_i k i; cases i with
    | zero => rfl
    | succ i => by_cases h : j = k <;> simp [wcδ,leaves,pow_succ,h] <;> omega

private theorem preserve {f : WCState → ℕ} (h : Preserved w f) (c : Fin n → WCState) (q : Pair n) :
    ∑ b, f (tick w c q b) = ∑ b, f (c b) := by
  have e := effects (wcδ w) c q f; rw [h] at e; exact Nat.add_right_cancel e

private theorem identity (hw : 3 ≤ w) (x y : WCState) (hx : x ≠ .pstar 0) (hy : y ≠ .pstar 0) :
    (owner (wcδ w x y).1 = owner x ∧ (wcδ w x y).1 ≠ .pstar 0) ∧
    (owner (wcδ w x y).2 = owner y ∧ (wcδ w x y).2 ≠ .pstar 0) := by
  have h : w-2 ≠ 0 := by omega
  cases x <;> cases y <;> simp only [wcδ] <;> (try split_ifs) <;> simp_all [owner] <;> omega

structure Inv (w : ℕ) (s : ℕ) (a : Fin n) (c : Fin n → WCState) : Prop where
  ownerAt : ∀ b, owner (c b) = true ↔ b = a
  valid : ∀ b, c b ≠ .pstar 0
  budget : (∑ b, space w (c b)) + s = 2^(w-1) + (n-1)
  produced : ∀ k, (∑ b, leaves w k (c b)) = if k ≤ w-2 then 2^k else 0

theorem initial (h : c a = .lead0) (others : ∀ b, b ≠ a → c b = .free ∨ c b = .X) : Inv w (pool c).card a c := by
  constructor
  · intro b; by_cases eq : b = a
    · simp [eq,h,owner]
    · rcases others b eq with e|e <;> simp [e,owner,eq]
  · intro b; by_cases eq : b = a
    · simp [eq,h]
    · rcases others b eq with e|e <;> simp [e]
  · unfold pool; rw [Finset.card_filter,←Finset.sum_add_distrib,←Finset.sum_erase_add _ _ (Finset.mem_univ a)]
    have all (b) (hb : b ∈ Finset.univ.erase a) : space w (c b) + (if c b = .free then 1 else 0) = 1 := by
      rcases others b (Finset.mem_erase.mp hb).1 with e|e <;> simp [e,space]
    rw [Finset.sum_congr rfl all]; simp [h,space,Finset.card_erase_of_mem,add_comm]
  · intro k; rw [Finset.sum_eq_single a]
    · simp [h,leaves]
    · intro b _ ne; rcases others b ne with e|e <;> simp [e,leaves]
    · simp

theorem closed (hw : 3 ≤ w) {s} (c : Fin n → WCState) (h : Inv w s a c) (q : Pair n) : Inv w s a (tick w c q) := by
  have pair := identity hw _ _ (h.valid q.val.1) (h.valid q.val.2)
  have unchanged (b) : owner (tick w c q b) = owner (c b) ∧ tick w c q b ≠ .pstar 0 := by
    unfold tick step; split
    · rename_i e; subst b; exact pair.1
    · split
      · rename_i e; subst b; exact pair.2
      · exact ⟨rfl,h.valid _⟩
  refine ⟨fun b => by rw [(unchanged b).1,h.ownerAt],fun b => (unchanged b).2,?_,?_⟩
  · rw [preserve (spacePay hw)]; exact h.budget
  · intro k; rw [preserve (leafPay w k)]; exact h.produced k

theorem stock {s} (h : Inv w s a c) : s ≤ 2^(w-1) + (pool c).card := by
  have low : n ≤ (∑ b, space w (c b)) + (pool c).card := by
    unfold pool; rw [Finset.card_filter,←Finset.sum_add_distrib]
    have e : n = ∑ _b : Fin n, 1 := by simp
    conv_lhs => rw [e]
    apply Finset.sum_le_sum; intro b _; cases hb : c b <;> simp [space]
    all_goals try exact Nat.one_le_pow _ _ (by decide)
    rename_i k
    rw [pow_succ]
    have : 0 < 2 ^ k := by positivity
    omega
  have := h.budget; omega

end PopRAM.Weights

set_option autoImplicit false
namespace PopRAM.Weights
open WCState Drift
variable {n w s : ℕ} {a : Fin n} {c : Fin n → WCState}

def cost (w : ℕ) : WCState → ℕ
  | .lead0 => 4^w
  | .pstar k => 4^(k+1)
  | .p _ (i+1) => 4^(i+1)
  | _ => 0

def work (w : ℕ) (c : Fin n → WCState) : ℕ := ∑ b, cost w (c b)

theorem startWork (h : c a = .lead0) (others : ∀ b, b ≠ a → c b = .free ∨ c b = .X) : work w c = 4^w := by
  unfold work; rw [Finset.sum_eq_single a]
  · simp [h,cost]
  · intro b _ ne; rcases others b ne with e|e <;> simp [e,cost]
  · simp

private theorem inactive {x : WCState} (h : cost w x = 0) :
    x = .lead1 ∨ x = .free ∨ x = .X ∨ ∃ j, x = .p j 0 := by
  cases x with
  | p k i => cases i <;> simp [cost] at h ⊢
  | _ => simp [cost] at h ⊢

theorem idle (h : Inv w s a c) (z : work w c = 0) : c ∈ wcDone := by
  have off (b) := inactive ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp z b (Finset.mem_univ _))
  have ea := (h.ownerAt a).mpr rfl
  constructor
  · refine ⟨a,?_⟩; rcases off a with e|e|e|⟨i,e⟩ <;> simp [e,owner] at ea ⊢
  · intro b; rcases off b with e|e|e|⟨i,e⟩ <;> simp [e]

theorem result (h : Inv w s a c) (done : c ∈ wcDone) :
    (∀ j ≤ w-2, countIn c (· = .p j 0) = 2^j) ∧ Silent (wcδ w) c := by
  obtain ⟨⟨b,eb⟩,endpoints⟩ := done
  have lead : b = a := (h.ownerAt b).mp (by simp [eb,owner])
  have off (u) : c u = .lead1 ∨ c u = .free ∨ c u = .X ∨ ∃ i, c u = .p i 0 := by
    cases e : c u with
    | lead0 =>
      have ua := (h.ownerAt u).mp (by simp [e,owner]); rw [ua,←lead,eb] at e; cases e
    | pstar k => exact ((endpoints u).1 k e).elim
    | p k i => exact .inr (.inr (.inr ⟨k,by rw [(endpoints u).2 k i e]⟩))
    | _ => simp
  constructor
  · intro j le
    have goal := h.produced j; rw [if_pos le] at goal
    rw [←goal,countIn,Finset.card_filter]; apply Finset.sum_congr rfl; intro i _
    rcases off i with e|e|e|⟨k,e⟩ <;> simp [e,leaves,eq_comm]
  · intro i j _; rcases off i with x|x|x|⟨k,x⟩ <;> rcases off j with y|y|y|⟨l,y⟩ <;> rw [x,y] <;> rfl

private theorem splitBill (hw : 3 ≤ w) (x : WCState) (hx : x ≠ .pstar 0) :
    2*(cost w (wcδ w x .free).1 + cost w (wcδ w x .free).2) ≤ cost w x := by
  cases x with
  | lead0 =>
    simp only [wcδ,cost,zero_add,show w-2+1 = w-1 by omega]
    have eq : 4^w = 4^(w-1)*4 := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
    omega
  | pstar k =>
    cases k with
    | zero => contradiction
    | succ k => cases k with
      | zero => norm_num [wcδ,cost]
      | succ k => simp [wcδ,cost,pow_succ]; omega
  | p k i => cases i with
    | zero => exact le_rfl
    | succ i => cases i with
      | zero => exact Nat.zero_le _
      | succ i => simp [wcδ,cost,pow_succ]; omega
  | _ => exact le_rfl

private theorem pay (hw : 3 ≤ w) (h : Inv w s a c) (q : Pair n) :
    2 * work w (tick w c q) + (if q.val.2 ∈ pool c then cost w (c q.val.1) else 0) ≤ 2 * work w c := by
  have e := effects (wcδ w) c q (cost w)
  unfold work tick; simp only [pool,Finset.mem_filter,Finset.mem_univ,true_and]
  split
  · rename_i hit; rw [hit] at e; have hh := splitBill hw _ (h.valid q.val.1)
    change 2 * (cost w (wcδ w (c q.val.1) .free).1 + cost w (wcδ w (c q.val.1) .free).2) ≤ _ at hh
    rw [show cost w .free = 0 from rfl] at e; omega
  · rename_i miss
    have localPay : cost w (wcδ w (c q.val.1) (c q.val.2)).1 + cost w (wcδ w (c q.val.1) (c q.val.2)).2 ≤
        cost w (c q.val.1) + cost w (c q.val.2) := by
      have aux := splitBill hw .lead0 (by simp)
      cases x : c q.val.1 <;> cases y : c q.val.2 <;> first | exact le_rfl | exact (miss y).elim | (simp [wcδ,cost] at aux ⊢; omega)
    omega

theorem drift (hw : 3 ≤ w) (hn : 2 ≤ n) (h : Inv w s a c) (p : ℝ) (hp : 0 < p) (enough : (2:ℝ)^(w-1) + p*n ≤ s) :
    (∑ q, (work w (tick w c q):ℝ)) ≤ denom n * ((1 + -p/(2*n)) * (work w c:ℝ)) := by
  classical
  let A := (pool c)ᶜ
  have dis : ∀ x ∈ A, x ∉ pool c := by simp [A]
  have bound (q : Pair n) : 2 * (work w (tick w c q):ℝ) +
      (if q.val.1 ∈ A ∧ q.val.2 ∈ pool c then (cost w (c q.val.1):ℝ) else 0) ≤ 2 * (work w c:ℝ) := by
    have u := pay hw h q
    by_cases active : q.val.1 ∈ A
    · simp only [active,true_and]; exact_mod_cast u
    · simp only [active,false_and,↓reduceIte,add_zero]; exact_mod_cast (show 2 * work w (tick w c q) ≤ 2 * work w c by omega)
  have eq : (∑ x ∈ A, (cost w (c x):ℝ)) = (work w c : ℝ) := by
    unfold work; rw [Nat.cast_sum]; apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ no; have e : c x = .free := by simpa [A,pool] using no
    simp [e,cost]
  have drop := Finset.sum_le_sum (s := Finset.univ) fun q _ => bound q
  rw [Finset.sum_add_distrib,←Finset.mul_sum,rectangle _ _ dis (fun i => (cost w (c i):ℝ)),eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at drop
  have free : p*n ≤ (pool c).card := by
    have le : (s:ℝ) ≤ 2^(w-1) + (pool c).card := by exact_mod_cast stock h
    linarith
  have D := capacity hn
  change 2 * _ + _ ≤ denom n * _ at drop
  have size := mul_le_mul_of_nonneg_right free (Nat.cast_nonneg (α := ℝ) (work w c))
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [D] at drop ⊢; field_simp; nlinarith [mul_nonneg hp.le (Nat.cast_nonneg (α := ℝ) (work w c))]

end PopRAM.Weights

set_option autoImplicit false
namespace PopRAM.Weights
open WCState

theorem cardinal : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ w : ℕ, 3 ≤ w →
      c₁ * w ^ 2 ≤ (weightStates w).card ∧ ((weightStates w).card : ℝ) ≤ c₂ * w ^ 2 := by
  refine ⟨1/25,2,by norm_num,by norm_num,?_⟩; intro w hw
  let m := w / 3
  have upper : (weightStates w).card ≤ w + w*w := by
    unfold weightStates; apply (Finset.card_union_le _ _).trans
    apply Nat.add_le_add
    · apply Finset.card_image_le.trans; rw [Nat.card_Icc]; omega
    · apply Finset.card_image_le.trans; apply (Finset.card_filter_le _ _).trans
      rw [Finset.card_product,Finset.card_range]; exact Nat.mul_le_mul (by omega) (by omega)
  let B := Finset.range m ×ˢ Finset.range m
  let make := fun x : ℕ × ℕ => WCState.p (m + x.1) x.2
  have inj : Function.Injective make := by
    rintro ⟨i,j⟩ ⟨k,l⟩; simp [make]
  have sub : B.image make ⊆ weightStates w := by
    intro z hz; obtain ⟨⟨i,j⟩,mem,rfl⟩ := Finset.mem_image.mp hz
    simp [B] at mem
    apply Finset.mem_union_right; apply Finset.mem_image.mpr
    exact ⟨(m+i,j),by simp; unfold m at *; omega,rfl⟩
  have low := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj,Finset.card_product,Finset.card_range] at low
  have small : (m:ℝ)*m ≤ (weightStates w).card := by exact_mod_cast low
  have large : ((weightStates w).card:ℝ) ≤ w + (w:ℝ)*w := by exact_mod_cast upper
  have grow : (w:ℝ) ≤ 5*m := by exact_mod_cast (show w ≤ 5*m by unfold m; omega)
  have pos : (3:ℝ) ≤ w := by exact_mod_cast hw
  constructor <;> nlinarith

end PopRAM.Weights

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
namespace PopRAM.Weights
open Drift WCState

theorem complete (C : ℝ) (hC : 1 < C) (a η : ℝ) (ha : 0 < a) (hη : 0 < η) :
    ∃ c : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ w : ℕ, 3 ≤ w → (w : ℝ) ≤ a * Real.logb 2 n →
      ∀ (c₀ : Fin n → WCState) (a₀ : Fin n), c₀ a₀ = .lead0 →
        (∀ b, b ≠ a₀ → c₀ b = .free ∨ c₀ b = .X) →
        (2 : ℝ) ^ (w - 1) + (1 - 1 / C) * n ≤ countIn c₀ (· = WCState.free) →
        sched n {ω | ¬ ∃ t : ℕ, (t : ℝ) ≤ c * n * Real.logb 2 n ∧ run (wcδ w) c₀ ω t ∈ wcDone} ≤ whpBound n η ∧
        ∀ ω t, run (wcδ w) c₀ ω t ∈ wcDone →
          (∀ k ≤ w - 2, countIn (run (wcδ w) c₀ ω t) (· = WCState.p k 0) = 2 ^ k) ∧
          Silent (wcδ w) (run (wcδ w) c₀ ω t) := by
  let p := 1-1/C
  have hp : 0 < p := sub_pos.mpr ((div_lt_one (by linarith : 0<C)).mpr hC)
  let D := 2*(η+2*a)/p
  have dp : 0 < D := by unfold D; positivity
  refine ⟨D*Real.log 2+1,2,?_⟩
  intro n hn w hw small c b h rest enough
  have start : Inv w (pool c).card b c := initial h rest
  have inst := probability hn
  refine ⟨?_,fun ω t => result (runInvariant (δ := wcδ w) (closed hw) start ω t)⟩
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have n2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have l2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have ln := Real.log_le_log (by norm_num : (0:ℝ) < 2) n2
  let T := ⌈D*n*Real.log n⌉₊
  have lo : D*n*Real.log n ≤ T := Nat.le_ceil _
  have budget : (T:ℝ) ≤ (D*Real.log 2 + 1) * n * Real.logb 2 n := by
    have hi := Nat.ceil_lt_add_one (show 0 ≤ D*n*Real.log n by positivity)
    have unit : 1 ≤ (n:ℝ) * (Real.log n / Real.log 2) := one_le_mul_of_one_le_of_one_le (by linarith) ((one_le_div l2).mpr ln)
    unfold T; rw [Real.logb,add_mul,add_mul,one_mul]
    rw [show D*Real.log 2*n*(Real.log n / Real.log 2) = D*n*Real.log n by field_simp]; linarith
  have exponent : (T:ℝ)*(-p/(2*n)) ≤ -(η+2*a)*Real.log n := by
    apply (mul_le_mul_of_nonpos_right lo (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity) : -p/(2*n) ≤ 0)).trans
    unfold D; exact le_of_eq (by field_simp)
  have hit (u) (hu : Inv w (pool c).card b u) (bad : u ∈ (wcDone (n := n))ᶜ) : 1 ≤ (work w u:ℝ) := by
    have nz : work w u ≠ 0 := fun eq => bad (idle hu eq)
    exact_mod_cast (show 1 ≤ work w u by omega)
  have miss := fixedTime (δ := wcδ w) (V := fun u => (work w u:ℝ)) hn (closed hw) start
    (fun _ _ => by positivity) hit (-p/(2*n)) (fun _ hv => drift hw hn hv p hp enough) T
  rw [startWork h rest,Nat.cast_pow,Nat.cast_ofNat] at miss
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.rpow_nonneg np.le _)).mpr
  apply le_trans _ (miss.trans ?_)
  · refine measureReal_mono ?_; intro ω no; exact fun e => no ⟨T,budget,e⟩
  · have l4 : Real.log 4 = 2 * Real.log 2 := by rw [show (4:ℝ) = 2^2 from by norm_num,Real.log_pow]; norm_num
    have eq : (4:ℝ)^w = Real.exp (w*Real.log 4) := by rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<4)]
    rw [Real.logb,←mul_div_assoc] at small; have hsize := (le_div_iff₀ l2).mp small
    rw [eq,l4,←Real.exp_add,Real.rpow_def_of_pos np,Real.exp_le_exp]; nlinarith

end PopRAM.Weights

open PopRAM

theorem solution :
    (∀ C : ℝ, 1 < C → ∀ a η : ℝ, 0 < a → 0 < η → ∃ c : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ w : ℕ, 3 ≤ w →
      (w : ℝ) ≤ a * Real.logb 2 n →
      ∀ (c₀ : Fin n → WCState) (a₀ : Fin n), c₀ a₀ = .lead0 →
        (∀ b, b ≠ a₀ → c₀ b = .free ∨ c₀ b = .X) →
        (2 : ℝ) ^ (w - 1) + (1 - 1 / C) * n ≤ countIn c₀ (· = WCState.free) →
        sched n {ω | ¬ ∃ t : ℕ, (t : ℝ) ≤ c * n * Real.logb 2 n ∧ run (wcδ w) c₀ ω t ∈ wcDone}
            ≤ whpBound n η ∧
        ∀ ω t, run (wcδ w) c₀ ω t ∈ wcDone →
          (∀ k ≤ w - 2, countIn (run (wcδ w) c₀ ω t) (· = WCState.p k 0) = 2 ^ k) ∧
          Silent (wcδ w) (run (wcδ w) c₀ ω t)) ∧
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ w : ℕ, 3 ≤ w →
      c₁ * w ^ 2 ≤ (weightStates w).card ∧ ((weightStates w).card : ℝ) ≤ c₂ * w ^ 2 := ⟨Weights.complete,Weights.cardinal⟩
