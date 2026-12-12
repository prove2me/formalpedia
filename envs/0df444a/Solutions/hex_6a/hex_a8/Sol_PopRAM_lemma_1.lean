-- Prove2me | solution 1 for PopRAM.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-12T15:51:20.949562+00:00
-- url     : https://prove2.me/submissions/81749184-44bd-4628-b6f1-31011e66e09a

import Mathlib
import Definitions.hex_b1.hex_a6.Def_PopRAM_Protocol
import Definitions.hex_54.hex_3b.Def_PopRAM_Epidemic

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
open MeasureTheory
open scoped ENNReal
namespace PopRAM.Infection
open Drift
variable {n : ℕ}

private theorem persists (ω : ℕ → Pair n) (c : Fin n → Bool) {i t : ℕ} (le : i ≤ t)
    (h : ∀ b, run epidemicδ c ω i b = true) : ∀ b, run epidemicδ c ω t b = true := by
  induction t,le using Nat.le_induction with
  | base => exact h
  | succ t _ ih => intro b; simp [run,step,epidemicδ,ih]

private theorem atHit {Q : Type} (δ : Q → Q → Q × Q) (c : Fin n → Q) (S : Set (Fin n → Q)) (ω : ℕ → Pair n)
    {t : ℕ} (h : hit δ c S ω = t) : run δ c ω t ∈ S := by
  obtain ⟨i,le,yes⟩ := (hitBy δ c S ω t).mp h.le
  have rev := (hitBy δ c S ω i).mpr ⟨i,le_rfl,yes⟩
  rw [h,Nat.cast_le] at rev; rwa [le_antisymm rev le]

theorem window (η : ℝ) (hη : 0 < η) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ c₀ : Fin n → Bool,
      countIn c₀ (· = true) = 1 →
      sched n {ω | ¬ ∃ t : ℕ, hit epidemicδ c₀ {c | ∀ b, c b = true} ω = t ∧
          c₁ * n * Real.logb 2 n ≤ t ∧ (t : ℝ) ≤ c₂ * n * Real.logb 2 n} ≤ whpBound n η := by
  obtain ⟨m,hm⟩ := exists_nat_gt (η+2)
  let a := Real.log 2 / 3^m
  let b := 2*(η+3)*Real.log 2 + 1
  have l2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have ap : 0 < a := by unfold a; positivity
  have bp : 0 < b := by unfold b; positivity
  refine ⟨a,b,ap,bp,2,?_⟩
  intro n hn c hc
  have inst := probability hn
  have n2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have np : (0:ℝ) < n := by linarith
  have ln := Real.log_le_log (by norm_num : (0:ℝ) < 2) n2
  let L := ⌊a*n*Real.logb 2 n⌋₊
  let T := ⌈2*(η+3)*n*Real.log n⌉₊
  let S := {c : Fin n → Bool | ∀ i, c i = true}
  let E := event epidemicδ c S L
  let U := event epidemicδ c Sᶜ T
  have budget : (T : ℝ) ≤ b * n * Real.logb 2 n := by
    have hi := Nat.ceil_lt_add_one (show 0 ≤ 2*(η+3)*n*Real.log n by positivity)
    have unit : 1 ≤ (n:ℝ) * (Real.log n / Real.log 2) := one_le_mul_of_one_le_of_one_le (by linarith) ((one_le_div l2).mpr ln)
    unfold T b; rw [Real.logb,add_mul,add_mul,one_mul]
    rw [show 2*(η+3)*Real.log 2*n*(Real.log n / Real.log 2) = 2*(η+3)*n*Real.log n by field_simp]; linarith
  have eb : (sched n).real E ≤ Real.exp (Real.log n * (-(η+1))) := by
    apply (early hn c hc m L).trans
    have e : (L:ℝ) * (3^m / (n:ℝ)) ≤ Real.log n := by
      have h := Nat.floor_le (show 0 ≤ a*n*Real.logb 2 n by rw [Real.logb]; positivity)
      apply (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 3^m / (n:ℝ))).trans
      unfold a; rw [Real.logb]; exact le_of_eq (by field_simp)
    have ex : (n:ℝ)^m = Real.exp (Real.log n * m) := by rw [mul_comm,Real.exp_nat_mul,Real.exp_log np]
    rw [ex,←mul_div_assoc,mul_one,←Real.exp_sub,Real.exp_le_exp]; nlinarith
  have ub : (sched n).real U ≤ Real.exp (Real.log n * (-(η+1))) := by
    apply (late hn c hc T).trans
    have lo : 2*(η+3)*n*Real.log n ≤ T := Nat.le_ceil _
    have e : (T:ℝ) * (-1/(2*(n:ℝ))) ≤ -(η+3)*Real.log n := by
      rw [←mul_div_assoc,div_le_iff₀ (by positivity)]; linarith
    have ex : (n:ℝ)^2 = Real.exp (Real.log n * 2) := by rw [mul_two,Real.exp_add,Real.exp_log np,sq]
    rw [ex,←Real.exp_add,Real.exp_le_exp]; nlinarith
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.rpow_nonneg np.le _)).mpr
  apply le_trans (measureReal_mono (s₂ := E ∪ U) ?_)
  · apply (measureReal_union_le E U).trans
    apply (add_le_add eb ub).trans
    rw [←two_mul,Real.rpow_def_of_pos np]
    apply (mul_le_mul_of_nonneg_right n2 (Real.exp_pos _).le).trans
    conv_lhs => lhs; rw [← Real.exp_log np]
    rw [←Real.exp_add]; exact le_of_eq (by congr 1; ring)
  intro ω bad; by_contra h; rw [Set.mem_union,not_or] at h
  have atT : run epidemicδ c ω T ∈ S := not_not.mp h.2
  have bound := (hitBy epidemicδ c S ω T).mpr ⟨T,le_rfl,atT⟩
  have fin : hit epidemicδ c S ω ≠ ⊤ := ne_top_of_le_ne_top (by simp) bound
  let t := (hit epidemicδ c S ω).toNat
  have eq : hit epidemicδ c S ω = t := (ENat.coe_toNat fin).symm
  rw [eq,Nat.cast_le] at bound
  apply bad; refine ⟨t,eq,?_,(Nat.cast_le.mpr bound).trans budget⟩
  by_contra! earlyTime
  have le : t ≤ L := Nat.le_floor earlyTime.le
  exact h.1 (persists ω c le (atHit epidemicδ c S ω eq))

end PopRAM.Infection

open PopRAM

theorem solution (η : ℝ) (hη : 0 < η) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ c₀ : Fin n → Bool,
      countIn c₀ (· = true) = 1 →
      sched n {ω | ¬ ∃ t : ℕ, hit epidemicδ c₀ {c | ∀ b, c b = true} ω = t ∧
          c₁ * n * Real.logb 2 n ≤ t ∧ (t : ℝ) ≤ c₂ * n * Real.logb 2 n}
        ≤ whpBound n η := Infection.window η hη
