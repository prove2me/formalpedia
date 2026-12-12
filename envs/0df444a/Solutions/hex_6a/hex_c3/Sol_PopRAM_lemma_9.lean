-- Prove2me | solution 1 for PopRAM.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-12T16:04:40.646535+00:00
-- url     : https://prove2.me/submissions/5f1daf06-b01c-448b-8403-e6ede3bee3fa

import Mathlib
import Definitions.hex_b1.hex_a6.Def_PopRAM_Protocol
import Definitions.hex_bd.hex_2f.Def_PopRAM_Duels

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
namespace PopRAM.Duel
open DState Drift
variable {n : ℕ}

abbrev live (c : Fin n → DState) := Finset.univ.filter fun a => isLdr (c a) = true
abbrev size (c : Fin n → DState) := (live c).card
abbrev tick (c : Fin n → DState) (p : Pair n) := step duelδ c p

theorem update (c : Fin n → DState) (p : Pair n) :
    size (tick c p) = if p.val.1 ∈ live c ∧ p.val.2 ∈ live c then size c - 1 else size c := by
  have h := changeCount duelδ c p (fun s => isLdr s = true)
  change size (tick c p) + _ = size c + _ at h
  have e (i) : i ∈ live c ↔ isLdr (c i) = true := by simp [live]
  simp only [e]
  cases a : c p.val.1 <;> cases b : c p.val.2 <;> simp only [a,b,duelδ] at h ⊢
  all_goals try rename_i i j; by_cases ij : i < j <;> by_cases ji : j < i <;> simp [ij,ji,isLdr] at h ⊢ <;> omega
  all_goals simp [isLdr] at h ⊢ <;> omega

theorem separate (c : Fin n → DState) (p : Pair n) (h : p.val.1 ∈ live c ∧ p.val.2 ∈ live c) : 2 ≤ size c := by
  have le := Finset.card_le_card (show {p.val.1,p.val.2} ⊆ live c by
    intro i hi; simp at hi; rcases hi with rfl|rfl; exact h.1; exact h.2)
  simpa [p.property] using le

theorem closed (c : Fin n → DState) (hc : 1 ≤ size c) (p : Pair n) : 1 ≤ size (tick c p) := by
  rw [update]; split
  · rename_i h; have := separate c p h; omega
  · exact hc

private noncomputable def value (n k : ℕ) := denom n * (1 - 1 / (k:ℝ))

private theorem drift (hn : 2 ≤ n) (c : Fin n → DState) (hc : 1 ≤ size c) :
    (∑ p : Pair n, value n (size (tick c p))) ≤ denom n * (value n (size c) - if size c = 1 then 0 else 1) := by
  let k := size c
  let D := value n k - value n (k-1)
  have eq : (∑ p : Pair n, value n (size (tick c p))) = denom n * value n k - ((k*(k-1) : ℕ):ℝ)*D := by
    have base : denom n * value n k = ∑ _ : Pair n, value n k := by simp [denom]
    rw [base,←duelPairs (live c) D,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro p _; rw [update]; unfold D k; split <;> ring
  rw [eq]; change _ ≤ denom n * (value n k - if k = 1 then 0 else 1)
  by_cases h : k = 1
  · simp [h]
  · have hk : 1 < k := lt_of_le_of_ne hc (Ne.symm h)
    have lo : (1:ℝ) < k := by exact_mod_cast hk
    rw [if_neg h,Nat.cast_mul,Nat.cast_sub hk.le,Nat.cast_one]
    have a : (k:ℝ)*(k-1)*D = denom n := by
      unfold D value; rw [Nat.cast_sub hk.le,Nat.cast_one]
      have := sub_pos.mpr lo; have : (0:ℝ) < k := by linarith
      field_simp; ring
    rw [a]; exact le_of_eq (by ring)

theorem time (hn : 2 ≤ n) (c : Fin n → DState) (has : ∃ b, c b = .ldr 1) :
    sched n {ω | hit duelδ c uniqueLeader ω = ⊤} = 0 ∧
    ∫⁻ ω, (hit duelδ c uniqueLeader ω : ℝ≥0∞) ∂sched n ≤ ((1*n*n : ℕ) : ℝ≥0∞) := by
  obtain ⟨b,h⟩ := has
  have initial : 1 ≤ size c := Finset.card_pos.mpr ⟨b,by simp only [live,Finset.mem_filter,Finset.mem_univ,true_and,h]; rfl⟩
  have pos (z : Fin n → DState) (hz : 1 ≤ size z) : 0 ≤ value n (size z) := by
    have k : (1:ℝ) ≤ size z := by exact_mod_cast hz
    exact mul_nonneg (positive hn).le (sub_nonneg.mpr ((div_le_one (by linarith)).mpr k))
  obtain ⟨ok,avg⟩ := expected (δ := duelδ) (S := uniqueLeader) (V := fun z => value n (size z)) hn closed initial pos
    (fun z hz => by
      have d := drift hn z hz
      by_cases e : size z = 1 <;> simp [uniqueLeader,size,live] at d e ⊢ <;> simp [e] at d ⊢ <;> exact d)
  refine ⟨ok,avg.trans ?_⟩
  have bound : value n (size c) ≤ ((1*n*n : ℕ):ℝ) := by
    have u : value n (size c) ≤ denom n := mul_le_of_le_one_right (positive hn).le (sub_le_self _ (by positivity))
    rw [capacity hn] at u; push_cast; linarith
  simpa using ENNReal.ofReal_le_ofReal bound

end PopRAM.Duel

set_option autoImplicit false
namespace PopRAM.Duel
open DState Drift
variable {n : ℕ}

private def mass : DState → ℕ
  | .ldr r => 2^r
  | _ => 0

private theorem pairMass (x y : DState) : mass (duelδ x y).1 + mass (duelδ x y).2 ≤ mass x + mass y := by
  cases x <;> cases y <;> simp only [duelδ] <;> (try split_ifs) <;> simp [mass,pow_succ] <;> try omega
  rename_i i j h₁ h₂
  have : i = j := by omega
  rw [this]; omega

private theorem wealth (c : Fin n → DState) (init : ∀ b, c b = .ldr 1 ∨ c b = .inp) (ω : ℕ → Pair n) (t) :
    ∑ b, mass (run duelδ c ω t b) ≤ n*2 := by
  induction t with
  | zero =>
    have h : ∑ b, mass (c b) ≤ ∑ _b : Fin n, 2 := by
      apply Finset.sum_le_sum; intro b _; rcases init b with e|e <;> simp [e,mass]
    simpa [run] using h
  | succ t ih =>
    rw [run]; have h := effects duelδ (run duelδ c ω t) (ω t) mass
    have m := pairMass (run duelδ c ω t (ω t).val.1) (run duelδ c ω t (ω t).val.2)
    omega

private theorem leaderBound (c : Fin n → DState) (init : ∀ b, c b = .ldr 1 ∨ c b = .inp) (ω : ℕ → Pair n)
    (t b i) (e : run duelδ c ω t b = .ldr i) : i ≤ 1 + Nat.log 2 n := by
  have h := (Finset.single_le_sum (s := Finset.univ) (f := fun j => mass (run duelδ c ω t j))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)).trans (wealth c init ω t)
  rw [e] at h; cases i with
  | zero => omega
  | succ i => simp only [mass,pow_succ] at h; have := Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2^i ≤ n by omega); omega

private theorem chasePair (x y : DState) (i : ℕ) :
    (x = .ldr i → (duelδ x y).1 = .ldr i ∨ (∃ r, i < r ∧ ((duelδ x y).1 = .ldr r ∨ (duelδ x y).2 = .ldr r))) ∧
    (y = .ldr i → (duelδ x y).2 = .ldr i ∨ (∃ r, i < r ∧ ((duelδ x y).1 = .ldr r ∨ (duelδ x y).2 = .ldr r))) := by
  constructor
  · intro e; subst x; cases y <;> simp [duelδ]; all_goals split_ifs <;> simp <;> omega
  · intro e; subst y; cases x <;> simp [duelδ]; all_goals split_ifs <;> simp <;> omega

private theorem chaseStep (c : Fin n → DState) (b : Fin n) (i) (h : c b = .ldr i) (p : Pair n) :
    tick c p b = .ldr i ∨ ∃ d r, i < r ∧ tick c p d = .ldr r := by
  obtain ⟨⟨u,v⟩,ne⟩ := p; change u ≠ v at ne
  have pair := chasePair (c u) (c v) i
  suffices c b = .ldr i → (if b = u then (duelδ (c u) (c v)).1 else if b = v then (duelδ (c u) (c v)).2 else c b) = .ldr i ∨
      ∃ r, i < r ∧ ((duelδ (c u) (c v)).1 = .ldr r ∨ (duelδ (c u) (c v)).2 = .ldr r) by
    rcases this h with a|⟨r,lt,e|e⟩
    · exact .inl a
    · exact .inr ⟨u,r,lt,by simpa [tick,step] using e⟩
    · exact .inr ⟨v,r,lt,by simpa [tick,step,ne.symm] using e⟩
  by_cases x : b = u
  · subst b; simp only [if_true]; exact pair.1
  by_cases y : b = v
  · subst b; simp only [if_neg ne.symm,if_true]; exact pair.2
  · simp [x,y,h]

theorem chase (c : Fin n → DState) (ω : ℕ → Pair n) {s t} (le : s ≤ t) (b i) (h : run duelδ c ω s b = .ldr i) :
    run duelδ c ω t b = .ldr i ∨ ∃ d r, i < r ∧ run duelδ c ω t d = .ldr r := by
  induction t,le using Nat.le_induction with
  | base => exact .inl h
  | succ t _ ih =>
    rcases ih with e|⟨d,r,lt,e⟩
    · exact chaseStep _ _ _ e _
    · right; rcases chaseStep _ _ _ e (ω t) with a|⟨u,k,l,a⟩
      · exact ⟨d,r,lt,a⟩
      · exact ⟨u,k,lt.trans l,a⟩

private theorem followerPair (x y : DState) (i : ℕ) :
    ((duelδ x y).1 = .fol i → x = .fol i ∨ (duelδ x y).2 = .ldr i) ∧
    ((duelδ x y).2 = .fol i → y = .fol i ∨ (duelδ x y).1 = .ldr i) := by
  cases x <;> cases y <;> simp [duelδ] <;> split_ifs <;> simp_all

private theorem followerStep (c : Fin n → DState) (p : Pair n) (b i) (h : tick c p b = .fol i) :
    c b = .fol i ∨ ∃ d, tick c p d = .ldr i := by
  obtain ⟨⟨u,v⟩,ne⟩ := p; change u ≠ v at ne
  have pair := followerPair (c u) (c v) i
  by_cases x : b = u
  · subst b; simp [tick,step] at h; rcases pair.1 h with e|e
    · exact .inl e
    · exact .inr ⟨v,by simpa [tick,step,ne.symm] using e⟩
  by_cases y : b = v
  · subst b; simp [tick,step,ne.symm] at h; rcases pair.2 h with e|e
    · exact .inl e
    · exact .inr ⟨u,by simpa [tick,step] using e⟩
  · left; simpa [tick,step,x,y] using h

theorem above (c : Fin n → DState) (init : ∀ b, c b = .ldr 1 ∨ c b = .inp) (ω : ℕ → Pair n)
    (t b i) (e : run duelδ c ω t b = .fol i) : ∃ a r, i ≤ r ∧ run duelδ c ω t a = .ldr r := by
  induction t with
  | zero => rw [run] at e; rcases init b with h|h <;> rw [h] at e <;> cases e
  | succ t ih =>
    rcases followerStep _ (ω t) b i e with old|⟨d,new⟩
    · obtain ⟨d,r,le,h⟩ := ih old; rcases chaseStep _ d r h (ω t) with a|⟨u,j,lt,a⟩
      · exact ⟨d,r,le,a⟩
      · exact ⟨u,j,le.trans lt.le,a⟩
    · exact ⟨d,i,le_rfl,new⟩

theorem rank (c : Fin n → DState) (init : ∀ b, c b = .ldr 1 ∨ c b = .inp) (ω : ℕ → Pair n)
    (t b i) (e : run duelδ c ω t b = .ldr i ∨ run duelδ c ω t b = .fol i) : i ≤ 1 + Nat.log 2 n := by
  rcases e with h|h
  · exact leaderBound c init ω t b i h
  · obtain ⟨a,r,le,h⟩ := above c init ω t b i h; exact le.trans (leaderBound c init ω t a r h)

end PopRAM.Duel

set_option autoImplicit false
namespace PopRAM.Duel
open DState Drift
variable {n : ℕ}

def Lone (c : Fin n → DState) (a : Fin n) (r : ℕ) := ∀ b i, c b = .ldr i → b = a ∧ i = r

private theorem same (x y : DState) (h : ¬ (isLdr x = true ∧ isLdr y = true)) (i) :
    ((duelδ x y).1 = .ldr i → x = .ldr i) ∧ ((duelδ x y).2 = .ldr i → y = .ldr i) := by
  cases x <;> cases y <;> simp [duelδ,isLdr] at h ⊢ <;> split_ifs <;> simp

private theorem nextLone (c : Fin n → DState) (a r) (one : Lone c a r) (p : Pair n) : Lone (tick c p) a r := by
  obtain ⟨⟨u,v⟩,ne⟩ := p; change u ≠ v at ne
  have unique (b) (e : isLdr (c b) = true) : b = a := by
    cases h : c b with
    | ldr i => exact (one b i h).1
    | fol | inp => simp [h,isLdr] at e
  have disj : ¬ (isLdr (c u) = true ∧ isLdr (c v) = true) := fun h => ne ((unique _ h.1).trans (unique _ h.2).symm)
  intro b i h; apply one b i
  by_cases x : b = u
  · subst b; apply (same _ _ disj i).1; simpa [tick,step] using h
  by_cases y : b = v
  · subst b; apply (same _ _ disj i).2; simpa [tick,step,ne.symm] using h
  simpa [tick,step,x,y] using h

theorem last (c : Fin n → DState) (init : ∀ b, c b = .ldr 1 ∨ c b = .inp) (ω : ℕ → Pair n) (t a r)
    (unique : ∀ b, isLdr (run duelδ c ω t b) = true ↔ b = a) (hr : run duelδ c ω t a = .ldr r) :
    ∀ s b i, (b ≠ a → run duelδ c ω s b = .ldr i → i < r) ∧ (run duelδ c ω s b = .fol i → i ≤ r) := by
  have one : Lone (run duelδ c ω t) a r := by
    intro b i e; have eq := (unique b).mp (by rw [e]; rfl); subst b; exact ⟨rfl,ldr.inj (e.symm.trans hr)⟩
  intro s
  have upper (b i) (h : run duelδ c ω s b = .ldr i) : (b = a ∧ i = r) ∨ i < r := by
    rcases le_total s t with le|le
    · rcases chase c ω le b i h with e|⟨d,j,lt,e⟩
      · exact .inl (one b i e)
      · exact .inr (lt.trans_eq (one d j e).2)
    · left; suffices Lone (run duelδ c ω s) a r from this b i h
      clear h; induction s,le using Nat.le_induction with
      | base => exact one
      | succ s _ ih => exact nextLone _ _ _ ih (ω s)
  intro b i; constructor
  · intro ne h; exact (upper b i h).resolve_left (fun u => ne u.1)
  · intro h; obtain ⟨d,j,le,e⟩ := above c init ω s b i h
    exact le.trans ((upper d j e).elim (fun p => p.2.le) LT.lt.le)

end PopRAM.Duel

open PopRAM

theorem solution :
    ∃ K : ℕ, ∀ n : ℕ, 2 ≤ n → ∀ c₀ : Fin n → DState,
      (∀ b, c₀ b = .ldr 1 ∨ c₀ b = .inp) → (∃ b, c₀ b = .ldr 1) →
      (sched n {ω | hit duelδ c₀ uniqueLeader ω = ⊤} = 0 ∧
        ∫⁻ ω, (hit duelδ c₀ uniqueLeader ω : ℝ≥0∞) ∂(sched n) ≤ ((K * n * n : ℕ) : ℝ≥0∞)) ∧
      (∀ ω t b i, (run duelδ c₀ ω t b = .ldr i ∨ run duelδ c₀ ω t b = .fol i) →
        i ≤ 1 + Nat.log 2 n) ∧
      (∀ ω t (a : Fin n) (r : ℕ), (∀ b, isLdr (run duelδ c₀ ω t b) = true ↔ b = a) →
        run duelδ c₀ ω t a = .ldr r →
        ∀ s (b : Fin n) (r' : ℕ),
          (b ≠ a → run duelδ c₀ ω s b = .ldr r' → r' < r) ∧
          (run duelδ c₀ ω s b = .fol r' → r' ≤ r)) := by
  exact ⟨1,fun n hn c init has => ⟨Duel.time hn c has,Duel.rank c init,Duel.last c init⟩⟩
