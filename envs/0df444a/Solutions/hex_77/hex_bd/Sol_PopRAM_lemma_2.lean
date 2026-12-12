-- Prove2me | solution 1 for PopRAM.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-12T16:20:22.133395+00:00
-- url     : https://prove2.me/submissions/eb699372-beaa-4945-89f8-861529f2a6ba

import Mathlib
import Definitions.hex_b1.hex_a6.Def_PopRAM_Protocol
import Definitions.hex_83.hex_ca.Def_PopRAM_RegInit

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
namespace PopRAM.Allocation
open Drift RIState
variable {n M : ℕ} {p : ℝ} {a : Fin n} {c : Fin n → RIState}

abbrev freeSet (c : Fin n → RIState) := Finset.univ.filter (fun b => c b = .free)
abbrev count (c : Fin n → RIState) (i : ℕ) := countIn c (· = .R i)
abbrev tick (M : ℕ) (c : Fin n → RIState) (q : Pair n) := step (regInitδ M) c q

def index : RIState → ℕ
  | .L i => i
  | _ => 0
abbrev atL (a : Fin n) (c : Fin n → RIState) := index (c a)

structure Inv (M : ℕ) (p : ℝ) (a : Fin n) (c : Fin n → RIState) : Prop where
  leader : c a = .L (atL a c)
  unique : ∀ b i, c b = .L i → b = a
  le : atL a c ≤ M
  supply : (M : ℝ) + p * n ≤ (freeSet c).card + (atL a c : ℝ)
  bits : ∀ i, count c i = if i < atL a c then 1 else 0

theorem initial (h : c a = .L 0) (rest : ∀ b, b ≠ a → c b = .free ∨ c b = .X)
    (s : (M:ℝ) + p*n ≤ countIn c (· = .free)) : Inv M p a c := by
  have z : atL a c = 0 := by simp [atL,index,h]
  refine ⟨by rw [z,h],?_,by rw [z]; omega,by rw [z,Nat.cast_zero,add_zero]; exact s,?_⟩
  · intro b i hb; by_contra ne; rcases rest b ne with e|e <;> rw [e] at hb <;> cases hb
  intro i; rw [z,if_neg (Nat.not_lt_zero _)]
  apply Finset.card_eq_zero.mpr; apply Finset.eq_empty_of_forall_notMem; intro b hb
  have eq := (Finset.mem_filter.mp hb).2
  by_cases ne : b = a
  · subst b; rw [h] at eq; cases eq
  · rcases rest b ne with e|e <;> rw [e] at eq <;> cases eq

theorem Inv.finish (h : Inv M p a c) : c ∈ regInitDone M ↔ atL a c = M := by
  constructor
  · rintro ⟨b,e⟩; have same := h.unique b M e; subst b; exact L.inj (h.leader.symm.trans e)
  · intro e; exact ⟨a,h.leader.trans (congrArg L e)⟩

theorem Inv.post (h : Inv M p a c) (done : c ∈ regInitDone M) :
    (∀ i < M, ∃! b, c b = .R i) ∧ Silent (regInitδ M) c := by
  have eq := h.finish.mp done
  constructor
  · intro i lt; have ct := h.bits i; rw [eq,if_pos lt] at ct
    obtain ⟨b,hb⟩ := Finset.card_eq_one.mp ct
    have iff (d) : c d = .R i ↔ d = b := by
      have := Finset.ext_iff.mp hb d; simpa using this
    exact ⟨b,(iff b).mpr rfl,fun d => (iff d).mp⟩
  intro i j _
  have doneL (b u) (e : c b = .L u) : u = M := by
    have same := h.unique b u e; subst b; exact (L.inj (e.symm.trans h.leader)).trans eq
  cases hi : c i <;> cases hj : c j <;> simp [regInitδ]
  · rw [doneL _ _ hi]
  · rw [doneL _ _ hj]

private theorem change (M : ℕ) (c : Fin n → RIState) (q : Pair n) (A : RIState → Prop) [DecidablePred A] :
    countIn (tick M c q) A + ((if A (c q.1.1) then 1 else 0) + (if A (c q.1.2) then 1 else 0)) =
    countIn c A + ((if A (regInitδ M (c q.1.1) (c q.1.2)).1 then 1 else 0) +
      (if A (regInitδ M (c q.1.1) (c q.1.2)).2 then 1 else 0)) := changeCount _ _ _ _

theorem added (h : Inv M p a c) (q : Pair n) (lt : atL a c < M)
    (ends : (q.val.1 = a ∧ c q.val.2 = .free) ∨ (q.val.2 = a ∧ c q.val.1 = .free)) :
    Inv M p a (tick M c q) ∧ atL a (tick M c q) = atL a c + 1 := by
  have ne := q.property
  have shift : tick M c q a = .L (atL a c + 1) := by
    rcases ends with ⟨e,f⟩|⟨e,f⟩
    · simp [tick,step,e,f,h.leader,regInitδ,lt]
    · have off : a ≠ q.val.1 := by rw [←e]; exact ne.symm
      simp [tick,step,e,f,h.leader,regInitδ,lt,off]
  have ix : atL a (tick M c q) = atL a c+1 := by unfold atL; rw [shift]; rfl
  refine ⟨⟨by rw [ix]; exact shift,?_,by rw [ix]; omega,?_,?_⟩,ix⟩
  · intro b i hb
    unfold tick step at hb; split at hb
    · rename_i same; subst b; rcases ends with ⟨e,f⟩|⟨e,f⟩
      · exact e
      · simp [e,f,h.leader,regInitδ,lt] at hb
    · split at hb
      · rename_i same; subst b; rcases ends with ⟨e,f⟩|⟨e,f⟩
        · simp [e,f,h.leader,regInitδ,lt] at hb
        · exact e
      · exact h.unique _ _ hb
  · have free : (freeSet (tick M c q)).card + 1 = (freeSet c).card := by
      have g := change M c q (· = .free)
      rcases ends with ⟨e,f⟩|⟨e,f⟩ <;> simpa [e,f,h.leader,regInitδ,lt,countIn,freeSet] using g
    have g := h.supply; rw [←free,Nat.cast_add,Nat.cast_one] at g; rw [ix,Nat.cast_succ]; linarith
  · intro j; rw [ix]
    have inc : count (tick M c q) j = count c j + if atL a c = j then 1 else 0 := by
      have g := change M c q (· = .R j)
      rcases ends with ⟨e,f⟩|⟨e,f⟩ <;> simpa [e,f,h.leader,regInitδ,lt,count] using g
    rw [inc,h.bits]; split_ifs <;> omega

private theorem stays (h : Inv M p a c) (q : Pair n)
    (no : ¬(q.val.1 = a ∧ c q.val.2 = .free) ∧ ¬(q.val.2 = a ∧ c q.val.1 = .free)) : tick M c q = c := by
  have eq : regInitδ M (c q.val.1) (c q.val.2) = (c q.val.1,c q.val.2) := by
    cases x : c q.val.1 <;> cases y : c q.val.2 <;> try rfl
    · exact (no.1 ⟨h.unique _ _ x,y⟩).elim
    · exact (no.2 ⟨h.unique _ _ y,x⟩).elim
  funext b; simp only [tick,step,eq]; split_ifs <;> simp_all only

theorem move (h : Inv M p a c) (q : Pair n) :
    Inv M p a (tick M c q) ∧ atL a (tick M c q) = atL a c ∨
    Inv M p a (tick M c q) ∧ atL a (tick M c q) = atL a c + 1 := by
  by_cases stop : atL a c = M
  · have eq := (h.post (h.finish.mpr stop)).2 _ _ q.property
    have keep : tick M c q = c := by funext b; simp only [tick,step,eq]; split_ifs <;> simp_all only
    left; rw [keep]; exact ⟨h,rfl⟩
  by_cases act : (q.val.1 = a ∧ c q.val.2 = .free) ∨ (q.val.2 = a ∧ c q.val.1 = .free)
  · exact .inr (added h q (lt_of_le_of_ne h.le stop) act)
  · rw [stays h q (not_or.mp act)]; exact .inl ⟨h,rfl⟩

theorem closed (c : Fin n → RIState) (h : Inv M p a c) (q : Pair n) : Inv M p a (tick M c q) :=
  (move h q).elim And.left And.left

end PopRAM.Allocation

set_option autoImplicit false
namespace PopRAM.Allocation
open Drift RIState
variable {n M : ℕ} {p : ℝ} {a : Fin n} {c : Fin n → RIState}

private theorem countDrop (h : Inv M p a c) (lt : atL a c < M) (f : ℕ → ℝ) (d : ℝ) (hd : 0 ≤ d)
    (pay : f (atL a c+1) ≤ f (atL a c) - d) :
    (∑ q, f (atL a (tick M c q))) ≤ denom n * f (atL a c) - p*n*d := by
  have dis : ∀ b ∈ ({a} : Finset _), b ∉ freeSet c := by simp [freeSet,h.leader]
  have ne : p*n ≤ (freeSet c).card := by
    have ix : (atL a c:ℝ) ≤ M := by exact_mod_cast lt.le
    linarith [h.supply]
  calc
    _ ≤ ∑ q : Pair n, (f (atL a c) - if q.val.1 ∈ ({a} : Finset _) ∧ q.val.2 ∈ freeSet c then d else 0) := by
      apply Finset.sum_le_sum; intro q _; split
      · rename_i yes; have act : q.val.1 = a ∧ c q.val.2 = .free := by simpa [freeSet] using yes
        rw [(added h q lt (.inl act)).2]; exact pay
      · rcases move h q with ⟨_,e⟩|⟨_,e⟩ <;> rw [e] <;> linarith
    _ = denom n * f (atL a c) - (freeSet c).card*d := by
      rw [Finset.sum_sub_distrib,pairs _ _ dis]; simp [denom]
    _ ≤ _ := sub_le_sub_left (mul_le_mul_of_nonneg_right ne hd) _

private theorem stopped (h : Inv M p a c) (eq : atL a c = M) (f : ℕ → ℝ) (z : f M = 0) :
    (∑ q, f (atL a (tick M c q))) = 0 := by
  apply Finset.sum_eq_zero; intro q _; rcases move h q with ⟨_,e⟩|⟨h',e⟩
  · rw [e,eq,z]
  · have := h'.le; omega

noncomputable def linear (n M : ℕ) (p : ℝ) (i : ℕ) := (n:ℝ)/p * ((M:ℝ) - i)
noncomputable def scale (M i : ℕ) : ℝ := if i = M then 0 else 2^(M-i)

theorem linDrop (hn : 2 ≤ n) (hp : 0 < p) (h : Inv M p a c) :
    (∑ q, linear n M p (atL a (tick M c q))) ≤ denom n * (linear n M p (atL a c) - if atL a c = M then 0 else 1) := by
  by_cases stop : atL a c = M
  · rw [stopped h stop _ (by simp [linear]),stop]; simp [linear]
  have d := countDrop h (lt_of_le_of_ne h.le stop) (linear n M p) (n/p) (by positivity) (by
    unfold linear; rw [Nat.cast_succ]; exact le_of_eq (by ring))
  apply d.trans; rw [if_neg stop,mul_sub,capacity hn]
  apply sub_le_sub_left; rw [show p*n*(n/p) = (n:ℝ)*n by field_simp]; nlinarith

theorem expDrop (hn : 2 ≤ n) (hp : 0 < p) (h : Inv M p a c) :
    (∑ q, scale M (atL a (tick M c q))) ≤ denom n * ((1 + -p/(2*n)) * scale M (atL a c)) := by
  by_cases stop : atL a c = M
  · rw [stopped h stop _ (by simp [scale]),stop]; simp [scale]
  have lt := lt_of_le_of_ne h.le stop
  have s : 0 ≤ scale M (atL a c) := by simp [scale,stop]
  have half : scale M (atL a c+1) ≤ scale M (atL a c) - scale M (atL a c)/2 := by
    unfold scale; rw [if_neg stop,show M-atL a c = M-(atL a c+1)+1 by omega,pow_succ]
    split
    · have : 0 ≤ (2:ℝ)^(M-(atL a c+1)) := by positivity
      linarith
    · linarith
  apply (countDrop h lt (scale M) _ (by positivity) half).trans
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [capacity hn]; field_simp; nlinarith [mul_nonneg (mul_nonneg hp.le np.le) s, mul_nonneg hp.le s]

end PopRAM.Allocation

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
namespace PopRAM.Allocation
open Drift RIState

private theorem real_bound (n M K : ℕ) (hn : 2 ≤ n) (a η p : ℝ) (ha : 0 < a) (hη : 0 < η) (hp : 0 < p)
    (large : 2*(Real.log 2 + η*Real.log 2 / a)/p ≤ K) (bits : a*Real.logb 2 n ≤ M) :
    Real.exp (((K*n*M:ℕ):ℝ) * (-p/(2*n))) * (2:ℝ)^M ≤ (n:ℝ)^(-η) := by
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have l2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have big := mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mp large) (Nat.cast_nonneg (α := ℝ) M)
  have b : a*Real.log n ≤ M * Real.log 2 := by rw [Real.logb,←mul_div_assoc] at bits; exact (div_le_iff₀ l2).mp bits
  have paid : η * Real.log n ≤ η * Real.log 2 / a * M := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ha]; nlinarith [mul_le_mul_of_nonneg_left b hη.le]
  have ex : (2:ℝ)^M = Real.exp (M * Real.log 2) := by rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
  rw [ex,←Real.exp_add,Real.rpow_def_of_pos np,Real.exp_le_exp,Nat.cast_mul,Nat.cast_mul]
  rw [show (K:ℝ)*n*M*(-p/(2*n)) = -(K*p*M)/2 by field_simp]; linarith

theorem allocation (C : ℝ) (hC : 1 < C) (a η : ℝ) (ha : 0 < a) (hη : 0 < η) :
    ∃ K : ℕ, ∀ n : ℕ, 2 ≤ n → ∀ M : ℕ, 1 ≤ M → a * Real.logb 2 n ≤ M →
      ∀ (c₀ : Fin n → RIState) (a₀ : Fin n), c₀ a₀ = .L 0 →
        (∀ b, b ≠ a₀ → c₀ b = .free ∨ c₀ b = .X) →
        (M : ℝ) + (1 - 1 / C) * n ≤ countIn c₀ (· = RIState.free) →
        ∫⁻ ω, (hit (regInitδ M) c₀ (regInitDone M) ω : ℝ≥0∞) ∂(sched n) ≤ ((K * n * M : ℕ) : ℝ≥0∞) ∧
        sched n {ω | ((K * n * M : ℕ) : ℕ∞) < hit (regInitδ M) c₀ (regInitDone M) ω} ≤ whpBound n η ∧
        ∀ ω, hit (regInitδ M) c₀ (regInitDone M) ω ≠ ⊤ →
          (∀ m < M, ∃! b, run (regInitδ M) c₀ ω (hit (regInitδ M) c₀ (regInitDone M) ω).toNat b = .R m) ∧
          Silent (regInitδ M) (run (regInitδ M) c₀ ω (hit (regInitδ M) c₀ (regInitDone M) ω).toNat) := by
  classical
  let p := 1 - 1/C
  have hp : 0 < p := sub_pos.mpr ((div_lt_one (by linarith : 0<C)).mpr hC)
  obtain ⟨K,k⟩ := exists_nat_gt (max (1/p) (2*(Real.log 2 + η*Real.log 2/a)/p))
  obtain ⟨small,large⟩ := max_le_iff.mp k.le
  refine ⟨K,?_⟩; intro n hn M hM bits c b first rest supply
  have start : Inv M p b c := initial first rest supply
  have z : atL b c = 0 := by simp [atL,index,first]
  have inst := probability hn
  refine ⟨?_,?_,?_⟩
  · have pos (u) (h : Inv M p b u) : 0 ≤ linear n M p (atL b u) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast h.le))
    have avg := (expected (δ := regInitδ M) (S := regInitDone M) (V := fun u => linear n M p (atL b u)) hn
      closed start pos (fun u hu => by simp only [hu.finish]; exact linDrop hn hp hu)).2
    have bound : linear n M p (atL b c) ≤ ((K*n*M : ℕ):ℝ) := by
      rw [linear,z,Nat.cast_zero,sub_zero,Nat.cast_mul,Nat.cast_mul,show (n:ℝ)/p = 1/p*n by ring]
      gcongr
    have e := ENNReal.ofReal_le_ofReal bound
    rw [ENNReal.ofReal_natCast] at e
    exact avg.trans (by simpa using e)
  · apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)).mpr
    let S := (regInitDone (n := n) M)ᶜ
    have pos (u) (_ : Inv M p b u) : 0 ≤ scale M (atL b u) := by unfold scale; split <;> positivity
    have high (u) (h : Inv M p b u) (bad : u ∈ S) : 1 ≤ scale M (atL b u) := by
      rw [scale,if_neg (fun e => bad (h.finish.mpr e))]; exact one_le_pow₀ (by norm_num)
    have late := fixedTime (δ := regInitδ M) (S := S) (V := fun u => scale M (atL b u)) hn closed start pos high
      (-p/(2*n)) (fun _ h => expDrop hn hp h) (K*n*M)
    rw [z,scale,if_neg (by omega : 0 ≠ M),Nat.sub_zero] at late
    apply le_trans _ (late.trans (real_bound _ _ _ hn a η p ha hη hp large bits))
    refine measureReal_mono ?_; intro ω h; exact (tailHit _ _ _ ω _).mp h _ le_rfl
  · intro ω fin
    let t := (hit (regInitδ M) c (regInitDone M) ω).toNat
    have eq : hit (regInitδ M) c (regInitDone M) ω = t := (ENat.coe_toNat fin).symm
    obtain ⟨i,le,done⟩ := (hitBy _ _ _ ω t).mp eq.le
    have rev := (hitBy _ _ _ ω i).mpr ⟨i,le_rfl,done⟩; rw [eq,Nat.cast_le] at rev
    rw [le_antisymm le rev] at done
    exact (runInvariant (δ := regInitδ M) closed start ω t).post done

end PopRAM.Allocation

open PopRAM

theorem solution (C : ℝ) (hC : 1 < C) (a η : ℝ) (ha : 0 < a) (hη : 0 < η) :
    ∃ K : ℕ, ∀ n : ℕ, 2 ≤ n → ∀ M : ℕ, 1 ≤ M → a * Real.logb 2 n ≤ M →
      ∀ (c₀ : Fin n → RIState) (a₀ : Fin n), c₀ a₀ = .L 0 →
        (∀ b, b ≠ a₀ → c₀ b = .free ∨ c₀ b = .X) →
        (M : ℝ) + (1 - 1 / C) * n ≤ countIn c₀ (· = RIState.free) →
        ∫⁻ ω, (hit (regInitδ M) c₀ (regInitDone M) ω : ℝ≥0∞) ∂(sched n)
            ≤ ((K * n * M : ℕ) : ℝ≥0∞) ∧
        sched n {ω | ((K * n * M : ℕ) : ℕ∞) < hit (regInitδ M) c₀ (regInitDone M) ω}
            ≤ whpBound n η ∧
        ∀ ω, hit (regInitδ M) c₀ (regInitDone M) ω ≠ ⊤ →
          (∀ m < M, ∃! b, run (regInitδ M) c₀ ω (hit (regInitδ M) c₀ (regInitDone M) ω).toNat b
              = .R m) ∧
          Silent (regInitδ M)
            (run (regInitδ M) c₀ ω (hit (regInitδ M) c₀ (regInitDone M) ω).toNat) := Allocation.allocation C hC a η ha hη
