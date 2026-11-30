-- Prove2me | solution 1 for IntroDelayAMDP.lemma_A_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:24:37.491519+00:00
-- url     : https://prove2.me/submissions/a5431375-5225-4454-9e42-813ab38e1afb

import Mathlib
import Theorems.hex_01.hex_a5.Thm_IntroDelayAMDP_Infra_run_invariants
import Theorems.hex_0b.hex_24.Thm_IntroDelayAMDP_Infra_tape_measurability
import Theorems.hex_67.hex_7b.Thm_IntroDelayAMDP_Infra_traj_condExp
import Theorems.hex_41.hex_29.Thm_IntroDelayAMDP_Infra_trajProb_sums
import Theorems.hex_4f.hex_0c.Thm_IntroDelayAMDP_lemma_A_6
import Theorems.hex_91.hex_22.Thm_IntroDelayAMDP_lemma_A_2
import Theorems.hex_6e.hex_d3.Thm_IntroDelayAMDP_lemma_D_1
import Definitions.hex_0c.hex_a2.Def_IntroDelayAMDP_eventA7

open MeasureTheory IntroDelayAMDP

namespace A7Aux

variable {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A] {H K : ℕ}
  (L : LayeredSpace St H) (P : St → A → St → ℝ) (ℓ : ℕ → St → A → ℝ) (p : AlgParams)
  (ω : Tape St A K H)

theorem active_succ (κ k : ℕ) (s : St) (a : A) (hk : k ≠ κ) :
    (runState L P ℓ p ω (κ + 1)).active k s a ↔ (runState L P ℓ p ω κ).active k s a ∧
      ¬ (runState L P ℓ p ω (κ + 1)).ind k κ s a ∧ (runState L P ℓ p ω κ).w k s a + 1 ≠ p.M := by
  simp only [runState, algStep, if_neg hk, if_true]
  by_cases h : (runState L P ℓ p ω κ).active k s a <;> simp only [h, if_true, if_false] <;> tauto

theorem ind_succ_ne (κ κ' k : ℕ) (s : St) (a : A) (hk : κ' ≠ κ) :
    (runState L P ℓ p ω (κ + 1)).ind k κ' s a ↔ (runState L P ℓ p ω κ).ind k κ' s a := by
  simp only [runState, algStep, if_neg hk]

theorem started_succ_ne (κ κ' : ℕ) (s : St) (a : A) (hk : κ' ≠ κ) :
    (runState L P ℓ p ω (κ + 1)).started κ' s a ↔ (runState L P ℓ p ω κ).started κ' s a := by
  simp only [runState, algStep, if_neg hk]

theorem active_self (κ : ℕ) (s : St) (a : A) :
    (runState L P ℓ p ω (κ + 1)).active κ s a ↔ (runState L P ℓ p ω (κ + 1)).started κ s a := by
  simp only [runState, algStep, if_true]

theorem ind_frozen (κ k : ℕ) (s : St) (a : A) (n : ℕ) :
    (runState L P ℓ p ω (κ + 1 + n)).ind k κ s a ↔ (runState L P ℓ p ω (κ + 1)).ind k κ s a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← add_assoc, ind_succ_ne L P ℓ p ω _ _ _ _ _ (by omega), ih]

theorem started_frozen (κ : ℕ) (s : St) (a : A) (n : ℕ) :
    (runState L P ℓ p ω (κ + 1 + n)).started κ s a ↔ (runState L P ℓ p ω (κ + 1)).started κ s a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← add_assoc, started_succ_ne L P ℓ p ω _ _ _ _ (by omega), ih]

theorem alg1Ind_eq (κ k : ℕ) (s : St) (a : A) (hκ : κ < K) :
    alg1Ind L P ℓ p ω k κ s a ↔ (runState L P ℓ p ω (κ + 1)).ind k κ s a := by
  unfold alg1Ind
  have h := ind_frozen L P ℓ p ω κ k s a (K - κ - 1)
  rwa [show κ + 1 + (K - κ - 1) = K by omega] at h

theorem started_eq (k : ℕ) (s : St) (a : A) (hk : k < K) :
    (runState L P ℓ p ω K).started k s a ↔ (runState L P ℓ p ω (k + 1)).started k s a := by
  have h := started_frozen L P ℓ p ω k s a (K - k - 1)
  rwa [show k + 1 + (K - k - 1) = K by omega] at h

end A7Aux

namespace A7Aux

open Classical

variable {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A] {H K : ℕ}

omit [DecidableEq St] [Nonempty A] in
theorem tape_prob' (K H : ℕ) : IsProbabilityMeasure (tapeMeasure St A K H) := by
  unfold tapeMeasure; infer_instance

attribute [local instance] tape_prob'

theorem measurable_of_fibers {Ω D β : Type*} [Countable D] {m : MeasurableSpace Ω}
    [MeasurableSpace β] (d : Ω → D) (hd : ∀ x, MeasurableSet[m] {ω | d ω = x}) (g : D → β) :
    Measurable[m] (fun ω => g (d ω)) := by
  intro T _
  have : (fun ω => g (d ω)) ⁻¹' T = ⋃ x ∈ g ⁻¹' T, {ω | d ω = x} := by
    ext ω; simp
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) (fun x _ => hd x)

variable (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
  (ℓ : ℕ → St → A → ℝ) (p : AlgParams)

include hP in
theorem state_meas (κ : ℕ) {β : Type*} [MeasurableSpace β] (F : AlgState St A → β) :
    Measurable[tapeFilt St A K H κ] (fun ω => F (runState L P ℓ p ω κ)) := by
  obtain ⟨-, -, hfac, -, -⟩ := Infra.tape_measurability (K := K) L P hP ℓ p
  obtain ⟨D, hD, d, Φ, hd, hΦ⟩ := hfac κ
  have : (fun ω => F (runState L P ℓ p ω κ)) = fun ω => (fun x => F (Φ x)) (d ω) := by
    funext ω; rw [hΦ ω]
  rw [this]; exact measurable_of_fibers (m := tapeFilt St A K H κ) (β := β) d hd (fun x => F (Φ x))

include hP in
theorem state_set (κ : ℕ) (Q : AlgState St A → Prop) :
    MeasurableSet[tapeFilt St A K H κ] {ω | Q (runState L P ℓ p ω κ)} := by
  have := state_meas (K := K) L P hP ℓ p κ (fun σ => decide (Q σ))
  have h2 : {ω : Tape St A K H | Q (runState L P ℓ p ω κ)} =
      (fun ω => decide (Q (runState L P ℓ p ω κ))) ⁻¹' {true} := by ext ω; simp
  rw [h2]; exact this (measurableSet_singleton true)

include hP ℓ p in
theorem filt_le (κ : ℕ) : tapeFilt St A K H κ ≤ (inferInstance : MeasurableSpace (Tape St A K H)) :=
  (Infra.tape_measurability (K := K) L P hP ℓ p).1 κ

include hP ℓ p in
theorem filt_mono (κ κ' : ℕ) (h : κ ≤ κ') : tapeFilt St A K H κ ≤ tapeFilt St A K H κ' :=
  (Infra.tape_measurability (K := K) L P hP ℓ p).2.1 κ κ' h

include hP in
theorem ind_set (k κ : ℕ) (s : St) (a : A) (hκ : κ < K) :
    MeasurableSet[tapeFilt St A K H (κ + 1)] {ω | alg1Ind L P ℓ p ω k κ s a} := by
  have : {ω : Tape St A K H | alg1Ind L P ℓ p ω k κ s a} =
      {ω | (fun σ : AlgState St A => σ.ind k κ s a) (runState L P ℓ p ω (κ + 1))} := by
    ext ω; exact alg1Ind_eq L P ℓ p ω κ k s a hκ
  rw [this]; exact state_set L P hP ℓ p (κ + 1) (fun σ => σ.ind k κ s a)

include hP in
theorem traj_set (κ i : ℕ) (x : St × A) :
    MeasurableSet[tapeFilt St A K H (κ + 1)] {ω | alg1Traj L P ℓ p ω κ i = x} :=
  (Infra.tape_measurability (K := K) L P hP ℓ p).2.2.2.1 κ i x

include hP in
theorem policy_meas (k : ℕ) (s : St) (a : A) :
    Measurable[tapeFilt St A K H k] (fun ω => alg1Policy L P ℓ p ω k s a) :=
  state_meas L P hP ℓ p k (fun σ => expPolicy p.eta σ.cumG s a)

omit [Fintype St] [DecidableEq St] in
theorem expPolicy_pos (η : ℝ) (G : St → A → ℝ) (s : St) (a : A) : 0 < expPolicy η G s a := by
  unfold expPolicy
  exact div_pos (Real.exp_pos _) (Finset.sum_pos (fun a _ => Real.exp_pos _) Finset.univ_nonempty)

include hP in
/-- ambient measurability of the acceptance probability along the trajectory -/
theorem accProb_meas (k κ : ℕ) (h : ℕ) :
    Measurable (fun ω : Tape St A K H => accProb (alg1Policy L P ℓ p ω k) (alg1Policy L P ℓ p ω κ)
      (fun i : Fin (h + 1) => alg1Traj L P ℓ p ω κ i)) := by
  have hpol : ∀ j s a, Measurable (fun ω : Tape St A K H => alg1Policy L P ℓ p ω j s a) :=
    fun j s a => (policy_meas L P hP ℓ p j s a).mono (filt_le L P hP ℓ p j) le_rfl
  have hset : ∀ t : Fin (h + 1) → St × A,
      MeasurableSet {ω : Tape St A K H | (fun i : Fin (h + 1) => alg1Traj L P ℓ p ω κ i) = t} := by
    intro t
    have : {ω : Tape St A K H | (fun i : Fin (h + 1) => alg1Traj L P ℓ p ω κ i) = t} =
        ⋂ i : Fin (h + 1), {ω | alg1Traj L P ℓ p ω κ i = t i} := by
      ext ω; simp [funext_iff]
    rw [this]
    exact MeasurableSet.iInter fun i =>
      (filt_le L P hP ℓ p (κ + 1)) _ (traj_set L P hP ℓ p κ i (t i))
  have heq : (fun ω : Tape St A K H => accProb (alg1Policy L P ℓ p ω k) (alg1Policy L P ℓ p ω κ)
      (fun i : Fin (h + 1) => alg1Traj L P ℓ p ω κ i)) = fun ω => ∑ t : Fin (h + 1) → St × A,
        (if (fun i : Fin (h + 1) => alg1Traj L P ℓ p ω κ i) = t then (1:ℝ) else 0) *
          accProb (alg1Policy L P ℓ p ω k) (alg1Policy L P ℓ p ω κ) t := by
    funext ω
    rw [Finset.sum_eq_single (fun i : Fin (h + 1) => alg1Traj L P ℓ p ω κ i)]
    · simp
    · intro t _ ht; rw [if_neg (Ne.symm ht)]; ring
    · simp
  rw [heq]
  refine Finset.measurable_sum _ fun t _ => ?_
  refine (Measurable.ite (hset t) measurable_const measurable_const).mul ?_
  unfold accProb
  refine measurable_const.mul (Finset.measurable_prod _ fun i _ => ?_)
  exact (hpol k _ _).div (hpol κ _ _)

end A7Aux

namespace A7Aux

open Classical

variable {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A] {H K : ℕ}
variable (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
  (ℓ : ℕ → St → A → ℝ) (p : AlgParams)

attribute [local instance] tape_prob'

def Att (k : ℕ) (s : St) (a : A) (κ : ℕ) : Set (Tape St A K H) :=
  {ω | (runState L P ℓ p ω κ).active k s a}

noncomputable def AlphaB (k : ℕ) (s : St) (a : A) (κ : ℕ) (ω : Tape St A K H) : ℝ :=
  (if alg1Traj L P ℓ p ω κ (L.layer s) = (s, a) then 1 else 0) *
    accProb (alg1Policy L P ℓ p ω k) (alg1Policy L P ℓ p ω κ)
      (fun i : Fin (L.layer s + 1) => alg1Traj L P ℓ p ω κ i)

omit [Fintype St] [DecidableEq St] in
theorem expPolicy_isPolicy (η : ℝ) (G : St → A → ℝ) : IsPolicy (expPolicy η G) := by
  intro s
  have hpos : 0 < ∑ a', Real.exp (-η * G s a') :=
    Finset.sum_pos (fun a _ => Real.exp_pos _) Finset.univ_nonempty
  refine ⟨fun a => div_nonneg (Real.exp_pos _).le hpos.le, ?_⟩
  unfold expPolicy
  rw [← Finset.sum_div, div_self hpos.ne']

omit [Nonempty A] in
include hP in
theorem trajProb_nonneg (π : St → A → ℝ) (hπ : IsPolicy π) {h : ℕ} (t : Fin (h + 1) → St × A) :
    0 ≤ trajProb L P π t := by
  unfold trajProb
  refine mul_nonneg (mul_nonneg (by split_ifs <;> norm_num) ?_) ?_
  · exact Finset.prod_nonneg fun i _ => hP.1 _ _ _
  · exact Finset.prod_nonneg fun i _ => (hπ _).1 _

omit [Nonempty A] in
include hP in
theorem occ_bounds (π : St → A → ℝ) (hπ : IsPolicy π) (s : St) (a : A) :
    0 ≤ occ L P π s a ∧ occ L P π s a ≤ 1 := by
  have hs := (Infra.trajProb_sums L P hP π hπ).2.1 (L.layer s) (L.layer_lt s) s a rfl
  have ht := (Infra.trajProb_sums L P hP π hπ).1 (L.layer s) (L.layer_lt s)
  rw [← hs]
  constructor
  · exact Finset.sum_nonneg fun t _ =>
      mul_nonneg (trajProb_nonneg L P hP π hπ t) (by split_ifs <;> norm_num)
  · rw [← ht]
    apply Finset.sum_le_sum; intro t _
    have := trajProb_nonneg L P hP π hπ t
    split_ifs <;> nlinarith

include hP in
theorem occ_meas (k : ℕ) (s : St) (a : A) :
    Measurable[tapeFilt St A K H k] (fun ω => occ L P (alg1Policy L P ℓ p ω k) s a) :=
  state_meas L P hP ℓ p k (fun σ => occ L P (expPolicy p.eta σ.cumG) s a)

include hP in
/-- One attempt finishes the estimate with probability at least `ρ/2` on an event of the past. -/
theorem step_prob (hγ : 0 ≤ p.gamma ∧ p.gamma ≤ 1) (κ : ℕ) (hκ : κ < K)
    (h1 : ∀ k s a, ∀ ω ∈ Att (K := K) L P ℓ p k s a κ,
      accProb (alg1Policy L P ℓ p ω k) (alg1Policy L P ℓ p ω κ)
        (fun i : Fin (L.layer s + 1) => alg1Traj L P ℓ p ω κ i) ≤ Real.exp (1 / 4) / 2)
    (h2 : ∀ k s a, (tapeMeasure St A K H)[(Att L P ℓ p k s a κ).indicator (AlphaB L P ℓ p k s a κ) |
        tapeFilt St A K H κ] =ᵐ[tapeMeasure St A K H]
          (Att L P ℓ p k s a κ).indicator (fun ω => occ L P (alg1Policy L P ℓ p ω k) s a / 2))
    (h3 : ∀ (J : Finset (ℕ × St × A)) (b : ℕ × St × A → Bool),
          (tapeMeasure St A K H)[(⋂ i ∈ J, Att L P ℓ p i.1 i.2.1 i.2.2 κ).indicator (fun ω => ∏ i ∈ J,
              if (alg1Ind L P ℓ p ω i.1 κ i.2.1 i.2.2 ↔ b i = true) then (1 : ℝ) else 0) |
            tapeFilt St A K H κ ⊔
              MeasurableSpace.comap (fun ω => alg1Traj L P ℓ p ω κ) (⊤ : MeasurableSpace (ℕ → St × A))]
          =ᵐ[tapeMeasure St A K H] (⋂ i ∈ J, Att L P ℓ p i.1 i.2.1 i.2.2 κ).indicator
            (fun ω => ∏ i ∈ J,
              if b i = true then p.gamma + (1 - p.gamma) * AlphaB L P ℓ p i.1 i.2.1 i.2.2 κ ω
              else 1 - (p.gamma + (1 - p.gamma) * AlphaB L P ℓ p i.1 i.2.1 i.2.2 κ ω)))
    (k : ℕ) (s : St) (a : A) (E : Set (Tape St A K H)) (hE : MeasurableSet[tapeFilt St A K H κ] E)
    (hEatt : E ⊆ Att L P ℓ p k s a κ) (ρ : ℝ) (hρ2 : ρ ≤ 2)
    (hρ : ∀ ω ∈ E, ρ ≤ occ L P (alg1Policy L P ℓ p ω k) s a) :
    ρ / 2 * (tapeMeasure St A K H).real E ≤
      (tapeMeasure St A K H).real (E ∩ {ω | alg1Ind L P ℓ p ω k κ s a}) := by
  set μ := tapeMeasure St A K H with hμ
  have hle := filt_le L P hP ℓ p (K := K)
  have hG : (tapeFilt St A K H κ ⊔ MeasurableSpace.comap (fun ω => alg1Traj L P ℓ p ω κ) (⊤ : MeasurableSpace (ℕ → St × A))) ≤ (inferInstance : MeasurableSpace (Tape St A K H)) := by
    by_contra hn
    have h0 := h3 ∅ (fun _ => true)
    simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ, Finset.prod_empty,
      Set.indicator_univ, IsEmpty.forall_iff, Set.iInter_true] at h0
    simp only [condExp_of_not_le hn] at h0
    obtain ⟨ω, hω⟩ := h0.exists
    simp at hω
  have hEm : MeasurableSet E := hle κ _ hE
  have hEG : MeasurableSet[(tapeFilt St A K H κ ⊔ MeasurableSpace.comap (fun ω => alg1Traj L P ℓ p ω κ) (⊤ : MeasurableSpace (ℕ → St × A)))] E := (le_sup_left : tapeFilt St A K H κ ≤ (tapeFilt St A K H κ ⊔ MeasurableSpace.comap (fun ω => alg1Traj L P ℓ p ω κ) (⊤ : MeasurableSpace (ℕ → St × A)))) _ hE
  have hAttm : MeasurableSet[tapeFilt St A K H κ] (Att (K := K) L P ℓ p k s a κ) :=
    state_set L P hP ℓ p κ (fun σ => σ.active k s a)
  have hindm : MeasurableSet {ω : Tape St A K H | alg1Ind L P ℓ p ω k κ s a} :=
    hle (κ + 1) _ (ind_set L P hP ℓ p k κ s a hκ)
  -- the singleton form of h3
  have h3' : μ[(Att L P ℓ p k s a κ).indicator
      (fun ω => if alg1Ind L P ℓ p ω k κ s a then (1:ℝ) else 0) | (tapeFilt St A K H κ ⊔ MeasurableSpace.comap (fun ω => alg1Traj L P ℓ p ω κ) (⊤ : MeasurableSpace (ℕ → St × A)))] =ᵐ[μ]
      (Att L P ℓ p k s a κ).indicator (fun ω => p.gamma + (1 - p.gamma) * AlphaB L P ℓ p k s a κ ω) := by
    have h := h3 {(k, s, a)} (fun _ => true)
    simp only [Finset.mem_singleton, Set.iInter_iInter_eq_left, Finset.prod_singleton,
      iff_true, if_true] at h
    exact h
  -- integrability
  have hvis : ∀ ω : Tape St A K H, 0 ≤ (if alg1Traj L P ℓ p ω κ (L.layer s) = (s, a) then (1:ℝ) else 0)
      ∧ (if alg1Traj L P ℓ p ω κ (L.layer s) = (s, a) then (1:ℝ) else 0) ≤ 1 := by
    intro ω; split_ifs <;> norm_num
  have hαnn : ∀ ω : Tape St A K H, 0 ≤ accProb (alg1Policy L P ℓ p ω k) (alg1Policy L P ℓ p ω κ)
      (fun i : Fin (L.layer s + 1) => alg1Traj L P ℓ p ω κ i) := by
    intro ω; unfold accProb alg1Policy
    exact mul_nonneg (by norm_num) (Finset.prod_nonneg fun i _ =>
      (div_pos (expPolicy_pos _ _ _ _) (expPolicy_pos _ _ _ _)).le)
  have hαbm : Measurable (AlphaB (K := K) L P ℓ p k s a κ) := by
    unfold AlphaB
    exact (Measurable.ite (hle (κ + 1) _ (traj_set L P hP ℓ p κ (L.layer s) (s, a)))
      measurable_const measurable_const).mul (accProb_meas L P hP ℓ p k κ (L.layer s))
  have hIαb : Integrable ((Att (K := K) L P ℓ p k s a κ).indicator (AlphaB L P ℓ p k s a κ)) μ := by
    refine Integrable.of_bound ((hαbm.indicator (hle κ _ hAttm)).aestronglyMeasurable)
      (Real.exp (1 / 4) / 2) (Filter.Eventually.of_forall fun ω => ?_)
    by_cases hω : ω ∈ Att (K := K) L P ℓ p k s a κ
    · rw [Set.indicator_of_mem hω, Real.norm_eq_abs, AlphaB,
        abs_of_nonneg (mul_nonneg (hvis ω).1 (hαnn ω))]
      calc _ ≤ 1 * Real.exp (1 / 4) / 2 := by
            rw [mul_div_assoc]
            exact mul_le_mul (hvis ω).2 (h1 k s a ω hω) (hαnn ω) (by norm_num)
        _ = _ := by ring
    · rw [Set.indicator_of_notMem hω]; simp; positivity
  have hIf : Integrable ((Att (K := K) L P ℓ p k s a κ).indicator
      (fun ω => if alg1Ind L P ℓ p ω k κ s a then (1:ℝ) else 0)) μ := by
    refine Integrable.of_bound (((Measurable.ite hindm measurable_const measurable_const).indicator
      (hle κ _ hAttm)).aestronglyMeasurable) 1 (Filter.Eventually.of_forall fun ω => ?_)
    by_cases hω : ω ∈ Att (K := K) L P ℓ p k s a κ
    · rw [Set.indicator_of_mem hω]; split_ifs <;> simp
    · rw [Set.indicator_of_notMem hω]; simp
  have hocc_m : Measurable (fun ω : Tape St A K H => occ L P (alg1Policy L P ℓ p ω k) s a) :=
    (occ_meas L P hP ℓ p k s a).mono (hle k) le_rfl
  have hocc_b : ∀ ω : Tape St A K H, 0 ≤ occ L P (alg1Policy L P ℓ p ω k) s a ∧
      occ L P (alg1Policy L P ℓ p ω k) s a ≤ 1 :=
    fun ω => occ_bounds L P hP _ (expPolicy_isPolicy _ _) s a
  -- the integral of αb over E
  have hαE : ρ / 2 * μ.real E ≤ ∫ ω in E, AlphaB L P ℓ p k s a κ ω ∂μ := by
    have e1 : ∫ ω in E, AlphaB L P ℓ p k s a κ ω ∂μ =
        ∫ ω in E, (Att (K := K) L P ℓ p k s a κ).indicator (AlphaB L P ℓ p k s a κ) ω ∂μ :=
      setIntegral_congr_fun hEm fun ω hω => (Set.indicator_of_mem (hEatt hω) _).symm
    have e2 := setIntegral_condExp (hle κ) hIαb hE (μ := μ)
    have e3 : ∫ ω in E, μ[(Att (K := K) L P ℓ p k s a κ).indicator (AlphaB L P ℓ p k s a κ) |
        tapeFilt St A K H κ] ω ∂μ = ∫ ω in E, occ L P (alg1Policy L P ℓ p ω k) s a / 2 ∂μ := by
      rw [setIntegral_congr_ae hEm ((h2 k s a).mono fun ω hω _ => hω)]
      exact setIntegral_congr_fun hEm fun ω hω => Set.indicator_of_mem (hEatt hω) _
    rw [e1, ← e2, e3]
    have hint : IntegrableOn (fun ω => occ L P (alg1Policy L P ℓ p ω k) s a / 2) E μ := by
      refine (Integrable.of_bound (hocc_m.div_const 2).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω => ?_)).integrableOn
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(hocc_b ω).1])]; linarith [(hocc_b ω).2]
    have := setIntegral_ge_of_const_le_real (c := ρ / 2) hEm (measure_ne_top μ E)
      (fun ω hω => by show ρ / 2 ≤ occ L P (alg1Policy L P ℓ p ω k) s a / 2; linarith [hρ ω hω]) hint
    linarith [this]
  have hαint : IntegrableOn (AlphaB (K := K) L P ℓ p k s a κ) E μ :=
    (hIαb.integrableOn).congr_fun (fun ω hω => Set.indicator_of_mem (hEatt hω) _) hEm
  have hfE : μ.real (E ∩ {ω | alg1Ind L P ℓ p ω k κ s a}) = ∫ ω in E, (Att (K := K) L P ℓ p k s a κ).indicator
      (fun ω => if alg1Ind L P ℓ p ω k κ s a then (1:ℝ) else 0) ω ∂μ := by
    rw [setIntegral_congr_fun hEm (g := {ω | alg1Ind L P ℓ p ω k κ s a}.indicator (fun _ => (1:ℝ)))
      (fun ω hω => by rw [Set.indicator_of_mem (hEatt hω), Set.indicator_apply]; rfl)]
    rw [setIntegral_indicator hindm, setIntegral_const, smul_eq_mul, mul_one]
  have hcond : ∫ ω in E, (Att (K := K) L P ℓ p k s a κ).indicator
      (fun ω => if alg1Ind L P ℓ p ω k κ s a then (1:ℝ) else 0) ω ∂μ =
      p.gamma * μ.real E + (1 - p.gamma) * ∫ ω in E, AlphaB L P ℓ p k s a κ ω ∂μ := by
    rw [← setIntegral_condExp hG hIf hEG, setIntegral_congr_ae hEm (h3'.mono fun ω hω _ => hω),
      setIntegral_congr_fun hEm (fun ω hω => Set.indicator_of_mem (hEatt hω) _),
      integral_add (integrableOn_const (C := p.gamma) (measure_ne_top μ E)) (hαint.const_mul _), integral_const_mul,
      setIntegral_const, smul_eq_mul, mul_comm (μ.real E)]
  rw [hfE, hcond]
  have hμE : 0 ≤ μ.real E := measureReal_nonneg
  nlinarith [mul_le_mul_of_nonneg_left hαE (by linarith : 0 ≤ 1 - p.gamma), mul_nonneg hγ.1 hμE]

end A7Aux

namespace A7Aux

open Classical

variable {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A] {H K : ℕ}
variable (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
  (ℓ : ℕ → St → A → ℝ) (p : AlgParams)

attribute [local instance] tape_prob'

def A6Hyp (κ : ℕ) : Prop :=
  (∀ k s a, ∀ ω ∈ Att (K := K) L P ℓ p k s a κ,
      accProb (alg1Policy L P ℓ p ω k) (alg1Policy L P ℓ p ω κ)
        (fun i : Fin (L.layer s + 1) => alg1Traj L P ℓ p ω κ i) ≤ Real.exp (1 / 4) / 2) ∧
  (∀ k s a, (tapeMeasure St A K H)[(Att L P ℓ p k s a κ).indicator (AlphaB L P ℓ p k s a κ) |
        tapeFilt St A K H κ] =ᵐ[tapeMeasure St A K H]
          (Att L P ℓ p k s a κ).indicator (fun ω => occ L P (alg1Policy L P ℓ p ω k) s a / 2)) ∧
  (∀ (J : Finset (ℕ × St × A)) (b : ℕ × St × A → Bool),
          (tapeMeasure St A K H)[(⋂ i ∈ J, Att L P ℓ p i.1 i.2.1 i.2.2 κ).indicator (fun ω => ∏ i ∈ J,
              if (alg1Ind L P ℓ p ω i.1 κ i.2.1 i.2.2 ↔ b i = true) then (1 : ℝ) else 0) |
            tapeFilt St A K H κ ⊔
              MeasurableSpace.comap (fun ω => alg1Traj L P ℓ p ω κ) (⊤ : MeasurableSpace (ℕ → St × A))]
          =ᵐ[tapeMeasure St A K H] (⋂ i ∈ J, Att L P ℓ p i.1 i.2.1 i.2.2 κ).indicator
            (fun ω => ∏ i ∈ J,
              if b i = true then p.gamma + (1 - p.gamma) * AlphaB L P ℓ p i.1 i.2.1 i.2.2 κ ω
              else 1 - (p.gamma + (1 - p.gamma) * AlphaB L P ℓ p i.1 i.2.1 i.2.2 κ ω)))

include hP in
theorem step_prob' (hγ : 0 ≤ p.gamma ∧ p.gamma ≤ 1) (κ : ℕ) (hκ : κ < K)
    (hA : A6Hyp (K := K) L P ℓ p κ)
    (k : ℕ) (s : St) (a : A) (E : Set (Tape St A K H)) (hE : MeasurableSet[tapeFilt St A K H κ] E)
    (hEatt : E ⊆ Att L P ℓ p k s a κ) (ρ : ℝ) (hρ2 : ρ ≤ 2)
    (hρ : ∀ ω ∈ E, ρ ≤ occ L P (alg1Policy L P ℓ p ω k) s a) :
    ρ / 2 * (tapeMeasure St A K H).real E ≤
      (tapeMeasure St A K H).real (E ∩ {ω | alg1Ind L P ℓ p ω k κ s a}) :=
  step_prob L P hP ℓ p hγ κ hκ hA.1 hA.2.1 hA.2.2 k s a E hE hEatt ρ hρ2 hρ

def Surv (k : ℕ) (s : St) (a : A) (n : ℕ) : Set (Tape St A K H) :=
  {ω | ∀ i < n, (runState L P ℓ p ω (k + 1 + i)).active k s a ∧ ¬ alg1Ind L P ℓ p ω k (k + 1 + i) s a}

include hP in
theorem surv_set (k : ℕ) (s : St) (a : A) (n : ℕ) (hn : k + n < K) :
    MeasurableSet[tapeFilt St A K H (k + 1 + n)] (Surv (K := K) L P ℓ p k s a n) := by
  have : Surv (K := K) L P ℓ p k s a n = ⋂ i ∈ Finset.range n,
      ({ω | (runState L P ℓ p ω (k + 1 + i)).active k s a} ∩
        {ω | alg1Ind L P ℓ p ω k (k + 1 + i) s a}ᶜ) := by
    ext ω; simp [Surv]
  rw [this]
  refine Finset.measurableSet_biInter _ fun i hi => ?_
  have hi' : i < n := Finset.mem_range.1 hi
  refine MeasurableSet.inter ?_ (MeasurableSet.compl ?_)
  · exact filt_mono L P hP ℓ p (k + 1 + i) _ (by omega) _
      (state_set L P hP ℓ p _ (fun σ => σ.active k s a))
  · exact filt_mono L P hP ℓ p (k + 1 + i + 1) _ (by omega) _
      (ind_set L P hP ℓ p k (k + 1 + i) s a (by omega))

include hP in
theorem survival (hγ : 0 ≤ p.gamma ∧ p.gamma ≤ 1) (hA : ∀ κ < K, A6Hyp (K := K) L P ℓ p κ)
    (k : ℕ) (s : St) (a : A) (E0 : Set (Tape St A K H))
    (hE0 : MeasurableSet[tapeFilt St A K H (k + 1)] E0)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ2 : ρ ≤ 2)
    (hρ : ∀ ω ∈ E0, ρ ≤ occ L P (alg1Policy L P ℓ p ω k) s a) :
    ∀ n, k + n < K → (tapeMeasure St A K H).real (E0 ∩ Surv (K := K) L P ℓ p k s a n) ≤
      (1 - ρ / 2) ^ n * (tapeMeasure St A K H).real E0 := by
  intro n
  induction n with
  | zero => intro _; simp [Surv]
  | succ n ih =>
    intro hn
    have ih' := ih (by omega)
    have hFm : MeasurableSet[tapeFilt St A K H (k + 1 + n)]
        (E0 ∩ Surv (K := K) L P ℓ p k s a n ∩ Att (K := K) L P ℓ p k s a (k + 1 + n)) :=
      ((filt_mono L P hP ℓ p (k + 1) _ (by omega) _ hE0).inter
        (surv_set L P hP ℓ p k s a n (by omega))).inter
        (state_set L P hP ℓ p _ (fun σ => σ.active k s a))
    have hstep := step_prob' L P hP ℓ p hγ (k + 1 + n) (by omega) (hA _ (by omega)) k s a _ hFm
      Set.inter_subset_right ρ hρ2 (fun ω hω => hρ ω hω.1.1)
    have heq : E0 ∩ Surv (K := K) L P ℓ p k s a (n + 1) =
        (E0 ∩ Surv (K := K) L P ℓ p k s a n ∩ Att (K := K) L P ℓ p k s a (k + 1 + n)) \
          {ω | alg1Ind L P ℓ p ω k (k + 1 + n) s a} := by
      ext ω; simp only [Surv, Set.mem_inter_iff, Set.mem_diff, Set.mem_setOf_eq, Att]
      constructor
      · rintro ⟨h0, h⟩
        exact ⟨⟨⟨h0, fun i hi => h i (by omega)⟩, (h n (by omega)).1⟩, (h n (by omega)).2⟩
      · rintro ⟨⟨⟨h0, h⟩, hact⟩, hind⟩
        refine ⟨h0, fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact h i hi
        · exact ⟨hact, hind⟩
    have hkn : k + 1 + n < K := by omega
    have hindm : MeasurableSet {ω | alg1Ind L P ℓ p ω k (k + 1 + n) s a} :=
      filt_le (K := K) L P hP ℓ p (k + 1 + n + 1) _ (ind_set (K := K) L P hP ℓ p k (k + 1 + n) s a hkn)
    have hsplit := measureReal_inter_add_sdiff (μ := tapeMeasure St A K H)
      (s := E0 ∩ Surv (K := K) L P ℓ p k s a n ∩ Att (K := K) L P ℓ p k s a (k + 1 + n)) hindm
    have hFle : (tapeMeasure St A K H).real
        (E0 ∩ Surv (K := K) L P ℓ p k s a n ∩ Att (K := K) L P ℓ p k s a (k + 1 + n)) ≤
        (tapeMeasure St A K H).real (E0 ∩ Surv (K := K) L P ℓ p k s a n) :=
      measureReal_mono Set.inter_subset_left
    rw [heq, pow_succ]
    have h1 : 0 ≤ 1 - ρ / 2 := by linarith
    have h2 := mul_le_mul_of_nonneg_left (hFle.trans ih') h1
    nlinarith

theorem active_down (ω : Tape St A K H) (k κ : ℕ) (s : St) (a : A) (hk : k < κ) :
    ∀ d, κ + d < K → (runState L P ℓ p ω (κ + d)).active k s a →
      (runState L P ℓ p ω κ).active k s a ∧ ∀ e < d, ¬ alg1Ind L P ℓ p ω k (κ + e) s a := by
  intro d
  induction d with
  | zero => intro _ h; exact ⟨h, fun e he => absurd he (Nat.not_lt_zero _)⟩
  | succ d ih =>
    intro hd h
    rw [← add_assoc, active_succ L P ℓ p ω (κ + d) k s a (by omega)] at h
    obtain ⟨hih1, hih2⟩ := ih (by omega) h.1
    refine ⟨hih1, fun e he => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 he with he | rfl
    · exact hih2 e he
    · rw [alg1Ind_eq L P ℓ p ω _ k s a (by omega)]; exact h.2.1

include hP in
theorem good_set (j κ : ℕ) (h : j ≤ κ) :
    MeasurableSet[tapeFilt St A K H κ] (goodEvent K L P ℓ p j) := by
  have : goodEvent K L P ℓ p j = ⋂ j' ∈ Finset.range (j + 1),
      {ω | (fun σ : AlgState St A => P ∈ confSet L p.beta σ.obs) (runState L P ℓ p ω j')} := by
    ext ω; simp [goodEvent, alg1Conf]
  rw [this]
  exact Finset.measurableSet_biInter _ fun j' hj' =>
    filt_mono L P hP ℓ p j' κ (by simp at hj'; omega) _ (state_set L P hP ℓ p j' (fun σ : AlgState St A => P ∈ confSet L p.beta σ.obs))

theorem qlow_le_occ (ω : Tape St A K H) (k : ℕ) (s : St) (a : A)
    (hc : P ∈ alg1Conf L P ℓ p ω k) :
    alg1QLow L P ℓ p ω k s a ≤ occ L P (alg1Policy L P ℓ p ω k) s a := by
  unfold alg1QLow qLow
  refine ciInf_le ⟨0, ?_⟩ (⟨P, hc⟩ : alg1Conf L P ℓ p ω k)
  rintro _ ⟨P', rfl⟩
  exact (occ_bounds L P'.1 P'.2.1 _ (expPolicy_isPolicy _ _) s a).1

/-- the M-cap failure set inclusion -/
theorem mcap_subset (hM : 1 ≤ p.M) (hν : 0 ≤ p.nu) (k : ℕ) (s : St) (a : A)
    (hkM : k + p.M < K) (ω : Tape St A K H) (hst : (runState L P ℓ p ω K).started k s a)
    (hcard : ((Finset.range K).filter (fun κ => alg1Ind L P ℓ p ω k κ s a)).card ≠ 1) :
    ω ∈ Surv (K := K) L P ℓ p k s a p.M := by
  have inv := Infra.run_invariants L P ℓ p hM hν ω
  have h0 : ((Finset.range K).filter (fun κ => alg1Ind L P ℓ p ω k κ s a)).card = 0 := by
    have := inv.2.2.2.2.2.1 k s a; omega
  have hno : ∀ κ < K, ¬ alg1Ind L P ℓ p ω k κ s a := by
    intro κ hκ
    have := Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 h0)
    exact this (Finset.mem_range.2 hκ)
  have hact : ∀ i, i < p.M → (runState L P ℓ p ω (k + 1 + i)).active k s a := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [add_zero, active_self, ← started_eq L P ℓ p ω k s a (by omega)]; exact hst
    | succ i ih =>
      intro hi
      have hai := ih (by omega)
      have hw := (inv.1 _ _ _ _ hai).2.2
      rw [← add_assoc, active_succ L P ℓ p ω (k + 1 + i) k s a (by omega)]
      refine ⟨hai, ?_, by omega⟩
      rw [← alg1Ind_eq L P ℓ p ω _ k s a (by omega)]
      exact hno _ (by omega)
  exact fun i hi => ⟨hact i hi, hno _ (by omega)⟩

end A7Aux

namespace A7Aux

open Classical

variable {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A] {H K : ℕ}
variable (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
  (ℓ : ℕ → St → A → ℝ) (p : AlgParams)

attribute [local instance] tape_prob'

def Grp (j : ℕ) (x : ℝ) : Prop := (1 / 2 : ℝ) ^ (j + 1) < x ∧ x ≤ (1 / 2 : ℝ) ^ j

def E0G (k : ℕ) (s : St) (a : A) (j : ℕ) : Set (Tape St A K H) :=
  goodEvent K L P ℓ p k ∩ {ω | (runState L P ℓ p ω (k + 1)).started k s a} ∩
    {ω | Grp j (occ L P (alg1Policy L P ℓ p ω k) s a)}

include hP in
theorem grp_set (k j : ℕ) (s : St) (a : A) :
    MeasurableSet[tapeFilt St A K H k]
      {ω : Tape St A K H | Grp j (occ L P (alg1Policy L P ℓ p ω k) s a)} :=
  state_set L P hP ℓ p k (fun σ => Grp j (occ L P (expPolicy p.eta σ.cumG) s a))

include hP in
theorem E0G_set (k : ℕ) (s : St) (a : A) (j : ℕ) :
    MeasurableSet[tapeFilt St A K H (k + 1)] (E0G (K := K) L P ℓ p k s a j) :=
  ((good_set L P hP ℓ p k (k + 1) (by omega)).inter
    (state_set L P hP ℓ p (k + 1) (fun σ => σ.started k s a))).inter
    (filt_mono L P hP ℓ p k (k + 1) (by omega) _ (grp_set L P hP ℓ p k j s a))

include hP in
theorem X_condExp (hM : 1 ≤ p.M) (hν : 0 ≤ p.nu) (j κ : ℕ) (hκ : κ < K) (s : St) (a : A) :
    (tapeMeasure St A K H)[(E0G (K := K) L P ℓ p κ s a j).indicator (fun _ => (1 : ℝ)) |
      tapeFilt St A K H κ] ≤ᵐ[tapeMeasure St A K H] fun _ => (1 / 2 : ℝ) ^ j := by
  have hle := filt_le (K := K) L P hP ℓ p
  let f : Tape St A K H → (Fin (L.layer s + 1) → St × A) → ℝ := fun ω t =>
    (if Grp j (occ L P (alg1Policy L P ℓ p ω κ) s a) then (1 : ℝ) else 0) *
      (if t (Fin.last (L.layer s)) = (s, a) then 1 else 0)
  have hf : ∀ t, Measurable[tapeFilt St A K H κ] (fun ω => f ω t) := fun t =>
    state_meas L P hP ℓ p κ (fun σ =>
      (if Grp j (occ L P (expPolicy p.eta σ.cumG) s a) then (1 : ℝ) else 0) *
        (if t (Fin.last (L.layer s)) = (s, a) then 1 else 0))
  have hcd := Infra.traj_condExp L P hP ℓ p κ hκ (L.layer s) (L.layer_lt s) f hf
    ⟨1, fun ω t => by simp only [f]; split_ifs <;> norm_num⟩
  let Y : Tape St A K H → ℝ := fun ω =>
    (if Grp j (occ L P (alg1Policy L P ℓ p ω κ) s a) then (1 : ℝ) else 0) *
      (if alg1Traj L P ℓ p ω κ (L.layer s) = (s, a) then 1 else 0)
  have hYf : (fun ω => f ω (fun i => alg1Traj L P ℓ p ω κ i)) = Y := by
    funext ω; simp only [f, Y, Fin.val_last]
  have hYm : Measurable Y :=
    (Measurable.ite (hle κ _ (grp_set L P hP ℓ p κ j s a)) measurable_const measurable_const).mul
      (Measurable.ite (hle (κ + 1) _ (traj_set L P hP ℓ p κ (L.layer s) (s, a)))
        measurable_const measurable_const)
  have hYb : ∀ ω, 0 ≤ Y ω ∧ Y ω ≤ 1 := fun ω => by
    simp only [Y]; split_ifs <;> norm_num
  have hXm : Measurable ((E0G (K := K) L P ℓ p κ s a j).indicator (fun _ => (1 : ℝ))) :=
    measurable_const.indicator (hle (κ + 1) _ (E0G_set L P hP ℓ p κ s a j))
  have hYi : Integrable Y (tapeMeasure St A K H) :=
    Integrable.of_bound hYm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hYb ω).1]; exact (hYb ω).2)
  have hXi : Integrable ((E0G (K := K) L P ℓ p κ s a j).indicator (fun _ => (1 : ℝ)))
      (tapeMeasure St A K H) :=
    Integrable.of_bound hXm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => by
      rw [Set.indicator_apply]; split_ifs <;> norm_num)
  have hXY : ∀ ω, (E0G (K := K) L P ℓ p κ s a j).indicator (fun _ => (1 : ℝ)) ω ≤ Y ω := by
    intro ω
    by_cases hω : ω ∈ E0G (K := K) L P ℓ p κ s a j
    · rw [Set.indicator_of_mem hω]
      obtain ⟨⟨_, hst⟩, hgrp⟩ := hω
      have inv := Infra.run_invariants L P ℓ p hM hν ω
      have hst' := (started_eq L P ℓ p ω κ s a hκ).2 hst
      have htraj := ((inv.2.2.2.2.2.2.2.1 κ s a hκ).1 hst').1
      simp only [Set.mem_setOf_eq] at hgrp
      simp only [Y, if_pos hgrp, if_pos htraj]; norm_num
    · rw [Set.indicator_of_notMem hω]; exact (hYb ω).1
  have hcd' : (tapeMeasure St A K H)[Y | tapeFilt St A K H κ] =ᵐ[tapeMeasure St A K H]
      fun ω => ∑ t, trajProb L P (alg1Policy L P ℓ p ω κ) t * f ω t := by
    rw [← hYf]; exact hcd
  refine (condExp_mono hXi hYi (Filter.Eventually.of_forall hXY)).trans
    (hcd'.le.trans (Filter.Eventually.of_forall fun ω => ?_))
  have hs := (Infra.trajProb_sums L P hP (alg1Policy L P ℓ p ω κ)
    (expPolicy_isPolicy _ _)).2.1 (L.layer s) (L.layer_lt s) s a rfl
  have hsum : ∑ t, trajProb L P (alg1Policy L P ℓ p ω κ) t * f ω t =
      (if Grp j (occ L P (alg1Policy L P ℓ p ω κ) s a) then (1 : ℝ) else 0) *
        ∑ t : Fin (L.layer s + 1) → St × A, trajProb L P (alg1Policy L P ℓ p ω κ) t *
          (if t (Fin.last (L.layer s)) = (s, a) then 1 else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro t _; simp only [f]; ring
  simp only
  rw [hsum, hs]
  split_ifs with hg
  · rw [one_mul]; exact hg.2
  · rw [zero_mul]; positivity

theorem sum_Icc_shift (f : ℕ → ℝ) (b : ℕ) :
    ∀ n, ∑ i ∈ Finset.Icc 1 n, f (b + i - 1) = ∑ κ ∈ Finset.Ico b (b + n), f κ
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_Icc_succ_top (by omega), sum_Icc_shift f b n,
      show b + (n + 1) = b + n + 1 by omega, Finset.sum_Ico_succ_top (by omega),
      show b + n + 1 - 1 = b + n by omega]

include hP in
theorem window (hM : 1 ≤ p.M) (hν : 0 ≤ p.nu) (j : ℕ) (s : St) (a : A) (k W : ℕ) (hk : k < K)
    (ι : ℝ) (hι : 0 < ι) :
    (tapeMeasure St A K H).real {ω | (Real.exp 1 - 1) * ((W : ℝ) * (1 / 2 : ℝ) ^ j) + ι <
      ∑ κ ∈ Finset.Ico (k - W) k, (E0G (K := K) L P ℓ p κ s a j).indicator (fun _ => (1 : ℝ)) ω} ≤
      Real.exp (-ι) := by
  set b := k - W with hb
  set n := k - b with hn
  have hnW : n ≤ W := by omega
  let X : ℕ → Tape St A K H → ℝ := fun κ =>
    (E0G (K := K) L P ℓ p κ s a j).indicator (fun _ => (1 : ℝ))
  let X' : ℕ → Tape St A K H → ℝ := fun i => if 1 ≤ i ∧ i ≤ n then X (b + i - 1) else 0
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Tape St A K H)) :=
    ⟨fun i => tapeFilt St A K H (b + i), fun i i' h => filt_mono L P hP ℓ p _ _ (by omega),
      fun i => filt_le L P hP ℓ p _⟩
  have hXm : ∀ κ, Measurable[tapeFilt St A K H (κ + 1)] (X κ) := fun κ =>
    measurable_const.indicator (E0G_set L P hP ℓ p κ s a j)
  have hXa : Adapted ℱ X' := by
    intro i
    show Measurable[tapeFilt St A K H (b + i)] (X' i)
    by_cases hi : 1 ≤ i ∧ i ≤ n
    · have e : X' i = X (b + i - 1) := if_pos hi
      rw [e]
      have := hXm (b + i - 1)
      rwa [show b + i - 1 + 1 = b + i by omega] at this
    · have e : X' i = 0 := if_neg hi
      rw [e]; exact measurable_const
  have hX : ∀ i ω, 0 ≤ X' i ω ∧ X' i ω ≤ 1 := by
    intro i ω
    simp only [X', X]
    split_ifs
    · simp only [Set.indicator_apply]; split_ifs <;> norm_num
    · simp
  have hmX : ∀ i, 1 ≤ i → (tapeMeasure St A K H)[X' i | ℱ (i - 1)] ≤ᵐ[tapeMeasure St A K H]
      (fun _ _ => (1 / 2 : ℝ) ^ j) i := by
    intro i hi1
    show (tapeMeasure St A K H)[X' i | tapeFilt St A K H (b + (i - 1))] ≤ᵐ[tapeMeasure St A K H] _
    by_cases hi : 1 ≤ i ∧ i ≤ n
    · have e : X' i = X (b + i - 1) := if_pos hi
      rw [e, show b + (i - 1) = b + i - 1 by omega]
      exact X_condExp L P hP ℓ p hM hν j (b + i - 1) (by omega) s a
    · have e : X' i = 0 := if_neg hi
      rw [e, condExp_zero]
      exact Filter.Eventually.of_forall fun ω => by simp only [Pi.zero_apply]; positivity
  have hD := lemma_D_1 (tapeMeasure St A K H) ℱ X' (fun _ _ => (1 / 2 : ℝ) ^ j) 1 n hXa hX
    (fun i _ => measurable_const) hmX (Real.exp (-ι)) (Real.exp_pos _)
    (by rw [Real.exp_lt_one_iff]; linarith)
  have hsumX : ∀ ω, ∑ i ∈ Finset.Icc 1 n, X' i ω =
      ∑ κ ∈ Finset.Ico (k - W) k, (E0G (K := K) L P ℓ p κ s a j).indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    rw [Finset.sum_congr rfl (g := fun i => X (b + i - 1) ω) (fun i hi => by
      have := Finset.mem_Icc.1 hi
      simp only [X', if_pos this]), sum_Icc_shift (fun κ => X κ ω) b n,
      show b + n = k by omega]
  have hlog : Real.log (1 / Real.exp (-ι)) = ι := by
    rw [one_div, Real.log_inv, Real.log_exp]; ring
  have hsub : {ω | (Real.exp 1 - 1) * ((W : ℝ) * (1 / 2 : ℝ) ^ j) + ι <
      ∑ κ ∈ Finset.Ico (k - W) k, (E0G (K := K) L P ℓ p κ s a j).indicator (fun _ => (1 : ℝ)) ω} ⊆
      {ω | (Real.exp 1 - 1) * ∑ i ∈ Finset.Icc 1 n, (fun _ _ => (1 / 2 : ℝ) ^ j) i ω +
        1 * Real.log (1 / Real.exp (-ι)) < ∑ i ∈ Finset.Icc 1 n, X' i ω} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    rw [hsumX, hlog, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have he : 0 < Real.exp 1 - 1 := by
      have := Real.add_one_lt_exp (x := 1) one_ne_zero; linarith
    have hW : ((n + 1 - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j ≤ (W : ℝ) * (1 / 2 : ℝ) ^ j :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show n + 1 - 1 ≤ W by omega)) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hW he.le]
  exact (measureReal_mono hsub).trans (ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hD)

end A7Aux

namespace A7Aux

open Classical

theorem union_bound {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (s : Finset ι) (f : ι → Set Ω) (c : ℝ) (h : ∀ i ∈ s, μ.real (f i) ≤ c) :
    μ.real (⋃ i ∈ s, f i) ≤ s.card * c := by
  refine (measureReal_biUnion_finset_le s f).trans ?_
  have := Finset.sum_le_card_nsmul s (fun i => μ.real (f i)) c h
  rwa [nsmul_eq_mul] at this

theorem pow_exp_bound (ρ : ℝ) (h0 : 0 ≤ ρ) (h2 : ρ ≤ 2) (n : ℕ) :
    (1 - ρ / 2) ^ n ≤ Real.exp (-(ρ / 2 * n)) := by
  have h1 : 0 ≤ 1 - ρ / 2 := by linarith
  calc (1 - ρ / 2) ^ n ≤ Real.exp (-(ρ / 2)) ^ n :=
        pow_le_pow_left₀ h1 (Real.one_sub_le_exp_neg _) n
    _ = Real.exp (-(ρ / 2 * n)) := by rw [← Real.exp_nat_mul]; ring_nf

theorem grp_exists (θ x : ℝ) (hθ : 0 < θ) (hθx : θ ≤ x) (hx1 : x ≤ 1) :
    ∃ j < ⌊Real.logb 2 (1 / θ)⌋₊ + 1, Grp j x := by
  have hx0 : 0 < x := lt_of_lt_of_le hθ hθx
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (x := 1 / x) (y := (2 : ℝ))
    (by rw [le_div_iff₀ hx0]; linarith) (by norm_num)
  refine ⟨n, ?_, ?_, ?_⟩
  · have h1 : (1 / θ) < (2 : ℝ) ^ (⌊Real.logb 2 (1 / θ)⌋₊ + 1) := by
      have := Nat.lt_floor_add_one (Real.logb 2 (1 / θ))
      rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity)] at this
      rw [show (⌊Real.logb 2 (1 / θ)⌋₊ : ℝ) + 1 = ((⌊Real.logb 2 (1 / θ)⌋₊ + 1 : ℕ) : ℝ) by
        push_cast; ring, Real.rpow_natCast] at this
      exact this
    have h2 : (2 : ℝ) ^ n < 2 ^ (⌊Real.logb 2 (1 / θ)⌋₊ + 1) :=
      calc (2 : ℝ) ^ n ≤ 1 / x := hn1
        _ ≤ 1 / θ := one_div_le_one_div_of_le hθ hθx
        _ < _ := h1
    exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h2
  · rw [one_div_pow, div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hx0).1 hn2
    nlinarith
  · rw [one_div_pow, le_div_iff₀ (by positivity)]
    have := (le_div_iff₀ hx0).1 hn1
    nlinarith

theorem J_le (θ ι : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hlog : Real.logb 2 (2 / θ) ≤ ι) :
    (⌊Real.logb 2 (1 / θ)⌋₊ : ℝ) + 1 ≤ ι := by
  have h0 : 0 ≤ Real.logb 2 (1 / θ) :=
    Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hθ]; linarith)
  have h1 := Nat.floor_le h0
  have h2 : Real.logb 2 (2 / θ) = 1 + Real.logb 2 (1 / θ) := by
    rw [show (2 : ℝ) / θ = 2 * (1 / θ) by ring, Real.logb_mul (by norm_num) (by positivity),
      Real.logb_self_eq_one (by norm_num)]
  linarith

theorem W_bound (ι : ℝ) (hι : 0 ≤ ι) (j : ℕ) :
    (Real.exp 1 - 1) * ((⌈(2 : ℝ) ^ (j + 2) * ι⌉₊ : ℝ) * (1 / 2 : ℝ) ^ j) + ι ≤ 8 * ι + 2 := by
  have hW := Nat.ceil_lt_add_one (show 0 ≤ (2 : ℝ) ^ (j + 2) * ι by positivity)
  have h4 : (2 : ℝ) ^ (j + 2) * (1 / 2) ^ j = 4 := by
    rw [pow_add, mul_right_comm, ← mul_pow]; norm_num
  have hp : 0 < (1 / 2 : ℝ) ^ j := by positivity
  have hp1 : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hWj : (⌈(2 : ℝ) ^ (j + 2) * ι⌉₊ : ℝ) * (1 / 2 : ℝ) ^ j ≤ 4 * ι + 1 := by
    have := mul_le_mul_of_nonneg_right hW.le hp.le
    nlinarith
  have he := Real.exp_one_lt_d9
  have he1 : 0 < Real.exp 1 - 1 := by
    have := Real.add_one_lt_exp (x := 1) one_ne_zero; linarith
  have := mul_le_mul_of_nonneg_left hWj he1.le
  nlinarith

variable {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A] {H K : ℕ}
variable (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
  (ℓ : ℕ → St → A → ℝ) (p : AlgParams)

attribute [local instance] tape_prob'

include hP in
theorem core (hγ : 0 ≤ p.gamma ∧ p.gamma ≤ 1) (hθ0 : 0 < p.theta) (hθ1 : p.theta ≤ 1)
    (hM : 1 ≤ p.M) (hθM : 4 * p.iota ≤ p.theta * p.M) (hνdef : p.nu = 10 * p.iota ^ 2)
    (hι : 2 < p.iota) (hlog : Real.logb 2 (2 / p.theta) ≤ p.iota)
    (hA : ∀ κ < K, A6Hyp (K := K) L P ℓ p κ) :
    (tapeMeasure St A K H).real (eventA7 K L P ℓ p)ᶜ ≤
      3 * ((K : ℝ) * Fintype.card St * Fintype.card A) * (p.iota * Real.exp (-p.iota)) := by
  have hν0 : 0 ≤ p.nu := by rw [hνdef]; positivity
  have hJ := J_le p.theta p.iota hθ0 hθ1 hlog
  set ι := p.iota with hιdef
  set J := ⌊Real.logb 2 (1 / p.theta)⌋₊ with hJdef
  set W : ℕ → ℕ := fun j => ⌈(2 : ℝ) ^ (j + 2) * ι⌉₊ with hWdef
  let IM : Finset (ℕ × St × A) := Finset.range K ×ˢ (Finset.univ ×ˢ Finset.univ)
  let fM : ℕ × St × A → Set (Tape St A K H) := fun x =>
    if x.1 + p.M < K then (goodEvent K L P ℓ p x.1 ∩
      {ω | (runState L P ℓ p ω (x.1 + 1)).started x.1 x.2.1 x.2.2}) ∩
      Surv (K := K) L P ℓ p x.1 x.2.1 x.2.2 p.M else ∅
  let IG : Finset (ℕ × St × A × ℕ) :=
    Finset.range K ×ˢ (Finset.univ ×ˢ (Finset.univ ×ˢ Finset.range (J + 1)))
  let fE : ℕ × St × A × ℕ → Set (Tape St A K H) := fun x =>
    if x.1 + W x.2.2.2 < K then E0G (K := K) L P ℓ p x.1 x.2.1 x.2.2.1 x.2.2.2 ∩
      Surv (K := K) L P ℓ p x.1 x.2.1 x.2.2.1 (W x.2.2.2) else ∅
  let fW : ℕ × St × A × ℕ → Set (Tape St A K H) := fun x =>
    {ω | (Real.exp 1 - 1) * ((W x.2.2.2 : ℝ) * (1 / 2 : ℝ) ^ x.2.2.2) + ι <
      ∑ κ ∈ Finset.Ico (x.1 - W x.2.2.2) x.1,
        (E0G (K := K) L P ℓ p κ x.2.1 x.2.2.1 x.2.2.2).indicator (fun _ => (1 : ℝ)) ω}
  have hsub : (eventA7 K L P ℓ p)ᶜ ⊆ (⋃ x ∈ IM, fM x) ∪ (⋃ x ∈ IG, fE x) ∪ (⋃ x ∈ IG, fW x) := by
    intro ω hω
    by_contra hU
    simp only [Set.mem_union, not_or] at hU
    obtain ⟨⟨hUM, hUE⟩, hUW⟩ := hU
    have nM : ∀ x ∈ IM, ω ∉ fM x := fun x hx h => hUM (Set.mem_biUnion hx h)
    have nE : ∀ x ∈ IG, ω ∉ fE x := fun x hx h => hUE (Set.mem_biUnion hx h)
    have nW : ∀ x ∈ IG, ω ∉ fW x := fun x hx h => hUW (Set.mem_biUnion hx h)
    apply hω
    have inv := Infra.run_invariants L P ℓ p hM hν0 ω
    refine ⟨fun k hk hgood s a => ?_, fun k s a hkM hgood hst => ?_⟩
    · have hg : ∀ j' ≤ k, P ∈ alg1Conf L P ℓ p ω j' := hgood
      have hsubF : (Finset.range k).filter (fun k' => (runState L P ℓ p ω k).active k' s a) ⊆
          (Finset.range (J + 1)).biUnion (fun j => (Finset.Ico (k - W j) k).filter
            (fun κ => ω ∈ E0G (K := K) L P ℓ p κ s a j)) := by
        intro k' hk'
        rw [Finset.mem_filter, Finset.mem_range] at hk'
        obtain ⟨hk'k, hact⟩ := hk'
        have hst := ((inv.2.2.1 k k' s a hk'k hk).1 hact).1
        have hst1 := (started_eq L P ℓ p ω k' s a (by omega)).1 hst
        have hgood' : ω ∈ goodEvent K L P ℓ p k' := fun j' hj' => hg j' (by omega)
        have hθq := ((inv.2.2.2.2.2.2.2.1 k' s a (by omega)).1 hst).2.1
        have hocc := hθq.trans (qlow_le_occ L P ℓ p ω k' s a (hg k' hk'k.le))
        have hocc1 := (occ_bounds L P hP _ (expPolicy_isPolicy p.eta
          (runState L P ℓ p ω k').cumG) s a).2
        obtain ⟨j, hj, hgrp⟩ := grp_exists p.theta _ hθ0 hocc hocc1
        have hE0 : ω ∈ E0G (K := K) L P ℓ p k' s a j := ⟨⟨hgood', hst1⟩, hgrp⟩
        rw [Finset.mem_biUnion]
        refine ⟨j, Finset.mem_range.2 hj, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨?_, hk'k⟩, hE0⟩⟩
        by_contra hlt
        push Not at hlt
        apply nE (k', s, a, j) (Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega),
          Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_product.2 ⟨Finset.mem_univ _,
            Finset.mem_range.2 hj⟩⟩⟩)
        simp only [fE, if_pos (show k' + W j < K by omega)]
        refine ⟨hE0, fun i hi => ?_⟩
        have h1 := active_down L P ℓ p ω k' (k' + 1) s a (by omega) (k - (k' + 1)) (by omega)
          (by rwa [show k' + 1 + (k - (k' + 1)) = k by omega])
        have h2 := active_down L P ℓ p ω k' (k' + 1 + i) s a (by omega) (k - (k' + 1 + i))
          (by omega) (by rwa [show k' + 1 + i + (k - (k' + 1 + i)) = k by omega])
        exact ⟨h2.1, h1.2 i (by omega)⟩
      have hcard := (Finset.card_le_card hsubF).trans Finset.card_biUnion_le
      have hR : ((alg1Unfinished L P ℓ p ω k s a : ℕ) : ℝ) ≤ ∑ j ∈ Finset.range (J + 1),
          (((Finset.Ico (k - W j) k).filter (fun κ => ω ∈ E0G (K := K) L P ℓ p κ s a j)).card : ℝ) := by
        unfold alg1Unfinished; exact_mod_cast hcard
      have hjb : ∀ j ∈ Finset.range (J + 1),
          (((Finset.Ico (k - W j) k).filter (fun κ => ω ∈ E0G (K := K) L P ℓ p κ s a j)).card : ℝ)
            ≤ 8 * ι + 2 := by
        intro j hj
        rw [Finset.natCast_card_filter]
        have hw := nW (k, s, a, j) (Finset.mem_product.2 ⟨Finset.mem_range.2 hk,
          Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_product.2 ⟨Finset.mem_univ _, hj⟩⟩⟩)
        simp only [fW, Set.mem_ofPred_eq, not_lt] at hw
        have hsum_eq : ∑ κ ∈ Finset.Ico (k - W j) k,
            (if ω ∈ E0G (K := K) L P ℓ p κ s a j then (1 : ℝ) else 0) =
            ∑ κ ∈ Finset.Ico (k - W j) k,
              (E0G (K := K) L P ℓ p κ s a j).indicator (fun _ => (1 : ℝ)) ω := by
          apply Finset.sum_congr rfl; intro κ _; rw [Set.indicator_apply]
        rw [hsum_eq]
        exact hw.trans (W_bound ι (by linarith) j)
      have hsumb := Finset.sum_le_card_nsmul _ _ _ hjb
      rw [nsmul_eq_mul, Finset.card_range] at hsumb
      have hJ' : ((J + 1 : ℕ) : ℝ) ≤ ι := by push_cast; exact hJ
      have h8 : 0 ≤ 8 * ι + 2 := by linarith
      calc ((alg1Unfinished L P ℓ p ω k s a : ℕ) : ℝ) ≤ ((J + 1 : ℕ) : ℝ) * (8 * ι + 2) :=
            hR.trans hsumb
        _ ≤ ι * (8 * ι + 2) := mul_le_mul_of_nonneg_right hJ' h8
        _ < p.nu := by rw [hνdef]; nlinarith
    · by_contra hcard
      apply nM (k, s, a) (Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega),
        Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩)
      simp only [fM, if_pos (show k + p.M < K by omega)]
      exact ⟨⟨hgood, (started_eq L P ℓ p ω k s a (by omega)).1 hst⟩,
        mcap_subset L P ℓ p hM hν0 k s a (by omega) ω hst hcard⟩
  have hE1 : ∀ E : Set (Tape St A K H), (tapeMeasure St A K H).real E ≤ 1 := fun E =>
    measureReal_le_one
  have bM : ∀ x ∈ IM, (tapeMeasure St A K H).real (fM x) ≤ Real.exp (-ι) := by
    rintro ⟨k, s, a⟩ _
    by_cases hc : k + p.M < K
    · simp only [fM, if_pos hc]
      have hE0 : MeasurableSet[tapeFilt St A K H (k + 1)] (goodEvent K L P ℓ p k ∩
          {ω | (runState L P ℓ p ω (k + 1)).started k s a}) :=
        (good_set L P hP ℓ p k (k + 1) (by omega)).inter
          (state_set L P hP ℓ p (k + 1) (fun σ => σ.started k s a))
      have hρ : ∀ ω ∈ goodEvent K L P ℓ p k ∩ {ω | (runState L P ℓ p ω (k + 1)).started k s a},
          p.theta ≤ occ L P (alg1Policy L P ℓ p ω k) s a := by
        rintro ω ⟨hgood, hst⟩
        have hg : ∀ j' ≤ k, P ∈ alg1Conf L P ℓ p ω j' := hgood
        have inv := Infra.run_invariants L P ℓ p hM hν0 ω
        have hst' := (started_eq L P ℓ p ω k s a (by omega)).2 hst
        exact ((inv.2.2.2.2.2.2.2.1 k s a (by omega)).1 hst').2.1.trans
          (qlow_le_occ L P ℓ p ω k s a (hg k le_rfl))
      have hs := survival L P hP ℓ p hγ hA k s a _ hE0 p.theta hθ0.le (by linarith) hρ p.M hc
      have hpe := pow_exp_bound p.theta hθ0.le (by linarith) p.M
      have hpow0 : 0 ≤ (1 - p.theta / 2) ^ p.M := pow_nonneg (by linarith) _
      calc _ ≤ _ := hs
        _ ≤ (1 - p.theta / 2) ^ p.M * 1 := mul_le_mul_of_nonneg_left (hE1 _) hpow0
        _ ≤ Real.exp (-(p.theta / 2 * p.M)) := by rw [mul_one]; exact hpe
        _ ≤ Real.exp (-ι) := Real.exp_le_exp.2 (by nlinarith)
    · simp only [fM, if_neg hc, measureReal_empty]; positivity
  have bE : ∀ x ∈ IG, (tapeMeasure St A K H).real (fE x) ≤ Real.exp (-ι) := by
    rintro ⟨k, s, a, j⟩ _
    by_cases hc : k + W j < K
    · simp only [fE, if_pos hc]
      have hρ : ∀ ω ∈ E0G (K := K) L P ℓ p k s a j,
          (1 / 2 : ℝ) ^ (j + 1) ≤ occ L P (alg1Policy L P ℓ p ω k) s a :=
        fun ω hω => hω.2.1.le
      have hρ1 : (1 / 2 : ℝ) ^ (j + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hρ0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (j + 1) := by positivity
      have hs := survival L P hP ℓ p hγ hA k s a _ (E0G_set L P hP ℓ p k s a j) _ hρ0
        (by linarith) hρ (W j) hc
      have hpe := pow_exp_bound _ hρ0 (by linarith) (W j)
      have hpow0 : 0 ≤ (1 - (1 / 2 : ℝ) ^ (j + 1) / 2) ^ W j := pow_nonneg (by linarith) _
      have hWj : (2 : ℝ) ^ (j + 2) * ι ≤ W j := Nat.le_ceil _
      have h1 : (1 / 2 : ℝ) ^ (j + 1) / 2 * 2 ^ (j + 2) = 1 := by
        rw [one_div_pow]; field_simp; ring
      have hkey : ι ≤ (1 / 2 : ℝ) ^ (j + 1) / 2 * W j := by
        have := mul_le_mul_of_nonneg_left hWj (show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (j + 1) / 2 by positivity)
        nlinarith
      calc _ ≤ _ := hs
        _ ≤ (1 - (1 / 2 : ℝ) ^ (j + 1) / 2) ^ W j * 1 := mul_le_mul_of_nonneg_left (hE1 _) hpow0
        _ ≤ Real.exp (-((1 / 2 : ℝ) ^ (j + 1) / 2 * W j)) := by rw [mul_one]; exact hpe
        _ ≤ Real.exp (-ι) := Real.exp_le_exp.2 (by linarith)
    · simp only [fE, if_neg hc, measureReal_empty]; positivity
  have bW : ∀ x ∈ IG, (tapeMeasure St A K H).real (fW x) ≤ Real.exp (-ι) := by
    rintro ⟨k, s, a, j⟩ hx
    have hk : k < K := Finset.mem_range.1 (Finset.mem_product.1 hx).1
    exact window L P hP ℓ p hM hν0 j s a k (W j) hk ι (by linarith)
  have uM := union_bound (tapeMeasure St A K H) IM fM _ bM
  have uE := union_bound (tapeMeasure St A K H) IG fE _ bE
  have uW := union_bound (tapeMeasure St A K H) IG fW _ bW
  have cM : (IM.card : ℝ) = K * (Fintype.card St * Fintype.card A) := by
    simp [IM, Finset.card_product, Finset.card_univ]
  have cG : (IG.card : ℝ) = K * (Fintype.card St * (Fintype.card A * (J + 1))) := by
    simp [IG, Finset.card_product, Finset.card_univ]
  rw [cM] at uM
  rw [cG] at uE uW
  have hU := measureReal_mono (μ := tapeMeasure St A K H) hsub
  have hU2 := measureReal_union_le (μ := tapeMeasure St A K H)
    ((⋃ x ∈ IM, fM x) ∪ (⋃ x ∈ IG, fE x)) (⋃ x ∈ IG, fW x)
  have hU3 := measureReal_union_le (μ := tapeMeasure St A K H) (⋃ x ∈ IM, fM x) (⋃ x ∈ IG, fE x)
  set N : ℝ := (K : ℝ) * Fintype.card St * Fintype.card A
  have hN : 0 ≤ N := by positivity
  have he : 0 ≤ Real.exp (-ι) := (Real.exp_pos _).le
  have hNe : 0 ≤ N * Real.exp (-ι) := mul_nonneg hN he
  have k1 : N * Real.exp (-ι) ≤ N * Real.exp (-ι) * ι := by nlinarith
  have k2 : N * Real.exp (-ι) * ((J : ℝ) + 1) ≤ N * Real.exp (-ι) * ι :=
    mul_le_mul_of_nonneg_left hJ hNe
  have e1 : (K : ℝ) * (Fintype.card St * Fintype.card A) * Real.exp (-ι) = N * Real.exp (-ι) := by
    simp only [N]; ring
  have e2 : (K : ℝ) * (Fintype.card St * (Fintype.card A * ((J : ℝ) + 1))) * Real.exp (-ι) =
      N * Real.exp (-ι) * ((J : ℝ) + 1) := by simp only [N]; ring
  rw [e1] at uM; rw [e2] at uE uW
  calc _ ≤ _ := hU
    _ ≤ _ := hU2
    _ ≤ N * Real.exp (-ι) * ι + N * Real.exp (-ι) * ι + N * Real.exp (-ι) * ι := by linarith
    _ = 3 * N * (ι * Real.exp (-ι)) := by ring

end A7Aux

namespace A7Aux

theorem iota_exp (ι X : ℝ) (hX0 : 0 < X) (hι : ι = 2 * Real.log X) (hι0 : 0 ≤ ι) :
    ι * Real.exp (-ι) ≤ X⁻¹ := by
  have hq := Real.quadratic_le_exp_of_nonneg (x := ι / 2) (by linarith)
  have hsq := sq_nonneg (ι - 2)
  have hle : ι ≤ Real.exp (ι / 2) := by
    have : ι ≤ 1 + ι / 2 + (ι / 2) ^ 2 / 2 := by ring_nf; ring_nf at hsq; linarith
    linarith
  have hX' : X⁻¹ = Real.exp (ι / 2) * Real.exp (-ι) := by
    rw [← Real.exp_add, show ι / 2 + -ι = -Real.log X by rw [hι]; ring,
      Real.exp_neg, Real.exp_log hX0]
  rw [hX']
  exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le

theorem tab_facts (C δ : ℝ) (S A H K : ℕ) (hC : 24 ≤ C) (hS : 1 ≤ S) (hA : 1 ≤ A) (hH : 1 ≤ H)
    (hK : 1 ≤ K) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hθC : (tabParams C 0 S A H K δ).theta ≤ 1 / C) :
    let p := tabParams C 0 S A H K δ
    (0 ≤ p.gamma ∧ p.gamma ≤ 1) ∧ 0 < p.theta ∧ p.theta ≤ 1 ∧ 1 ≤ p.M ∧
      4 * p.iota ≤ p.theta * p.M ∧ p.nu = 10 * p.iota ^ 2 ∧ 2 < p.iota ∧
      3 * ((K : ℝ) * S * A) * (p.iota * Real.exp (-p.iota)) ≤ δ / 8 := by
  intro p
  have hιdef : p.iota = 2 * Real.log (C * S * A * H * K / δ) := rfl
  have hνdef : p.nu = 10 * p.iota ^ 2 := rfl
  have hθdef : p.theta = C ^ 2 * p.eta * (H : ℝ) ^ 2 * (p.nu + H) * p.iota := rfl
  have hγdef : p.gamma = p.eta * (H : ℝ) ^ 2 := rfl
  have hMdef : p.M = ⌈4 * p.iota / p.theta⌉₊ := rfl
  have hηdef : p.eta = min (1 / (C ^ 3 * (H : ℝ) ^ 2 * (p.nu + H) * (p.iota + ((0 : ℕ) : ℝ))))
      (Real.sqrt ((H * Real.log A + p.iota ^ 3) / ((H : ℝ) ^ 3 * (p.nu + H) * p.iota * S * A * K))) := rfl
  have hθC' : p.theta ≤ 1 / C := hθC
  clear_value p
  clear hθC
  have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  generalize hX : C * (S : ℝ) * A * H * K / δ = X at hιdef
  have h1 : 1 ≤ (S : ℝ) * A * H * K := by
    have e1 := mul_le_mul hS1 hA1 zero_le_one (by linarith)
    have e2 := mul_le_mul e1 hH1 zero_le_one (by positivity)
    have e3 := mul_le_mul e2 hK1 zero_le_one (by positivity)
    linarith
  have hprod : C ≤ C * S * A * H * K := by
    have : C * 1 ≤ C * ((S : ℝ) * A * H * K) := mul_le_mul_of_nonneg_left h1 (by linarith)
    linarith [show C * (S : ℝ) * A * H * K = C * ((S : ℝ) * A * H * K) by ring]
  have hXC : C ≤ X := by
    rw [← hX, le_div_iff₀ hδ0]
    have : C * δ ≤ C * 1 := mul_le_mul_of_nonneg_left hδ1.le (by linarith)
    linarith
  have hX0 : 0 < X := by linarith
  have hlogX : 1 < Real.log X := by
    rw [Real.lt_log_iff_exp_lt hX0]
    have := Real.exp_one_lt_d9; linarith
  have hι : 2 < p.iota := by rw [hιdef]; linarith
  have hν0 : 0 ≤ p.nu := by rw [hνdef]; positivity
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA1
  have hη : 0 < p.eta := by
    rw [hηdef]
    refine lt_min (one_div_pos.2 (by push_cast; positivity)) (Real.sqrt_pos.2 (div_pos ?_ ?_))
    · have h3 : 0 < p.iota ^ 3 := by positivity
      have h4 : 0 ≤ (H : ℝ) * Real.log A := by positivity
      linarith
    · positivity
  have hθ0 : 0 < p.theta := by rw [hθdef]; positivity
  have hθ1 : p.theta ≤ 1 := hθC'.trans (by rw [div_le_one (by linarith)]; linarith)
  have hγ0 : 0 ≤ p.gamma := by rw [hγdef]; positivity
  have hγθ : p.gamma ≤ p.theta := by
    have hC2 : 1 ≤ C ^ 2 := by nlinarith
    have hνι : 1 ≤ (p.nu + H) * p.iota := by nlinarith
    have hfac : 1 ≤ C ^ 2 * (p.nu + H) * p.iota := by
      have := mul_le_mul hC2 hνι zero_le_one (by positivity)
      linarith [show C ^ 2 * (p.nu + H) * p.iota = C ^ 2 * ((p.nu + H) * p.iota) by ring]
    have : p.theta = p.gamma * (C ^ 2 * (p.nu + H) * p.iota) := by rw [hθdef, hγdef]; ring
    rw [this]; exact le_mul_of_one_le_right hγ0 hfac
  have hM : 1 ≤ p.M := by
    rw [hMdef]; exact Nat.ceil_pos.2 (div_pos (by linarith) hθ0)
  have hθM : 4 * p.iota ≤ p.theta * p.M := by
    have := Nat.le_ceil (4 * p.iota / p.theta)
    rw [← hMdef, div_le_iff₀ hθ0] at this
    linarith
  have hιe := iota_exp p.iota X hX0 hιdef (by linarith)
  have hfin : 3 * ((K : ℝ) * S * A) * X⁻¹ ≤ δ / 8 := by
    have hXe : 3 * ((K : ℝ) * S * A) * X⁻¹ = 3 * δ / (C * H) := by
      rw [← hX]; field_simp
    rw [hXe, div_le_div_iff₀ (by positivity) (by norm_num)]
    have h24 : 24 ≤ C * H := by
      have := mul_le_mul hC hH1 zero_le_one (by linarith); linarith
    have := mul_le_mul_of_nonneg_left h24 hδ0.le
    linarith
  have hN : 0 ≤ 3 * ((K : ℝ) * S * A) := by positivity
  exact ⟨⟨hγ0, by linarith⟩, hθ0, hθ1, hM, hθM, hνdef, hι,
    (mul_le_mul_of_nonneg_left hιe hN).trans hfin⟩

theorem A7_final :
    ∃ C₀ : ℝ, ∀ C ≥ C₀,
      ∀ (St A : Type) [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A] (H K : ℕ)
      (L : LayeredSpace St H) (P : St → A → St → ℝ), IsTransition L P →
      ∀ ℓ : ℕ → St → A → ℝ, (∀ k < K, ∀ s a, 0 ≤ ℓ k s a ∧ ℓ k s a ≤ 1) →
      ∀ δ : ℝ, 0 < δ → δ < 1 → 1 ≤ K →
      let p := tabParams C 0 (Fintype.card St) (Fintype.card A) H K δ
      tapeMeasure St A K H (eventA7 K L P ℓ p)ᶜ ≤ ENNReal.ofReal (δ / 8) := by
  obtain ⟨C6, hC6⟩ := lemma_A_6
  obtain ⟨C2, hC2⟩ := lemma_A_2
  refine ⟨max (max C6 C2) 24, fun C hC St A _ _ _ _ H K L P hP ℓ hℓ δ hδ0 hδ1 hK => ?_⟩
  intro p
  haveI := tape_prob' (St := St) (A := A) K H
  rcases isEmpty_or_nonempty St with hSt | hSt
  · have : (eventA7 K L P ℓ p)ᶜ = ∅ := by
      rw [Set.compl_empty_iff]
      ext ω
      simp only [Set.mem_univ, iff_true]
      exact ⟨fun j _ _ s => isEmptyElim s, fun j s => isEmptyElim s⟩
    rw [this, measure_empty]; exact bot_le
  have hC24 : (24 : ℝ) ≤ C := le_trans (le_max_right _ _) hC
  have hC6' : C6 ≤ C := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hC
  have hC2' : C2 ≤ C := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hC
  have hS : 1 ≤ Fintype.card St := Fintype.card_pos_iff.2 hSt
  obtain ⟨s0⟩ := hSt
  have hAc : 1 ≤ Fintype.card A := Fintype.card_pos
  have hH : 1 ≤ H := by have := L.layer_lt s0; omega
  have h2 := hC2 C hC2' (Fintype.card St) (Fintype.card A) H K 0 hS hAc hH hK (Nat.zero_le _) δ hδ0 hδ1
  have h6 := hC6 C hC6' St A H K L P hP ℓ hℓ δ hδ0 hδ1 hK
  have hA : ∀ κ < K, A6Hyp (K := K) L P ℓ p κ := fun κ hκ => h6 κ hκ
  have hf := tab_facts C δ (Fintype.card St) (Fintype.card A) H K hC24 hS hAc hH hK hδ0 hδ1 h2.1.1
  have hlog : Real.logb 2 (2 / p.theta) ≤ p.iota := h2.2.2
  obtain ⟨hγ, hθ0, hθ1, hM, hθM, hνdef, hι, hfin⟩ := hf
  have hcore := core L P hP ℓ p hγ hθ0 hθ1 hM hθM hνdef hι hlog hA
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (hcore.trans hfin)

end A7Aux

theorem solution :
    ∃ C₀ : ℝ, ∀ C ≥ C₀,
      ∀ (St A : Type) [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A] (H K : ℕ)
      (L : LayeredSpace St H) (P : St → A → St → ℝ), IsTransition L P →
      ∀ ℓ : ℕ → St → A → ℝ, (∀ k < K, ∀ s a, 0 ≤ ℓ k s a ∧ ℓ k s a ≤ 1) →
      ∀ δ : ℝ, 0 < δ → δ < 1 → 1 ≤ K →
      let p := tabParams C 0 (Fintype.card St) (Fintype.card A) H K δ
      tapeMeasure St A K H (eventA7 K L P ℓ p)ᶜ ≤ ENNReal.ofReal (δ / 8) :=
  A7Aux.A7_final
