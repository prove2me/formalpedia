-- Prove2me | solution 1 for FoundationsML.MultiClass.multilayer_perceptron_gaussian_complexity_recursion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:39:30.583796+00:00
-- url     : https://prove2.me/submissions/c92d532b-dfae-4344-95d4-e7fa557e7eb0

import Mathlib
import Theorems.hex_28.hex_64.Thm_FoundationsML_MultiClass_gaussian_complexity_lipschitz_composition_bound
import Theorems.hex_20.hex_9b.Thm_FoundationsML_MultiClass_gaussian_complexity_odd_lipschitz_composition_bound

open MeasureTheory ProbabilityTheory Real

namespace KPMLPAux

noncomputable abbrev γn (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => gaussianReal 0 1

noncomputable def Φ {S : Type} (n : ℕ) (X : Fin n → S) (u : S → ℝ) (g : Fin n → ℝ) : ENNReal :=
  ENNReal.ofReal |(1 / (n : ℝ)) * ∑ i, g i * u (X i)|

noncomputable def Gc {S : Type} (n : ℕ) (X : Fin n → S) (F : Set (S → ℝ)) : ENNReal :=
  ⨆ (s : Finset (S → ℝ)) (_ : ↑s ⊆ F), ∫⁻ g, s.sup (fun h => Φ n X h g) ∂(γn n)

lemma Φ_cont {S : Type} (n : ℕ) (X : Fin n → S) (u : S → ℝ) : Continuous (Φ n X u) := by
  unfold Φ; exact ENNReal.continuous_ofReal.comp (by fun_prop)

lemma sup_meas {S : Type} (n : ℕ) (X : Fin n → S) (s : Finset (S → ℝ)) :
    Measurable (fun g => s.sup (fun h => Φ n X h g)) :=
  (Continuous.finset_sup_apply fun h _ => Φ_cont n X h).measurable

lemma le_Gc {S : Type} (n : ℕ) (X : Fin n → S) (F : Set (S → ℝ)) (s : Finset (S → ℝ))
    (hs : ↑s ⊆ F) : ∫⁻ g, s.sup (fun h => Φ n X h g) ∂(γn n) ≤ Gc n X F :=
  le_iSup₂_of_le (f := fun (s : Finset (S → ℝ)) (_ : ↑s ⊆ F) =>
    ∫⁻ g, s.sup (fun h => Φ n X h g) ∂(γn n)) s hs le_rfl

lemma coord_integrable (n : ℕ) (i : Fin n) : Integrable (fun g : Fin n → ℝ => g i) (γn n) :=
  ((memLp_id_gaussianReal 1).comp_measurePreserving (measurePreserving_eval _ i)).integrable le_rfl

lemma lin_integrable (n : ℕ) (a : Fin n → ℝ) :
    Integrable (fun g : Fin n → ℝ => ∑ i, a i * g i) (γn n) :=
  integrable_finsetSum _ fun i _ => (coord_integrable n i).const_mul _

lemma sup_integrable {n : ℕ} {T : Type} [Fintype T] [Nonempty T] (h : T → (Fin n → ℝ) → ℝ)
    (hc : ∀ t, Continuous (h t)) (hi : ∀ t, Integrable (h t) (γn n)) :
    Integrable (fun g => Finset.univ.sup' Finset.univ_nonempty (fun t => h t g)) (γn n) := by
  refine Integrable.mono' (integrable_finsetSum Finset.univ fun t _ => (hi t).abs) ?_ ?_
  · exact (Continuous.finset_sup'_apply Finset.univ_nonempty fun t _ => hc t).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun g => ?_
    rw [Real.norm_eq_abs, abs_le]
    obtain ⟨t0⟩ := (inferInstance : Nonempty T)
    constructor
    · have h1 : h t0 g ≤ Finset.univ.sup' Finset.univ_nonempty (fun t => h t g) :=
        Finset.le_sup' (fun t => h t g) (Finset.mem_univ t0)
      have h2 : |h t0 g| ≤ ∑ t, |h t g| :=
        Finset.single_le_sum (f := fun t => |h t g|) (fun t _ => abs_nonneg _) (Finset.mem_univ t0)
      have := neg_abs_le (h t0 g)
      linarith
    · apply Finset.sup'_le
      intro t _
      exact (le_abs_self _).trans
        (Finset.single_le_sum (f := fun t => |h t g|) (fun t _ => abs_nonneg _) (Finset.mem_univ t))

/-- Bochner integral of a finite sup of |linear forms| as a lintegral. -/
lemma lintegral_sup'_eq {S : Type} {T : Type} [Fintype T] [Nonempty T] (n : ℕ) (X : Fin n → S)
    (u : T → S → ℝ) :
    ∫⁻ g, ENNReal.ofReal (Finset.univ.sup' Finset.univ_nonempty
        (fun t => |(1 / (n : ℝ)) * ∑ i, g i * u t (X i)|)) ∂(γn n) =
      ENNReal.ofReal (∫ g, Finset.univ.sup' Finset.univ_nonempty
        (fun t => |(1 / (n : ℝ)) * ∑ i, g i * u t (X i)|) ∂(γn n)) := by
  have hint : Integrable (fun g => Finset.univ.sup' Finset.univ_nonempty
      (fun t => |(1 / (n : ℝ)) * ∑ i, g i * u t (X i)|)) (γn n) := by
    refine sup_integrable (fun t g => |(1 / (n : ℝ)) * ∑ i, g i * u t (X i)|)
      (fun t => by fun_prop) (fun t => ?_)
    refine Integrable.abs (Integrable.const_mul ?_ _)
    have := lin_integrable n (fun i => u t (X i))
    refine this.congr (Filter.Eventually.of_forall fun g => ?_)
    simp only; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  refine (ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun g => ?_)).symm
  obtain ⟨t0⟩ := (inferInstance : Nonempty T)
  exact (abs_nonneg _).trans (Finset.le_sup' (fun t => |(1 / (n : ℝ)) * ∑ i, g i * u t (X i)|)
    (Finset.mem_univ t0))

lemma neuron {S : Type} (n : ℕ) (hn : 0 < n) (X : Fin n → S) (F : Set (S → ℝ)) (σ : ℝ → ℝ)
    (L A : ℝ) (hL : 0 ≤ L) (hσ0 : σ 0 = 0) (hσL : ∀ u v, |σ u - σ v| ≤ L * |u - v|)
    (s1 : Finset (S → ℝ)) (hs1 : ∀ φ ∈ s1, ∃ (m : ℕ) (w : Fin m → ℝ) (h : Fin m → S → ℝ),
        (∀ k, h k ∈ F) ∧ ∑ k, |w k| ≤ A ∧ φ = fun x => σ (∑ k, w k * h k x)) :
    ∫⁻ g, s1.sup (fun h => Φ n X h g) ∂(γn n) ≤ ENNReal.ofReal (2 * L) * (ENNReal.ofReal A * Gc n X F) := by
  classical
  have hrep : ∀ φ : s1, ∃ (m : ℕ) (w : Fin m → ℝ) (h : Fin m → S → ℝ),
      (∀ k, h k ∈ F) ∧ ∑ k, |w k| ≤ A ∧ φ.1 = fun x => σ (∑ k, w k * h k x) :=
    fun φ => hs1 φ.1 φ.2
  choose m w h hmem hw heq using hrep
  let u : Option s1 → S → ℝ := fun t => t.elim (fun _ => 0) (fun φ x => ∑ k, w φ k * h φ k x)
  have hu0 : ∀ i, u none (X i) = 0 := fun i => rfl
  have kp := FoundationsML.MultiClass.gaussian_complexity_lipschitz_composition_bound n hn X u none
    hu0 σ L hL hσ0 hσL
  -- step a
  have sa : ∫⁻ g, s1.sup (fun h => Φ n X h g) ∂(γn n) ≤
      ∫⁻ g, ENNReal.ofReal (Finset.univ.sup' Finset.univ_nonempty
        (fun t => |(1 / (n : ℝ)) * ∑ i, g i * σ (u t (X i))|)) ∂(γn n) := by
    refine lintegral_mono fun g => Finset.sup_le fun φ hφ => ?_
    have e2 : ∀ i, φ (X i) = σ (u (some ⟨φ, hφ⟩) (X i)) := fun i => congrFun (heq ⟨φ, hφ⟩) (X i)
    have e3 : ∑ i, g i * φ (X i) = ∑ i, g i * σ (u (some ⟨φ, hφ⟩) (X i)) :=
      Finset.sum_congr rfl fun i _ => by rw [e2 i]
    unfold Φ
    rw [e3]
    refine ENNReal.ofReal_le_ofReal ?_
    have hm : (some ⟨φ, hφ⟩ : Option s1) ∈ (Finset.univ : Finset (Option s1)) := Finset.mem_univ _
    exact Finset.le_sup' (fun t : Option s1 => |(1 / (n : ℝ)) * ∑ i, g i * σ (u t (X i))|) hm
  rw [lintegral_sup'_eq n X (fun t x => σ (u t x))] at sa
  -- step b
  have sb : ENNReal.ofReal (∫ g, Finset.univ.sup' Finset.univ_nonempty
        (fun t => |(1 / (n : ℝ)) * ∑ i, g i * σ (u t (X i))|) ∂(γn n)) ≤
      ENNReal.ofReal (2 * L) * ENNReal.ofReal (∫ g, Finset.univ.sup' Finset.univ_nonempty
        (fun t => |(1 / (n : ℝ)) * ∑ i, g i * u t (X i)|) ∂(γn n)) := by
    rw [← ENNReal.ofReal_mul (by linarith)]
    exact ENNReal.ofReal_le_ofReal kp
  -- step c
  let s' : Finset (S → ℝ) := Finset.univ.biUnion (fun φ : s1 => Finset.univ.image (h φ))
  have hs' : ↑s' ⊆ F := by
    intro f hf
    simp only [s', Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true,
      Set.mem_iUnion, Finset.coe_image, Set.image_univ, Set.mem_range] at hf
    obtain ⟨φ, k, rfl⟩ := hf
    exact hmem φ k
  have sc : ENNReal.ofReal (∫ g, Finset.univ.sup' Finset.univ_nonempty
        (fun t => |(1 / (n : ℝ)) * ∑ i, g i * u t (X i)|) ∂(γn n)) ≤
      ENNReal.ofReal A * Gc n X F := by
    rw [← lintegral_sup'_eq n X u]
    calc ∫⁻ g, ENNReal.ofReal (Finset.univ.sup' Finset.univ_nonempty
          (fun t => |(1 / (n : ℝ)) * ∑ i, g i * u t (X i)|)) ∂(γn n)
        ≤ ∫⁻ g, ENNReal.ofReal A * s'.sup (fun h => Φ n X h g) ∂(γn n) := by
          refine lintegral_mono fun g => ?_
          obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Option s1))
            (fun t => |(1 / (n : ℝ)) * ∑ i, g i * u t (X i)|)
          rw [ht]
          rcases t with _ | φ
          · have h0 : ∀ i, u none (X i) = 0 := hu0
            simp only [h0, mul_zero, Finset.sum_const_zero, abs_zero, ENNReal.ofReal_zero]
            exact zero_le
          · simp only [u, Option.elim]
            set M := s'.sup (fun h => Φ n X h g)
            have hz : ∀ k, ENNReal.ofReal |(1 / (n : ℝ)) * ∑ i, g i * h φ k (X i)| ≤ M := by
              intro k
              have hk : h φ k ∈ s' := by
                simp only [s', Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and]
                exact ⟨φ, k, rfl⟩
              exact Finset.le_sup (f := fun h => Φ n X h g) hk
            have alg : (1 / (n : ℝ)) * ∑ i, g i * ∑ k, w φ k * h φ k (X i) =
                ∑ k, w φ k * ((1 / (n : ℝ)) * ∑ i, g i * h φ k (X i)) := by
              simp only [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
            rw [alg]
            calc ENNReal.ofReal |∑ k, w φ k * ((1 / (n : ℝ)) * ∑ i, g i * h φ k (X i))|
                ≤ ENNReal.ofReal (∑ k, |w φ k| * |(1 / (n : ℝ)) * ∑ i, g i * h φ k (X i)|) := by
                  refine ENNReal.ofReal_le_ofReal ?_
                  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
                  exact Finset.sum_congr rfl fun k _ => abs_mul _ _
              _ = ∑ k, ENNReal.ofReal |w φ k| *
                    ENNReal.ofReal |(1 / (n : ℝ)) * ∑ i, g i * h φ k (X i)| := by
                  rw [ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)]
                  exact Finset.sum_congr rfl fun k _ => ENNReal.ofReal_mul (abs_nonneg _)
              _ ≤ ∑ k, ENNReal.ofReal |w φ k| * M :=
                  Finset.sum_le_sum fun k _ => by gcongr; exact hz k
              _ = ENNReal.ofReal (∑ k, |w φ k|) * M := by
                  rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun k _ => abs_nonneg _]
              _ ≤ ENNReal.ofReal A * M := by gcongr; exact hw φ
      _ = ENNReal.ofReal A * ∫⁻ g, s'.sup (fun h => Φ n X h g) ∂(γn n) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal A * Gc n X F := by gcongr; exact le_Gc n X F s' hs'
  exact sa.trans (sb.trans (by gcongr))

lemma neuron_odd {S : Type} (n : ℕ) (hn : 0 < n) (X : Fin n → S) (F : Set (S → ℝ)) (σ : ℝ → ℝ)
    (L A : ℝ) (hL : 0 ≤ L) (hodd : ∀ u, σ (-u) = -σ u) (hσL : ∀ u v, |σ u - σ v| ≤ L * |u - v|)
    (s1 : Finset (S → ℝ)) (hs1 : ∀ φ ∈ s1, ∃ (m : ℕ) (w : Fin m → ℝ) (h : Fin m → S → ℝ),
        (∀ k, h k ∈ F) ∧ ∑ k, |w k| ≤ A ∧ φ = fun x => σ (∑ k, w k * h k x)) :
    ∫⁻ g, s1.sup (fun h => Φ n X h g) ∂(γn n) ≤ ENNReal.ofReal L * (ENNReal.ofReal A * Gc n X F) := by
  classical
  rcases s1.eq_empty_or_nonempty with rfl | hne
  · simp
  have : Nonempty s1 := hne.to_subtype
  have hrep : ∀ φ : s1, ∃ (m : ℕ) (w : Fin m → ℝ) (h : Fin m → S → ℝ),
      (∀ k, h k ∈ F) ∧ ∑ k, |w k| ≤ A ∧ φ.1 = fun x => σ (∑ k, w k * h k x) :=
    fun φ => hs1 φ.1 φ.2
  choose m w h hmem hw heq using hrep
  let u : s1 → S → ℝ := fun φ x => ∑ k, w φ k * h φ k x
  have kp := FoundationsML.MultiClass.gaussian_complexity_odd_lipschitz_composition_bound n hn X u
    σ L hL hodd hσL
  -- step a
  have sa : ∫⁻ g, s1.sup (fun h => Φ n X h g) ∂(γn n) ≤
      ∫⁻ g, ENNReal.ofReal (Finset.univ.sup' Finset.univ_nonempty
        (fun t => |(1 / (n : ℝ)) * ∑ i, g i * σ (u t (X i))|)) ∂(γn n) := by
    refine lintegral_mono fun g => Finset.sup_le fun φ hφ => ?_
    have e2 : ∀ i, φ (X i) = σ (u ⟨φ, hφ⟩ (X i)) := fun i => congrFun (heq ⟨φ, hφ⟩) (X i)
    have e3 : ∑ i, g i * φ (X i) = ∑ i, g i * σ (u ⟨φ, hφ⟩ (X i)) :=
      Finset.sum_congr rfl fun i _ => by rw [e2 i]
    unfold Φ
    rw [e3]
    refine ENNReal.ofReal_le_ofReal ?_
    have hm : (⟨φ, hφ⟩ : s1) ∈ (Finset.univ : Finset s1) := Finset.mem_univ _
    exact Finset.le_sup' (fun t : s1 => |(1 / (n : ℝ)) * ∑ i, g i * σ (u t (X i))|) hm
  rw [lintegral_sup'_eq n X (fun t x => σ (u t x))] at sa
  -- step b
  have sb : ENNReal.ofReal (∫ g, Finset.univ.sup' Finset.univ_nonempty
        (fun t => |(1 / (n : ℝ)) * ∑ i, g i * σ (u t (X i))|) ∂(γn n)) ≤
      ENNReal.ofReal L * ENNReal.ofReal (∫ g, Finset.univ.sup' Finset.univ_nonempty
        (fun t => |(1 / (n : ℝ)) * ∑ i, g i * u t (X i)|) ∂(γn n)) := by
    rw [← ENNReal.ofReal_mul hL]
    exact ENNReal.ofReal_le_ofReal kp
  -- step c
  let s' : Finset (S → ℝ) := Finset.univ.biUnion (fun φ : s1 => Finset.univ.image (h φ))
  have hs' : ↑s' ⊆ F := by
    intro f hf
    simp only [s', Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true,
      Set.mem_iUnion, Finset.coe_image, Set.image_univ, Set.mem_range] at hf
    obtain ⟨φ, k, rfl⟩ := hf
    exact hmem φ k
  have sc : ENNReal.ofReal (∫ g, Finset.univ.sup' Finset.univ_nonempty
        (fun t => |(1 / (n : ℝ)) * ∑ i, g i * u t (X i)|) ∂(γn n)) ≤
      ENNReal.ofReal A * Gc n X F := by
    rw [← lintegral_sup'_eq n X u]
    calc ∫⁻ g, ENNReal.ofReal (Finset.univ.sup' Finset.univ_nonempty
          (fun t => |(1 / (n : ℝ)) * ∑ i, g i * u t (X i)|)) ∂(γn n)
        ≤ ∫⁻ g, ENNReal.ofReal A * s'.sup (fun h => Φ n X h g) ∂(γn n) := by
          refine lintegral_mono fun g => ?_
          obtain ⟨φ, -, ht⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := s1))
            (fun t => |(1 / (n : ℝ)) * ∑ i, g i * u t (X i)|)
          rw [ht]
          simp only [u]
          set M := s'.sup (fun h => Φ n X h g)
          have hz : ∀ k, ENNReal.ofReal |(1 / (n : ℝ)) * ∑ i, g i * h φ k (X i)| ≤ M := by
            intro k
            have hk : h φ k ∈ s' := by
              simp only [s', Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and]
              exact ⟨φ, k, rfl⟩
            exact Finset.le_sup (f := fun h => Φ n X h g) hk
          have alg : (1 / (n : ℝ)) * ∑ i, g i * ∑ k, w φ k * h φ k (X i) =
              ∑ k, w φ k * ((1 / (n : ℝ)) * ∑ i, g i * h φ k (X i)) := by
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
          rw [alg]
          calc ENNReal.ofReal |∑ k, w φ k * ((1 / (n : ℝ)) * ∑ i, g i * h φ k (X i))|
              ≤ ENNReal.ofReal (∑ k, |w φ k| * |(1 / (n : ℝ)) * ∑ i, g i * h φ k (X i)|) := by
                refine ENNReal.ofReal_le_ofReal ?_
                refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
                exact Finset.sum_congr rfl fun k _ => abs_mul _ _
            _ = ∑ k, ENNReal.ofReal |w φ k| *
                  ENNReal.ofReal |(1 / (n : ℝ)) * ∑ i, g i * h φ k (X i)| := by
                rw [ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)]
                exact Finset.sum_congr rfl fun k _ => ENNReal.ofReal_mul (abs_nonneg _)
            _ ≤ ∑ k, ENNReal.ofReal |w φ k| * M :=
                Finset.sum_le_sum fun k _ => by gcongr; exact hz k
            _ = ENNReal.ofReal (∑ k, |w φ k|) * M := by
                rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun k _ => abs_nonneg _]
            _ ≤ ENNReal.ofReal A * M := by gcongr; exact hw φ
      _ = ENNReal.ofReal A * ∫⁻ g, s'.sup (fun h => Φ n X h g) ∂(γn n) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal A * Gc n X F := by gcongr; exact le_Gc n X F s' hs'
  exact sa.trans (sb.trans (by gcongr))


end KPMLPAux

open KPMLPAux in
theorem solution {S : Type} (n : ℕ) (hn : 0 < n) (X : Fin n → S) (H : Set (S → ℝ))
    (σ : ℕ → ℝ → ℝ) (L A : ℕ → ℝ) (hL : ∀ j, 0 ≤ L (j + 1))
    (hσL : ∀ j u v, |σ (j + 1) u - σ (j + 1) v| ≤ L (j + 1) * |u - v|)
    (Mc : ℕ → Set (S → ℝ)) (hM0 : Mc 0 = H)
    (hstep : ∀ j, Mc (j + 1) = {f | ∃ (m : ℕ) (w : Fin m → ℝ) (h : Fin m → S → ℝ),
        (∀ k, h k ∈ Mc j) ∧ ∑ k, |w k| ≤ A (j + 1) ∧ f = fun x => σ (j + 1) (∑ k, w k * h k x)})
    (l : ℕ) :
    let G : Set (S → ℝ) → ENNReal := fun F => ⨆ (s : Finset (S → ℝ)) (_ : ↑s ⊆ F),
        ∫⁻ g, s.sup (fun h => ENNReal.ofReal |(1 / (n : ℝ)) * ∑ i, g i * h (X i)|)
          ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)
    ((∀ j, σ (j + 1) 0 = 0) →
      G (Mc l) ≤ (∏ j ∈ Finset.range l, ENNReal.ofReal (2 * L (j + 1) * A (j + 1))) * G H) ∧
    ((∀ j u, σ (j + 1) (-u) = -σ (j + 1) u) →
      G (Mc l) ≤ (∏ j ∈ Finset.range l, ENNReal.ofReal (L (j + 1) * A (j + 1))) * G H) := by
  intro G
  refine ⟨fun hσ0 => ?_, fun hodd => ?_⟩
  · show Gc n X (Mc l) ≤ _ * Gc n X H
    induction l with
    | zero => simp [hM0]
    | succ l ih =>
      have step : Gc n X (Mc (l + 1)) ≤ ENNReal.ofReal (2 * L (l + 1) * A (l + 1)) * Gc n X (Mc l) := by
        rw [hstep l]
        refine iSup₂_le fun s hs => ?_
        refine (neuron n hn X (Mc l) (σ (l + 1)) (L (l + 1)) (A (l + 1)) (hL l) (hσ0 l) (hσL l) s
          fun φ hφ => hs hφ).trans (le_of_eq ?_)
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by linarith [hL l])]
      rw [Finset.prod_range_succ]
      calc Gc n X (Mc (l + 1)) ≤ ENNReal.ofReal (2 * L (l + 1) * A (l + 1)) * Gc n X (Mc l) := step
        _ ≤ ENNReal.ofReal (2 * L (l + 1) * A (l + 1)) *
            ((∏ j ∈ Finset.range l, ENNReal.ofReal (2 * L (j + 1) * A (j + 1))) * Gc n X H) := by
          gcongr
        _ = _ := by ring
  · show Gc n X (Mc l) ≤ _ * Gc n X H
    induction l with
    | zero => simp [hM0]
    | succ l ih =>
      have step : Gc n X (Mc (l + 1)) ≤ ENNReal.ofReal (L (l + 1) * A (l + 1)) * Gc n X (Mc l) := by
        rw [hstep l]
        refine iSup₂_le fun s hs => ?_
        refine (neuron_odd n hn X (Mc l) (σ (l + 1)) (L (l + 1)) (A (l + 1)) (hL l) (hodd l) (hσL l) s
          fun φ hφ => hs hφ).trans (le_of_eq ?_)
        rw [← mul_assoc, ← ENNReal.ofReal_mul (hL l)]
      rw [Finset.prod_range_succ]
      calc Gc n X (Mc (l + 1)) ≤ ENNReal.ofReal (L (l + 1) * A (l + 1)) * Gc n X (Mc l) := step
        _ ≤ ENNReal.ofReal (L (l + 1) * A (l + 1)) *
            ((∏ j ∈ Finset.range l, ENNReal.ofReal (L (j + 1) * A (j + 1))) * Gc n X H) := by
          gcongr
        _ = _ := by ring
