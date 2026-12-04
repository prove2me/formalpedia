-- Prove2me | solution 1 for QPSpinProfile.lemma_2_6_v2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:38:18.054235+00:00
-- url     : https://prove2.me/submissions/fdf5b318-15b8-4a80-b651-0228b7229511

import Mathlib
import Definitions.hex_e7.hex_54.Def_QPSpinProfile_PauliString
import Theorems.hex_bc.hex_f6.Thm_HighDimProb_Chaining_dudley_integral_inequality_v2
import Theorems.hex_e9.hex_2f.Thm_GaussianMatrix_gaussian_concentration_vector
import Definitions.hex_f7.hex_73.Def_QPSpinProfile_maxEnergy
import Definitions.hex_ae.hex_77.Def_QPSpinProfile_profile
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_58.hex_f8.Def_DeFinettiSDP_Hierarchy_Systems
import Definitions.hex_9f.hex_3c.Def_QPSpinProfile_Hhit
import Theorems.hex_bc.hex_88.Thm_TroppMatrixConcentration_ch4_hermitian_series
import Definitions.hex_f9.hex_1f.Def_QPSpinProfile_coverNum

section
set_option autoImplicit false

namespace QPSpinProfile.Dev.Pauli

open Matrix QPSpinProfile

theorem pm_herm (a : Fin 4) (x y : Fin 2) : star (pauliMat a y x) = pauliMat a x y := by
  fin_cases a <;> fin_cases x <;> fin_cases y <;> simp [pauliMat]

theorem pm_sq (a : Fin 4) (x z : Fin 2) :
    ∑ y, pauliMat a x y * pauliMat a y z = if x = z then 1 else 0 := by
  fin_cases a <;> fin_cases x <;> fin_cases z <;> simp [pauliMat, Fin.sum_univ_two, Matrix.one_apply]

theorem mat_herm {n p : ℕ} (P : PauliString n p) : P.mat.IsHermitian := by
  ext x y
  simp only [conjTranspose_apply, PauliString.mat, of_apply]
  rw [star_prod]
  exact Finset.prod_congr rfl fun i _ => pm_herm _ _ _

theorem mat_sq {n p : ℕ} (P : PauliString n p) : P.mat * P.mat = 1 := by
  ext x z
  simp only [mul_apply, PauliString.mat, of_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => pauliMat (P.1 i) (x i) b * pauliMat (P.1 i) b (z i))]
  simp only [pm_sq]
  rw [Finset.prod_boole, one_apply]
  simp [funext_iff]

theorem card_supp_eq {n p : ℕ} (I : Finset (Fin n)) :
    (Finset.univ.filter (fun P : PauliString n p => P.supp = I)).card ≤ 3 ^ I.card := by
  classical
  have h := Finset.card_le_card_of_injOn (s := Finset.univ.filter (fun P : PauliString n p => P.supp = I))
    (t := (Fintype.piFinset (fun _ : I => (Finset.univ.erase (0 : Fin 4)))))
    (f := fun P i => P.1 i.1) (by
      intro P hP
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hP
      simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_erase, Finset.mem_univ, and_true]
      intro i
      have hi : i.1 ∈ P.supp := hP.symm ▸ i.2
      simpa [PauliString.supp] using hi) (by
      intro P hP Q hQ hPQ
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hP hQ
      apply Subtype.ext
      funext i
      by_cases hi : i ∈ I
      · exact congrFun hPQ ⟨i, hi⟩
      · have h1 : i ∉ P.supp := hP.symm ▸ hi
        have h2 : i ∉ Q.supp := hQ.symm ▸ hi
        simp [PauliString.supp] at h1 h2
        rw [h1, h2])
  refine h.trans ?_
  simp [Fintype.card_piFinset]

theorem supp_card {n p : ℕ} (P : PauliString n p) : P.supp.card = p := P.2

/-- number of Pauli strings of weight p -/
theorem card_pauli (n p : ℕ) : Fintype.card (PauliString n p) ≤ 3 ^ p * n.choose p := by
  classical
  have h : (Finset.univ : Finset (PauliString n p)) ⊆
      (Finset.univ.powersetCard p).biUnion
        (fun I => Finset.univ.filter (fun P : PauliString n p => P.supp = I)) := by
    intro P _
    simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨P.supp, ⟨Finset.subset_univ _, supp_card P⟩, rfl⟩
  have := (Finset.card_le_card h).trans (Finset.card_biUnion_le_card_mul _ _ (3 ^ p) (by
    intro I hI
    rw [Finset.mem_powersetCard] at hI
    exact hI.2 ▸ card_supp_eq I))
  simpa [mul_comm] using this

end QPSpinProfile.Dev.Pauli
end

section
set_option autoImplicit false

namespace QPSpinProfile.Dev.Gauss

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

variable {ι : Type} [Fintype ι]

noncomputable abbrev γ (ι : Type) [Fintype ι] : Measure (ι → ℝ) := Measure.pi fun _ : ι => gaussianReal 0 1

/-- the linear Gaussian functional -/
noncomputable def lin (t : EuclideanSpace ℝ ι) (g : ι → ℝ) : ℝ := ∑ i, t i * g i

theorem lin_eq_inner (t : EuclideanSpace ℝ ι) (g : ι → ℝ) : lin t g = ⟪t, WithLp.toLp 2 g⟫ := by
  rw [PiLp.inner_apply]
  unfold lin
  exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]

theorem lin_sub (t s : EuclideanSpace ℝ ι) (g : ι → ℝ) : lin t g - lin s g = lin (t - s) g := by
  simp only [lin_eq_inner, inner_sub_left]

theorem lin_zero (g : ι → ℝ) : lin (0 : EuclideanSpace ℝ ι) g = 0 := by
  simp [lin_eq_inner]

theorem map_lin (t : EuclideanSpace ℝ ι) :
    (γ ι).map (lin t) = gaussianReal 0 (‖t‖ ^ 2).toNNReal := by
  have h1 : lin t = (innerSL ℝ t) ∘ (WithLp.toLp 2) := by
    funext g
    simp [lin_eq_inner]
  rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), γ, map_pi_eq_stdGaussian,
    IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian,
    innerSL_apply_norm]

theorem lin_meas (t : EuclideanSpace ℝ ι) : Measurable (lin t) := by
  unfold lin
  fun_prop

theorem lin_integrable (t : EuclideanSpace ℝ ι) : Integrable (lin t) (γ ι) := by
  have h : Integrable (id : ℝ → ℝ) ((γ ι).map (lin t)) := by
    rw [map_lin]
    exact (memLp_id_gaussianReal 1).integrable (by simp)
  exact h.comp_measurable (lin_meas t)

theorem lin_mean (t : EuclideanSpace ℝ ι) : ∫ g, lin t g ∂(γ ι) = 0 := by
  have h := integral_map (μ := γ ι) (φ := lin t) (f := fun x : ℝ => x) (lin_meas t).aemeasurable
    aestronglyMeasurable_id
  rw [← h, map_lin, integral_id_gaussianReal]

theorem std_exp : Integrable (fun y : ℝ => Real.exp (y ^ 2 / 4)) (gaussianReal 0 1) ∧
    ∫ y, Real.exp (y ^ 2 / 4) ∂(gaussianReal 0 1) ≤ 2 := by
  have hv : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  have key : ∀ y : ℝ, gaussianPDFReal 0 1 y * Real.exp (y ^ 2 / 4)
      = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1/4) * y ^ 2) := by
    intro y
    unfold gaussianPDFReal
    rw [mul_assoc, ← Real.exp_add]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    congr 2
    ring
  constructor
  · rw [gaussianReal_of_var_ne_zero _ hv, integrable_withDensity_iff_integrable_smul₀'
      (measurable_gaussianPDF _ _).aemeasurable (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)]
    simp only [toReal_gaussianPDF, smul_eq_mul, key]
    exact (integrable_exp_neg_mul_sq (by norm_num)).const_mul _
  · rw [integral_gaussianReal_eq_integral_smul hv]
    simp only [smul_eq_mul, key]
    rw [integral_const_mul, integral_gaussian, inv_mul_le_iff₀ (by positivity), Real.sqrt_le_left
      (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    have := Real.pi_pos
    have h2 : Real.pi / (1 / 4) = 4 * Real.pi := by ring
    rw [h2]
    nlinarith

theorem incr (t s : EuclideanSpace ℝ ι) :
    HighDimProb.Concentration.subgaussianNorm (γ ι) (fun g => lin t g - lin s g) ≤
      ((2 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (dist t s) := by
  have hf : (fun g => lin t g - lin s g) = lin (t - s) := funext fun g => lin_sub t s g
  rw [hf, dist_eq_norm]
  generalize t - s = w
  unfold HighDimProb.Concentration.subgaussianNorm
  rcases eq_or_ne w 0 with hw | hw
  · subst hw
    have h0 : lin (0 : EuclideanSpace ℝ ι) = fun _ => 0 := funext fun g => lin_zero g
    simp only [norm_zero, ENNReal.ofReal_zero, mul_zero, nonpos_iff_eq_zero]
    refine le_antisymm ?_ (zero_le)
    refine ENNReal.le_of_forall_pos_le_add fun e he _ => ?_
    rw [zero_add]
    refine iInf_le_of_le (e : ℝ) (iInf_le_of_le (by exact_mod_cast he) (iInf_le_of_le ?_ (iInf_le_of_le ?_ ?_)))
    · simp [h0]
    · simp [h0]
    · simp
  · have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
    have hmap : (γ ι).map (lin w) = (gaussianReal 0 1).map (fun y => ‖w‖ * y) := by
      rw [map_lin, gaussianReal_map_const_mul, mul_zero, mul_one]
      congr 1
      apply NNReal.eq
      simp
    have hm : Measurable (fun x : ℝ => Real.exp (x ^ 2 / (2 * ‖w‖) ^ 2)) := by fun_prop
    have hcomp : (fun x : ℝ => Real.exp (x ^ 2 / (2 * ‖w‖) ^ 2)) ∘ (fun y => ‖w‖ * y)
        = fun y => Real.exp (y ^ 2 / 4) := by
      funext y
      simp only [Function.comp]
      congr 1
      field_simp
      ring
    have hint : Integrable (fun x : ℝ => Real.exp (x ^ 2 / (2 * ‖w‖) ^ 2)) ((γ ι).map (lin w)) := by
      rw [hmap, integrable_map_measure hm.aestronglyMeasurable (by fun_prop), hcomp]
      exact std_exp.1
    have hint' : Integrable (fun g => Real.exp ((lin w g) ^ 2 / (2 * ‖w‖) ^ 2)) (γ ι) :=
      hint.comp_measurable (lin_meas w)
    have hval : ∫ g, Real.exp ((lin w g) ^ 2 / (2 * ‖w‖) ^ 2) ∂(γ ι) ≤ 2 := by
      have h := integral_map (μ := γ ι) (φ := lin w) (lin_meas w).aemeasurable
        (hm.aestronglyMeasurable (μ := (γ ι).map (lin w)))
      rw [← h, hmap, integral_map (by fun_prop) hm.aestronglyMeasurable]
      have : ∀ y : ℝ, Real.exp ((‖w‖ * y) ^ 2 / (2 * ‖w‖) ^ 2) = Real.exp (y ^ 2 / 4) :=
        fun y => congrFun hcomp y
      simp only [this]
      exact std_exp.2
    refine iInf_le_of_le (2 * ‖w‖) (iInf_le_of_le (by positivity)
      (iInf_le_of_le hint' (iInf_le_of_le hval ?_)))
    rw [ENNReal.ofReal_mul (by norm_num)]
    simp

/-- supremum of the Gaussian functional over a set -/
noncomputable def G (S : Set (EuclideanSpace ℝ ι)) (g : ι → ℝ) : ℝ :=
  sSup ((fun t => lin t g) '' S)

theorem lin_le (t : EuclideanSpace ℝ ι) (x y : ι → ℝ) :
    lin t x - lin t y ≤ ‖t‖ * Real.sqrt (∑ i, (x i - y i) ^ 2) := by
  have h : lin t x - lin t y = ⟪t, WithLp.toLp 2 (x - y)⟫ := by
    rw [lin_eq_inner, lin_eq_inner, WithLp.toLp_sub, inner_sub_right]
  rw [h]
  refine (real_inner_le_norm _ _).trans (le_of_eq ?_)
  rw [EuclideanSpace.norm_eq (WithLp.toLp 2 (x - y))]
  simp

theorem bdd (S : Set (EuclideanSpace ℝ ι)) (R : ℝ) (hS : ∀ t ∈ S, ‖t‖ ≤ R) (g : ι → ℝ) :
    BddAbove ((fun t => lin t g) '' S) := by
  refine ⟨R * ‖WithLp.toLp 2 g‖, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  dsimp only
  rw [lin_eq_inner]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hS t ht) (norm_nonneg _))

theorem le_G (S : Set (EuclideanSpace ℝ ι)) (R : ℝ) (hS : ∀ t ∈ S, ‖t‖ ≤ R) (g : ι → ℝ)
    (t : EuclideanSpace ℝ ι) (ht : t ∈ S) : lin t g ≤ G S g :=
  le_csSup (bdd S R hS g) ⟨t, ht, rfl⟩

theorem G_lip (S : Set (EuclideanSpace ℝ ι)) (hne : S.Nonempty) (R : ℝ) (hS : ∀ t ∈ S, ‖t‖ ≤ R)
    (x y : ι → ℝ) : |G S x - G S y| ≤ R * Real.sqrt (∑ i, (x i - y i) ^ 2) := by
  have key : ∀ x y : ι → ℝ, G S x - G S y ≤ R * Real.sqrt (∑ i, (x i - y i) ^ 2) := by
    intro x y
    rw [sub_le_iff_le_add]
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    have h1 := lin_le t x y
    have h2 : ‖t‖ * Real.sqrt (∑ i, (x i - y i) ^ 2) ≤ R * Real.sqrt (∑ i, (x i - y i) ^ 2) :=
      mul_le_mul_of_nonneg_right (hS t ht) (Real.sqrt_nonneg _)
    have h3 := le_G S R hS y t ht
    dsimp only
    linarith
  rw [abs_sub_le_iff]
  refine ⟨key x y, ?_⟩
  have := key y x
  have e : ∑ i, (y i - x i) ^ 2 = ∑ i, (x i - y i) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by ring
  rwa [e] at this

theorem G_integrable (S : Set (EuclideanSpace ℝ ι)) (hne : S.Nonempty) (R : ℝ) (hR : 0 < R)
    (hS : ∀ t ∈ S, ‖t‖ ≤ R) : Integrable (G S) (γ ι) :=
  (GaussianMatrix.gaussian_concentration_vector (G S) R hR (G_lip S hne R hS) 0 le_rfl).1

/-- integrand attached to a covering number -/
noncomputable def ent (T : Type) [MetricSpace T] (ε : ℝ) : ℝ≥0∞ :=
  if HighDimProb.Chaining.coveringNumber T ε = ⊤ then (⊤ : ℝ≥0∞)
  else ENNReal.ofReal (Real.sqrt (Real.log ((HighDimProb.Chaining.coveringNumber T ε).toNat : ℝ)))

theorem ent_le (F : Finset (EuclideanSpace ℝ ι)) (ε : ℝ) (s : Finset (EuclideanSpace ℝ ι))
    (hF : F.Nonempty) (hs : ∀ t ∈ F, ∃ c ∈ s, dist t c ≤ ε / 2) :
    ent F ε ≤ ENNReal.ofReal (Real.sqrt (Real.log (s.card : ℝ))) := by
  classical
  let pick : EuclideanSpace ℝ ι → F := fun c =>
    if h : ∃ t : F, dist (t : EuclideanSpace ℝ ι) c ≤ ε / 2 then h.choose
    else ⟨hF.choose, hF.choose_spec⟩
  let N : Finset F := s.image pick
  have hN : ∀ t : F, ∃ t' ∈ N, dist t t' ≤ ε := by
    intro t
    obtain ⟨c, hc, htc⟩ := hs t.1 t.2
    refine ⟨pick c, Finset.mem_image_of_mem _ hc, ?_⟩
    have h : ∃ t : F, dist (t : EuclideanSpace ℝ ι) c ≤ ε / 2 := ⟨t, htc⟩
    have hp : dist (pick c : EuclideanSpace ℝ ι) c ≤ ε / 2 := by
      simp only [pick, dif_pos h]
      exact h.choose_spec
    rw [Subtype.dist_eq]
    have := dist_triangle_right (t : EuclideanSpace ℝ ι) (pick c : EuclideanSpace ℝ ι) c
    linarith
  have hle : HighDimProb.Chaining.coveringNumber F ε ≤ (s.card : ℕ∞) := by
    unfold HighDimProb.Chaining.coveringNumber
    refine (iInf_le _ ⟨N, hN⟩).trans ?_
    exact_mod_cast Finset.card_image_le
  have hne : HighDimProb.Chaining.coveringNumber F ε ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.coe_ne_top _) hle
  unfold ent
  rw [if_neg hne]
  have h1 : (HighDimProb.Chaining.coveringNumber F ε).toNat ≤ s.card := by
    have := ENat.toNat_le_toNat hle (ENat.coe_ne_top _)
    simpa using this
  refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
  rcases Nat.eq_zero_or_pos (HighDimProb.Chaining.coveringNumber F ε).toNat with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast h1)

theorem lintegral_half (H : ℝ → ℝ≥0∞) :
    ∫⁻ ε in Set.Ioi (0 : ℝ), H (ε / 2) = 2 * ∫⁻ δ in Set.Ioi (0 : ℝ), H δ := by
  have himg : (fun x : ℝ => 2 * x) '' Set.Ioi 0 = Set.Ioi 0 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact mul_pos two_pos (Set.mem_Ioi.1 hx)
    · intro hy
      exact ⟨y / 2, Set.mem_Ioi.2 (div_pos (Set.mem_Ioi.1 hy) two_pos), by ring⟩
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := Set.Ioi (0 : ℝ))
    (f := fun x => 2 * x) (f' := fun _ => 2) measurableSet_Ioi
    (fun x _ => by simpa using ((hasDerivAt_id x).const_mul 2).hasDerivWithinAt)
    (fun a _ b _ hab => by
      have : 2 * a = 2 * b := hab
      linarith) (fun ε => H (ε / 2))
  rw [himg] at h
  rw [h]
  have e : ∀ x : ℝ, ENNReal.ofReal |(2 : ℝ)| * H (2 * x / 2) = 2 * H x := by
    intro x
    rw [mul_div_cancel_left₀ x two_ne_zero]
    simp
  simp only [e]
  rw [lintegral_const_mul' _ _ (by simp)]

/-- Dudley bound for the Gaussian supremum, with arbitrary-centre coverings -/
theorem sup_bound : ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) [Fintype ι] (S : Set (EuclideanSpace ℝ ι))
    (R : ℝ) (H : ℝ → ℝ≥0∞), S.Nonempty → 0 < R → (∀ t ∈ S, ‖t‖ ≤ R) →
    (∀ δ : ℝ, 0 < δ → H δ = ⊤ ∨ ∃ s : Finset (EuclideanSpace ℝ ι),
      (∀ t ∈ S, ∃ c ∈ s, dist t c ≤ δ) ∧ ENNReal.ofReal (Real.sqrt (Real.log (s.card : ℝ))) ≤ H δ) →
    ENNReal.ofReal (∫ g, G S g ∂(γ ι)) ≤ ENNReal.ofReal C * ∫⁻ δ in Set.Ioi (0 : ℝ), H δ := by
  obtain ⟨C, hC, hD⟩ := HighDimProb.Chaining.dudley_integral_inequality_v2
  refine ⟨C * 4, by positivity, ?_⟩
  intro ι _ S R H hne hR hS hH
  set B := ENNReal.ofReal (C * 4) * ∫⁻ δ in Set.Ioi (0 : ℝ), H δ with hB
  -- finite subsets
  have fin : ∀ (F : Finset (EuclideanSpace ℝ ι)) (hF : F.Nonempty), (↑F ⊆ S) →
      ENNReal.ofReal (∫ g, F.sup' hF (fun t => lin t g) ∂(γ ι)) ≤ B := by
    intro F hF hFS
    haveI : Nonempty F := ⟨⟨hF.choose, hF.choose_spec⟩⟩
    have h := hD (γ ι) (T := F) (fun t g => lin t.1 g) 2
      (fun t => ⟨lin_integrable _, lin_mean _⟩) (fun t s => by
        have := incr (t.1 : EuclideanSpace ℝ ι) s.1
        rwa [Subtype.dist_eq])
    have h1 : ((∫ g, F.sup' hF (fun t => lin t g) ∂(γ ι) : ℝ) : EReal) ≤
        HighDimProb.Chaining.processESup (γ ι) (fun (t : F) g => lin t.1 g) := by
      unfold HighDimProb.Chaining.processESup
      refine le_iSup_of_le ⟨Finset.univ, Finset.univ_nonempty⟩ (le_of_eq ?_)
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
      dsimp only
      apply le_antisymm
      · exact Finset.sup'_le _ _ fun t ht =>
          Finset.le_sup' (fun t : F => lin t.1 g) (Finset.mem_univ ⟨t, ht⟩)
      · exact Finset.sup'_le _ _ fun t _ => Finset.le_sup' (fun t => lin t g) t.2
    have h2 := h1.trans h
    have h3 := EReal.toENNReal_le_toENNReal h2
    rw [EReal.real_coe_toENNReal, EReal.toENNReal_coe] at h3
    refine h3.trans ?_
    have h4 : ∫⁻ ε in Set.Ioi (0 : ℝ), ent F ε ≤ 2 * ∫⁻ δ in Set.Ioi (0 : ℝ), H δ := by
      rw [← lintegral_half]
      refine setLIntegral_mono' measurableSet_Ioi fun ε hε => ?_
      have hε2 : 0 < ε / 2 := div_pos hε two_pos
      rcases hH (ε / 2) hε2 with htop | ⟨s, hs, hle⟩
      · rw [htop]
        exact le_top
      · exact (ent_le F ε s hF (fun t ht => hs t (hFS ht))).trans hle
    change ENNReal.ofReal C * ((2 : ℝ≥0) : ℝ≥0∞) * (∫⁻ ε in Set.Ioi (0 : ℝ), ent F ε) ≤ B
    refine (mul_le_mul_right h4 _).trans (le_of_eq ?_)
    rw [hB, ENNReal.ofReal_mul hC.le]
    have e4 : ENNReal.ofReal 4 = 4 := by simp
    have e2 : ((2 : ℝ≥0) : ℝ≥0∞) = 2 := by simp
    have e22 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
    rw [e4, e2, e22]
    ring
  -- monotone approximation by a dense sequence
  haveI : Nonempty S := hne.to_subtype
  let d : ℕ → S := TopologicalSpace.denseSeq S
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq S
  let F : ℕ → Finset (EuclideanSpace ℝ ι) := fun k =>
    (Finset.range (k + 1)).image (fun j => (d j).1)
  have hF : ∀ k, (F k).Nonempty := fun k => (Finset.nonempty_range_add_one).image _
  have hFS : ∀ k, ↑(F k) ⊆ S := by
    intro k t ht
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 ht
    exact (d j).2
  let M : ℕ → (ι → ℝ) → ℝ := fun k g => (F k).sup' (hF k) (fun t => lin t g)
  have hMi : ∀ k, Integrable (M k) (γ ι) := by
    intro k
    have e : M k = (F k).sup' (hF k) (fun t => lin t) := by
      funext g
      simp [M, Finset.sup'_apply]
    rw [e]
    refine Finset.sup'_induction (hF k) _ (p := fun f => Integrable f (γ ι))
      (fun a ha b hb => ha.sup hb) (fun t _ => lin_integrable t)
  have hmono : ∀ g, Monotone (fun k => M k g) := by
    intro g a b hab
    exact Finset.sup'_mono _ (Finset.image_subset_image (Finset.range_mono (by omega))) (hF a)
  have htend : ∀ g, Filter.Tendsto (fun k => M k g) Filter.atTop (nhds (G S g)) := by
    intro g
    refine tendsto_atTop_isLUB (hmono g) ⟨?_, ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact Finset.sup'_le _ _ fun t ht => le_G S R hS g t (hFS k ht)
    · intro b hb
      refine csSup_le (hne.image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      have hcl : IsClosed {u : S | lin u.1 g ≤ b} := by
        refine isClosed_le ?_ continuous_const
        simp only [lin_eq_inner]
        exact Continuous.inner continuous_subtype_val continuous_const
      have hsub : Set.range d ⊆ {u : S | lin u.1 g ≤ b} := by
        rintro _ ⟨j, rfl⟩
        refine le_trans ?_ (hb ⟨j, rfl⟩)
        exact Finset.le_sup' (fun t => lin t g)
          (Finset.mem_image_of_mem (fun j => (d j).1) (Finset.mem_range.2 (Nat.lt_succ_self j)))
      have : (⟨t, ht⟩ : S) ∈ closure (Set.range d) := hd _
      exact closure_minimal hsub hcl this
  have hlim := integral_tendsto_of_tendsto_of_monotone hMi (G_integrable S hne R hR hS)
    (Filter.Eventually.of_forall hmono) (Filter.Eventually.of_forall htend)
  have hlim' := ENNReal.tendsto_ofReal hlim
  exact le_of_tendsto' hlim' fun k => fin (F k) (hF k) (hFS k)

end QPSpinProfile.Dev.Gauss
end

section
set_option autoImplicit false

namespace QPSpinProfile.Dev.Energy

open Matrix MeasureTheory QPSpinProfile
open QPSpinProfile.Dev.Pauli QPSpinProfile.Dev.Gauss
open scoped ComplexOrder

variable (n p : ℕ)

noncomputable def cst : ℝ := (Real.sqrt (n.choose p : ℝ))⁻¹

/-- embed a profile-like function into Euclidean space with the canonical norm -/
noncomputable def emb (f : PauliString n p → ℝ) : EuclideanSpace ℝ (PauliString n p) :=
  WithLp.toLp 2 (fun P => cst n p * f P)

noncomputable def av (ρ : Matrix (Qubits n) (Qubits n) ℂ) : EuclideanSpace ℝ (PauliString n p) :=
  emb n p (profile p ρ)

theorem emb_apply (f : PauliString n p → ℝ) (P : PauliString n p) :
    emb n p f P = cst n p * f P := rfl

theorem emb_sub (f g : PauliString n p → ℝ) : emb n p f - emb n p g = emb n p (f - g) := by
  ext P
  simp [emb_apply, mul_sub]

theorem cst_sq : cst n p ^ 2 = (n.choose p : ℝ)⁻¹ := by
  unfold cst
  rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

theorem norm_emb_sq (f : PauliString n p → ℝ) :
    ‖emb n p f‖ ^ 2 = (n.choose p : ℝ)⁻¹ * ∑ P, f P ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [emb_apply, mul_pow, cst_sq]

theorem norm_emb (f : PauliString n p → ℝ) : ‖emb n p f‖ = profileNorm f := by
  unfold profileNorm
  rw [← norm_emb_sq, Real.sqrt_sq (norm_nonneg _)]

theorem energy_eq (ρ : Matrix (Qubits n) (Qubits n) ℂ) (g : PauliString n p → ℝ) :
    energy ρ g = lin (av n p ρ) g := by
  unfold energy hamiltonian lin av
  rw [Matrix.smul_mul, trace_smul, Matrix.sum_mul, trace_sum, smul_eq_mul, Complex.re_ofReal_mul,
    Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, emb_apply]
  unfold profile cst
  ring

/-- trace of a product of positive semidefinite matrices is nonnegative -/
theorem trace_mul_nonneg {d : Type} [Fintype d] [DecidableEq d] (M ρ : Matrix d d ℂ)
    (hM : M.PosSemidef) (hρ : ρ.PosSemidef) : 0 ≤ (trace (M * ρ)).re := by
  obtain ⟨B, hB⟩ : ∃ B : Matrix d d ℂ, ρ = Bᴴ * B := by
    open scoped MatrixOrder Matrix.Norms.L2Operator in
    exact (CStarAlgebra.nonneg_iff_eq_star_mul_self).1 hρ.nonneg
  rw [hB, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
  have := (hM.mul_mul_conjTranspose_same B).trace_nonneg
  exact (Complex.le_def.1 this).1

theorem abs_profile_le (ρ : Matrix (Qubits n) (Qubits n) ℂ) (hρ : WildeQIT.IsDensityOperator ρ)
    (P : PauliString n p) : |profile p ρ P| ≤ 1 := by
  have key : ∀ M : Matrix (Qubits n) (Qubits n) ℂ, Mᴴ = M → M * M = 1 → 0 ≤ (trace ((1 - M) * ρ)).re := by
    intro M hh hs
    have h : (1 - M).PosSemidef := by
      have e : (1 - M) = (1/2 : ℝ) • ((1 - M)ᴴ * (1 - M)) := by
        rw [conjTranspose_sub, conjTranspose_one, hh]
        have : (1 - M) * (1 - M) = (1 - M) + (1 - M) := by
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hs, Matrix.one_mul, Matrix.one_mul,
            Matrix.mul_one]
          abel
        rw [this, ← two_smul ℝ (1 - M), smul_smul]
        norm_num
      rw [e]
      exact (posSemidef_conjTranspose_mul_self (1 - M)).smul (by norm_num : (0:ℝ) ≤ 1/2)
    exact trace_mul_nonneg _ _ h hρ.1
  have h1 := key P.mat (mat_herm P).eq (mat_sq P)
  have h2 := key (-P.mat) (by rw [conjTranspose_neg, (mat_herm P).eq]) (by rw [neg_mul_neg, mat_sq])
  rw [Matrix.sub_mul, trace_sub, Matrix.one_mul, hρ.2, Complex.sub_re, Complex.one_re] at h1
  rw [sub_neg_eq_add, Matrix.add_mul, trace_add, Matrix.one_mul, hρ.2, Complex.add_re,
    Complex.one_re] at h2
  unfold profile
  rw [abs_le]
  constructor <;> linarith

theorem norm_av_le (hpn : p ≤ n) (ρ : Matrix (Qubits n) (Qubits n) ℂ)
    (hρ : WildeQIT.IsDensityOperator ρ) : ‖av n p ρ‖ ≤ Real.sqrt 3 ^ p := by
  have hch : (0 : ℝ) < n.choose p := by exact_mod_cast Nat.choose_pos hpn
  have h : ‖av n p ρ‖ ^ 2 ≤ (3 : ℝ) ^ p := by
    unfold av
    rw [norm_emb_sq, inv_mul_le_iff₀ hch]
    have h1 : ∑ P : PauliString n p, profile p ρ P ^ 2 ≤ ∑ _P : PauliString n p, (1 : ℝ) := by
      refine Finset.sum_le_sum fun P _ => ?_
      rw [sq_le_one_iff_abs_le_one]
      exact abs_profile_le n p ρ hρ P
    refine h1.trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, mul_comm, Finset.card_univ]
    exact_mod_cast card_pauli n p
  have e : (3 : ℝ) ^ p = (Real.sqrt 3 ^ p) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
  rw [e] at h
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h

theorem maxEnergy_eq (C : Set (Matrix (Qubits n) (Qubits n) ℂ)) :
    maxEnergy n p C = G (av n p '' C) := by
  funext g
  unfold maxEnergy G
  rw [Set.image_image]
  simp only [energy_eq]

end QPSpinProfile.Dev.Energy
end

section
set_option autoImplicit false

namespace QPSpinProfile.Dev.L25

open Matrix MeasureTheory ProbabilityTheory QPSpinProfile TroppMatrixConcentration
open QPSpinProfile.Dev.Pauli
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

section general

variable {d : Type} [Fintype d] [DecidableEq d]

theorem spec_finite (M : Matrix d d ℂ) : (spectrum ℝ M).Finite := by
  have h : (spectrum ℂ M).Finite := M.finite_spectrum
  have : spectrum ℝ M = (algebraMap ℝ ℂ) ⁻¹' spectrum ℂ M := (spectrum.preimage_algebraMap ℂ).symm
  rw [this]
  exact h.preimage (Complex.ofReal_injective.injOn)

theorem le_iff_lmax [Nonempty d] (M : Matrix d d ℂ) (hM : M.IsHermitian) (r : ℝ) :
    M ≤ algebraMap ℝ (Matrix d d ℂ) r ↔ TroppMatrixConcentration.lambdaMax M ≤ r := by
  have hs : IsSelfAdjoint M := hM
  have hne : (spectrum ℝ M).Nonempty := ContinuousFunctionalCalculus.spectrum_nonempty M hs
  rw [le_algebraMap_iff_spectrum_le (ha := hs)]
  unfold TroppMatrixConcentration.lambdaMax
  rw [csSup_le_iff (spec_finite M).bddAbove hne]

theorem le_lmax [Nonempty d] (M : Matrix d d ℂ) (x : ℝ) (hx : x ∈ spectrum ℝ M) :
    x ≤ TroppMatrixConcentration.lambdaMax M :=
  le_csSup (spec_finite M).bddAbove hx

theorem lmax_lip [Nonempty d] (A B : Matrix d d ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    TroppMatrixConcentration.lambdaMax A ≤ TroppMatrixConcentration.lambdaMax B + ‖A - B‖ := by
  rw [← le_iff_lmax A hA, map_add]
  have h1 : B ≤ algebraMap ℝ (Matrix d d ℂ) (TroppMatrixConcentration.lambdaMax B) :=
    (le_iff_lmax B hB _).2 le_rfl
  have h2 : A - B ≤ algebraMap ℝ (Matrix d d ℂ) ‖A - B‖ :=
    IsSelfAdjoint.le_algebraMap_norm_self (hA.sub hB)
  have := add_le_add h1 h2
  rwa [add_sub_cancel] at this

theorem opNormInf_le (H : Matrix d d ℂ) : DeFinettiSDP.Hierarchy.opNormInf H ≤ ‖H‖ := by
  unfold DeFinettiSDP.Hierarchy.opNormInf
  rw [Real.sqrt_le_left (norm_nonneg _)]
  refine Real.iSup_le (fun i => ?_) (sq_nonneg _)
  haveI : Nonempty d := ⟨i⟩
  have hmem := (Matrix.isHermitian_conjTranspose_mul_self H).eigenvalues_mem_spectrum_real i
  have h := spectrum.norm_le_norm_of_mem hmem
  refine (le_abs_self _).trans (h.trans ?_)
  rw [Matrix.l2_opNorm_conjTranspose_mul_self, sq]

end general

section main

variable (n p m : ℕ)

abbrev Adm := {J : Finset (Fin n) // J ∈ admissible n m}
abbrev Idx := Qubits n × (Adm n m × Bool)

noncomputable def cst : ℝ := (Real.sqrt (n.choose p : ℝ))⁻¹

def sgn (b : Bool) : ℝ := if b then 1 else -1

noncomputable def coef (P : PauliString n p) (k : Adm n m × Bool) : ℝ :=
  if P.supp ⊆ k.1.1 then 0 else sgn k.2 * cst n p

noncomputable def Ab (P : PauliString n p) : Matrix (Idx n m) (Idx n m) ℂ :=
  blockDiagonal (fun k => ((coef n p m P k : ℝ) : ℂ) • P.mat)

theorem Ab_herm (P : PauliString n p) : (Ab n p m P).IsHermitian := by
  unfold Ab Matrix.IsHermitian
  rw [blockDiagonal_conjTranspose]
  congr 1
  funext k
  rw [conjTranspose_smul, (mat_herm P).eq]
  simp

noncomputable def cnt (J : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter (fun P : PauliString n p => ¬ P.supp ⊆ J)).card

theorem coef_sq (P : PauliString n p) (k : Adm n m × Bool) :
    coef n p m P k * coef n p m P k = if ¬ P.supp ⊆ k.1.1 then cst n p ^ 2 else 0 := by
  unfold coef sgn
  by_cases h : P.supp ⊆ k.1.1
  · simp [h]
  · cases k.2 <;> simp [h, sq]

theorem sum_sq : ∑ P : PauliString n p, (Ab n p m P) ^ 2
    = diagonal (fun x : Idx n m => (((cnt n p x.2.1.1 : ℝ) * cst n p ^ 2 : ℝ) : ℂ)) := by
  have h1 : ∀ P : PauliString n p, (Ab n p m P) ^ 2 =
      blockDiagonal (fun k => (((coef n p m P k * coef n p m P k : ℝ)) : ℂ) •
        (1 : Matrix (Qubits n) (Qubits n) ℂ)) := by
    intro P
    rw [sq]
    unfold Ab
    rw [← blockDiagonal_mul]
    congr 1
    funext k
    rw [smul_mul_smul_comm, mat_sq]
    push_cast
    rfl
  simp only [h1]
  ext ⟨a, k⟩ ⟨b, l⟩
  rw [Matrix.sum_apply]
  simp only [blockDiagonal_apply, diagonal_apply, Prod.mk.injEq]
  by_cases hkl : k = l
  · subst hkl
    simp only [if_true, and_true, Matrix.smul_apply, one_apply]
    by_cases hab : a = b
    · simp only [hab, if_true, smul_eq_mul, mul_one]
      rw [← Complex.ofReal_sum]
      congr 1
      simp only [coef_sq]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      rfl
    · simp [hab]
  · simp [hkl]

theorem cnt_le (hp : 1 ≤ p) (J : Finset (Fin n)) (hJ : J ∈ admissible n m) (hn : 1 ≤ n) :
    (cnt n p J : ℝ) * n ≤ 3 ^ p * p * m * n.choose p := by
  classical
  have hm : (Finset.univ \ J).card ≤ m := by
    simpa [admissible] using hJ
  have h1 : cnt n p J ≤ ∑ s ∈ Finset.univ \ J, ∑ I ∈ (Finset.univ.powersetCard p).filter (fun I => s ∈ I),
      (Finset.univ.filter (fun P : PauliString n p => P.supp = I)).card := by
    have hsub : Finset.univ.filter (fun P : PauliString n p => ¬ P.supp ⊆ J) ⊆
        (Finset.univ \ J).biUnion (fun s => ((Finset.univ.powersetCard p).filter (fun I => s ∈ I)).biUnion
          (fun I => Finset.univ.filter (fun P : PauliString n p => P.supp = I))) := by
      intro P hP
      rw [Finset.mem_filter] at hP
      obtain ⟨s, hsP, hsJ⟩ := Finset.not_subset.1 hP.2
      simp only [Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨s, hsJ, P.supp, ⟨⟨Finset.subset_univ _, supp_card P⟩, hsP⟩, rfl⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    exact Finset.sum_le_sum fun s _ => Finset.card_biUnion_le
  have h2 : ∀ s : Fin n, ((Finset.univ.powersetCard p).filter (fun I : Finset (Fin n) => s ∈ I)).card
      ≤ (n - 1).choose (p - 1) := by
    intro s
    have h := Finset.card_le_card_of_injOn
      (s := (Finset.univ.powersetCard p).filter (fun I : Finset (Fin n) => s ∈ I))
      (t := (Finset.univ.erase s).powersetCard (p - 1))
      (f := fun I => I.erase s) (by
        intro I hI
        simp only [Finset.coe_filter, Finset.mem_powersetCard, Set.mem_setOf_eq] at hI
        simp only [Finset.mem_coe, Finset.mem_powersetCard]
        refine ⟨Finset.erase_subset_erase _ (Finset.subset_univ _), ?_⟩
        rw [Finset.card_erase_of_mem hI.2, hI.1.2]) (by
        intro I hI K hK hIK
        simp only [Finset.coe_filter, Set.mem_setOf_eq] at hI hK
        have := congrArg (insert s) hIK
        simpa [Finset.insert_erase hI.2, Finset.insert_erase hK.2] using this)
    simpa using h
  have h3 : cnt n p J ≤ m * ((n - 1).choose (p - 1) * 3 ^ p) := by
    refine h1.trans ?_
    have : ∀ s ∈ Finset.univ \ J, (∑ I ∈ (Finset.univ.powersetCard p).filter (fun I => s ∈ I),
        (Finset.univ.filter (fun P : PauliString n p => P.supp = I)).card)
        ≤ (n - 1).choose (p - 1) * 3 ^ p := by
      intro s _
      refine (Finset.sum_le_card_nsmul _ _ (3 ^ p) ?_).trans ?_
      · intro I hI
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hI
        exact hI.1.2 ▸ card_supp_eq I
      · rw [smul_eq_mul]
        exact Nat.mul_le_mul_right _ (h2 s)
    refine (Finset.sum_le_card_nsmul _ _ _ this).trans ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ hm
  have h4 : n * (n - 1).choose (p - 1) = n.choose p * p := by
    have := Nat.add_one_mul_choose_eq (n - 1) (p - 1)
    rwa [Nat.sub_add_cancel hn, Nat.sub_add_cancel hp] at this
  have h5 : cnt n p J * n ≤ 3 ^ p * p * m * n.choose p := by
    refine (Nat.mul_le_mul_right n h3).trans (le_of_eq ?_)
    calc m * ((n - 1).choose (p - 1) * 3 ^ p) * n
        = m * 3 ^ p * (n * (n - 1).choose (p - 1)) := by ring
      _ = _ := by rw [h4]; ring
  exact_mod_cast h5

noncomputable def Yb (g : PauliString n p → ℝ) : Matrix (Idx n m) (Idx n m) ℂ :=
  ∑ P, g P • Ab n p m P

theorem Yb_eq (g : PauliString n p → ℝ) :
    Yb n p m g = blockDiagonal (fun k => ∑ P, g P • (((coef n p m P k : ℝ) : ℂ) • P.mat)) := by
  unfold Yb Ab
  ext ⟨a, k⟩ ⟨b, l⟩
  by_cases h : k = l
  · subst h
    simp [Matrix.sum_apply, blockDiagonal_apply]
  · simp [Matrix.sum_apply, blockDiagonal_apply, h]

theorem block_eq (g : PauliString n p → ℝ) (J : Adm n m) (b : Bool) :
    (∑ P, g P • (((coef n p m P (J, b) : ℝ) : ℂ) • P.mat)) = (sgn b) • Hhit n p J.1 g := by
  have hH : Hhit n p J.1 g = (((cst n p : ℝ)) : ℂ) •
      ∑ P ∈ Finset.univ.filter (fun P : PauliString n p => ¬ P.supp ⊆ J.1), ((g P : ℝ) : ℂ) • P.mat := by
    unfold Hhit hamiltonian Hsub cst
    rw [← smul_sub]
    congr 1
    rw [sub_eq_iff_eq_add', Finset.sum_filter_add_sum_filter_not]
  rw [hH, Finset.sum_filter, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  unfold coef
  by_cases h : P.supp ⊆ J.1
  · simp [h]
  · simp only [h, if_false, not_false_eq_true, if_true]
    ext x y
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    push_cast
    ring

theorem Yb_herm (g : PauliString n p → ℝ) : (Yb n p m g).IsHermitian := by
  unfold Yb Matrix.IsHermitian
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [conjTranspose_smul, (Ab_herm n p m P).eq]
  simp

theorem Hhit_herm (g : PauliString n p → ℝ) (J : Finset (Fin n)) : (Hhit n p J g).IsHermitian := by
  have h : ∀ s : Finset (PauliString n p),
      (∑ P ∈ s, ((g P : ℝ) : ℂ) • P.mat).IsHermitian := by
    intro s
    unfold Matrix.IsHermitian
    rw [conjTranspose_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [conjTranspose_smul, (mat_herm P).eq]
    simp
  have h2 : ∀ (c : ℝ) (M : Matrix (Qubits n) (Qubits n) ℂ), M.IsHermitian →
      ((c : ℂ) • M).IsHermitian := by
    intro c M hM
    unfold Matrix.IsHermitian
    rw [conjTranspose_smul, hM.eq]
    simp
  unfold Hhit hamiltonian Hsub
  exact (h2 _ _ (h _)).sub (h2 _ _ (h _))

end main

section final

variable (n p m : ℕ)

instance : Nonempty (Adm n m) := ⟨⟨Finset.univ, by simp [admissible]⟩⟩

noncomputable def dd : ℕ := Fintype.card (Idx n m)

noncomputable def eqv : Idx n m ≃ Fin (dd n m) := Fintype.equivFin _

instance : NeZero (dd n m) := ⟨by unfold dd; exact Fintype.card_ne_zero⟩

noncomputable def Yd (g : PauliString n p → ℝ) : Matrix (Fin (dd n m)) (Fin (dd n m)) ℂ :=
  (Yb n p m g).submatrix (eqv n m).symm (eqv n m).symm

theorem Yd_herm (g : PauliString n p → ℝ) : (Yd n p m g).IsHermitian :=
  (Yb_herm n p m g).submatrix _

theorem block_le (g : PauliString n p → ℝ) (J : Adm n m) (b : Bool) :
    (sgn b) • Hhit n p J.1 g ≤ algebraMap ℝ _ (TroppMatrixConcentration.lambdaMax (Yd n p m g)) := by
  set r := TroppMatrixConcentration.lambdaMax (Yd n p m g) with hr
  have hY : Yd n p m g ≤ algebraMap ℝ _ r := (le_iff_lmax _ (Yd_herm n p m g) r).2 le_rfl
  rw [Matrix.le_iff] at hY
  rw [Matrix.le_iff]
  have h := hY.submatrix (fun a : Qubits n => eqv n m (a, (J, b)))
  have heq : (algebraMap ℝ (Matrix (Fin (dd n m)) (Fin (dd n m)) ℂ) r - Yd n p m g).submatrix
      (fun a : Qubits n => eqv n m (a, (J, b))) (fun a : Qubits n => eqv n m (a, (J, b)))
      = algebraMap ℝ (Matrix (Qubits n) (Qubits n) ℂ) r - (sgn b) • Hhit n p J.1 g := by
    rw [← block_eq n p m g J b]
    ext x y
    simp only [submatrix_apply, Matrix.sub_apply, Yd, Equiv.symm_apply_apply, Yb_eq,
      blockDiagonal_apply, if_true, algebraMap_matrix_apply, EmbeddingLike.apply_eq_iff_eq,
      Prod.mk.injEq, and_true]
  rwa [heq] at h

theorem opN_le (g : PauliString n p → ℝ) (J : Adm n m) :
    DeFinettiSDP.Hierarchy.opNormInf (Hhit n p J.1 g)
      ≤ TroppMatrixConcentration.lambdaMax (Yd n p m g) := by
  set r := TroppMatrixConcentration.lambdaMax (Yd n p m g) with hr
  have key : ∀ b : Bool, (sgn b) • Hhit n p J.1 g ≤ algebraMap ℝ _ r := block_le n p m g J
  have hH := Hhit_herm n p g J.1
  have h1 := key true
  have h2 := key false
  simp only [sgn, if_true, one_smul, Bool.false_eq_true, if_false, neg_smul] at h1 h2
  rw [le_iff_lmax _ hH] at h1
  rw [le_iff_lmax _ hH.neg] at h2
  refine (opNormInf_le _).trans ?_
  rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum (a := Hhit n p J.1 g) hH with h | h
  · exact (le_lmax _ _ h).trans h1
  · have : ‖Hhit n p J.1 g‖ ∈ spectrum ℝ (-Hhit n p J.1 g) := by
      rw [← spectrum.neg_eq]
      simpa using h
    exact (le_lmax _ _ this).trans h2

theorem lmax_nonneg (g : PauliString n p → ℝ) :
    0 ≤ TroppMatrixConcentration.lambdaMax (Yd n p m g) := by
  have J : Adm n m := Classical.arbitrary _
  exact (Real.sqrt_nonneg _).trans (opN_le n p m g J)

theorem lmax_integrable :
    Integrable (fun g => TroppMatrixConcentration.lambdaMax (Yd n p m g)) (gaussMeasure n p) := by
  let A : PauliString n p → Matrix (Fin (dd n m)) (Fin (dd n m)) ℂ :=
    fun P => (Ab n p m P).submatrix (eqv n m).symm (eqv n m).symm
  have hY : ∀ g, Yd n p m g = ∑ P, g P • A P := by
    intro g
    ext x y
    simp [Yd, Yb, A, Matrix.sum_apply]
  have hcont : Continuous (fun g => Yd n p m g) := by
    simp only [hY]
    exact continuous_finsetSum _ fun P _ => (continuous_apply P).smul continuous_const
  have hlm : Continuous (fun g => TroppMatrixConcentration.lambdaMax (Yd n p m g)) := by
    rw [continuous_iff_continuousAt]
    intro g0
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Filter.Tendsto (fun g => ‖Yd n p m g - Yd n p m g0‖) (nhds g0) (nhds 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 (hcont.tendsto g0)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun g => ?_) h0
    rw [Real.norm_eq_abs, abs_sub_le_iff]
    have a := lmax_lip _ _ (Yd_herm n p m g) (Yd_herm n p m g0)
    have b := lmax_lip _ _ (Yd_herm n p m g0) (Yd_herm n p m g)
    rw [norm_sub_rev] at b
    constructor <;> linarith
  have hint : Integrable (fun g : PauliString n p → ℝ => ∑ P, |g P| * ‖A P‖) (gaussMeasure n p) := by
    refine integrable_finsetSum _ fun P _ => Integrable.mul_const ?_ _
    have h1 : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 1).integrable (by simp)
    have := (measurePreserving_eval (fun _ : PauliString n p => gaussianReal 0 1) P).integrable_comp_of_integrable h1
    exact this.abs
  refine hint.mono' hlm.aestronglyMeasurable (Filter.Eventually.of_forall fun g => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (lmax_nonneg n p m g)]
  have h1 : TroppMatrixConcentration.lambdaMax (Yd n p m g) ≤ ‖Yd n p m g‖ := by
    rw [← le_iff_lmax _ (Yd_herm n p m g)]
    exact IsSelfAdjoint.le_algebraMap_norm_self (Yd_herm n p m g)
  refine h1.trans ?_
  rw [hY]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun P _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]

theorem expect_le (hp : 2 ≤ p) (hpn : p ≤ n) :
    ∫ g, TroppMatrixConcentration.lambdaMax (Yd n p m g) ∂(gaussMeasure n p)
      ≤ 3 * Real.sqrt 3 ^ p * Real.sqrt ((p : ℝ) * m) := by
  have hn : 1 ≤ n := by omega
  haveI : IsProbabilityMeasure (gaussMeasure n p) := by unfold gaussMeasure; infer_instance
  let σ := (Fintype.equivFin (PauliString n p)).symm
  let A : Fin (Fintype.card (PauliString n p)) → Matrix (Fin (dd n m)) (Fin (dd n m)) ℂ :=
    fun k => (Ab n p m (σ k)).submatrix (eqv n m).symm (eqv n m).symm
  have hA : ∀ k, (A k).IsHermitian := fun k => (Ab_herm n p m _).submatrix _
  let gg : Fin (Fintype.card (PauliString n p)) → (PauliString n p → ℝ) → ℝ := fun k ω => ω (σ k)
  have hmeas : ∀ k, Measurable (gg k) := fun k => measurable_pi_apply _
  have hindep : iIndepFun gg (gaussMeasure n p) := by
    have h : iIndepFun (fun (P : PauliString n p) (ω : PauliString n p → ℝ) => ω P)
        (gaussMeasure n p) :=
      iIndepFun_pi (X := fun _ x => x) (fun _ => aemeasurable_id)
    exact h.precomp σ.injective
  have hlaw : (∀ k, standardGaussianLaw (gaussMeasure n p) (gg k)) ∨
      (∀ k, rademacherLaw (gaussMeasure n p) (gg k)) := by
    left
    intro k
    exact (measurePreserving_eval (fun _ : PauliString n p => gaussianReal 0 1) (σ k)).map_eq
  have H := ch4_hermitian_series (gaussMeasure n p) A hA gg hmeas hindep hlaw
  dsimp only at H
  have hY : ∀ ω, ∑ k, gg k ω • A k = Yd n p m ω := by
    intro ω
    ext x y
    simp only [Yd, Yb, A, gg, Matrix.sum_apply, submatrix_apply, Matrix.smul_apply]
    exact Equiv.sum_comp σ (fun P => ω P • Ab n p m P ((eqv n m).symm x) ((eqv n m).symm y))
  simp only [hY] at H
  obtain ⟨hv, hE, -⟩ := H
  refine hE.trans ?_
  rw [hv]
  set v := TroppMatrixConcentration.spectralNorm (∑ k, A k ^ 2) with hvdef
  have hsum : ∑ k, A k ^ 2 = diagonal (fun x : Fin (dd n m) =>
      (((cnt n p ((eqv n m).symm x).2.1.1 : ℝ) * cst n p ^ 2 : ℝ) : ℂ)) := by
    have h1 : ∑ k, A k ^ 2 = (∑ P : PauliString n p, (Ab n p m P) ^ 2).submatrix
        (eqv n m).symm (eqv n m).symm := by
      have h2 : ∀ k, A k ^ 2 = ((Ab n p m (σ k)) ^ 2).submatrix (eqv n m).symm (eqv n m).symm := by
        intro k
        simp only [A, sq]
        rw [submatrix_mul_equiv]
      simp only [h2]
      ext x y
      simp only [Matrix.sum_apply, submatrix_apply]
      exact Equiv.sum_comp σ (fun P => (Ab n p m P ^ 2) ((eqv n m).symm x) ((eqv n m).symm y))
    rw [h1, sum_sq, submatrix_diagonal_equiv]
    rfl
  have hv0 : 0 ≤ v := norm_nonneg _
  have hvle : v ≤ 3 ^ p * p * m / n := by
    rw [hvdef, hsum]
    unfold TroppMatrixConcentration.spectralNorm
    rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by positivity)]
    intro x
    have hc := cnt_le n p m (by omega) ((eqv n m).symm x).2.1.1 ((eqv n m).symm x).2.1.2 hn
    have hch : (0 : ℝ) < n.choose p := by exact_mod_cast Nat.choose_pos hpn
    have hcst : cst n p ^ 2 = (n.choose p : ℝ)⁻¹ := by
      unfold cst
      rw [inv_pow, Real.sq_sqrt hch.le]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), hcst, ← div_eq_mul_inv,
      div_le_div_iff₀ hch (by exact_mod_cast hn)]
    exact hc
  have hd : Real.log (dd n m) ≤ 3 * n := by
    have h1 : dd n m ≤ 2 ^ (2 * n + 1) := by
      unfold dd
      have hadm : Fintype.card (Adm n m) ≤ 2 ^ n := by
        refine (Fintype.card_subtype_le _).trans ?_
        simp
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      calc 2 ^ n * (Fintype.card (Adm n m) * 2) ≤ 2 ^ n * (2 ^ n * 2) := by gcongr
        _ = 2 ^ (2 * n + 1) := by ring
    have hpos : (0 : ℝ) < dd n m := by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have h2 : Real.log (dd n m) ≤ Real.log ((2 : ℝ) ^ (2 * n + 1)) :=
      Real.log_le_log hpos (by exact_mod_cast h1)
    rw [Real.log_pow] at h2
    refine h2.trans ?_
    have hl : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    nlinarith
  have hld : 0 ≤ Real.log (dd n m) := Real.log_natCast_nonneg _
  have hfin : 2 * v * Real.log (dd n m) ≤ (3 * Real.sqrt 3 ^ p * Real.sqrt ((p : ℝ) * m)) ^ 2 := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h3 : (3 * Real.sqrt 3 ^ p * Real.sqrt ((p : ℝ) * m)) ^ 2 = 9 * (3 ^ p * p * m) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm p 2, pow_mul,
        Real.sq_sqrt (by norm_num)]
      ring
    rw [h3]
    have h4 : 2 * v * Real.log (dd n m) ≤ 2 * (3 ^ p * p * m / n) * (3 * n) := by
      gcongr
    refine h4.trans ?_
    have : 2 * (3 ^ p * p * m / n : ℝ) * (3 * n) = 6 * (3 ^ p * p * m) := by
      field_simp
      ring
    rw [this]
    have : (0 : ℝ) ≤ 3 ^ p * p * m := by positivity
    linarith
  calc Real.sqrt (2 * v * Real.log (dd n m))
      ≤ Real.sqrt ((3 * Real.sqrt 3 ^ p * Real.sqrt ((p : ℝ) * m)) ^ 2) := Real.sqrt_le_sqrt hfin
    _ = _ := Real.sqrt_sq (by positivity)

end final

end QPSpinProfile.Dev.L25

namespace QPSpinProfile

open MeasureTheory

end QPSpinProfile
end

section
set_option autoImplicit false

namespace QPSpinProfile.Dev.L26

open Matrix MeasureTheory ProbabilityTheory QPSpinProfile
open QPSpinProfile.Dev.Pauli QPSpinProfile.Dev.Gauss QPSpinProfile.Dev.Energy
open scoped ENNReal NNReal RealInnerProductSpace ComplexOrder

variable (n p : ℕ)

abbrev V := EuclideanSpace ℝ (PauliString n p)

noncomputable def mask (J : Finset (Fin n)) : V n p →ₗ[ℝ] V n p where
  toFun v := WithLp.toLp 2 (fun P => if P.supp ⊆ J then v P else 0)
  map_add' v w := by
    ext P
    by_cases h : P.supp ⊆ J <;> simp [h]
  map_smul' c v := by
    ext P
    by_cases h : P.supp ⊆ J <;> simp [h]

theorem mask_apply (J : Finset (Fin n)) (v : V n p) (P : PauliString n p) :
    mask n p J v P = if P.supp ⊆ J then v P else 0 := rfl

theorem mask_norm_le (J : Finset (Fin n)) (v : V n p) : ‖mask n p J v‖ ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun P _ => ?_
  rw [mask_apply]
  split_ifs
  · exact le_rfl
  · simpa using sq_nonneg (v P)

theorem mask_emb (J : Finset (Fin n)) (f : PauliString n p → ℝ) :
    mask n p J (emb n p f) = emb n p (coordProj J f) := by
  ext P
  rw [mask_apply, emb_apply, emb_apply]
  unfold coordProj
  split_ifs <;> simp

noncomputable def avL : Matrix (Qubits n) (Qubits n) ℂ →ₗ[ℝ] V n p where
  toFun ρ := av n p ρ
  map_add' ρ σ := by
    ext P
    simp [av, emb_apply, profile, Matrix.mul_add, trace_add, mul_add]
  map_smul' c ρ := by
    ext P
    simp [av, emb_apply, profile, trace_smul]
    ring

variable (Bn : Set (Matrix (Qubits n) (Qubits n) ℂ))

def K (J : Finset (Fin n)) : Set (V n p) :=
  closure (convexHull ℝ ((fun σ => mask n p J (av n p σ)) '' Bn))

theorem K_conv (J : Finset (Fin n)) : Convex ℝ (K n p Bn J) := (convex_convexHull ℝ _).closure

theorem K_ne (hB : Bn.Nonempty) (J : Finset (Fin n)) : (K n p Bn J).Nonempty :=
  ((hB.image _).convexHull).closure

theorem proj_exists (hB : Bn.Nonempty) (J : Finset (Fin n)) (x : V n p) :
    ∃ v ∈ K n p Bn J, ‖x - v‖ = ⨅ w : K n p Bn J, ‖x - w‖ :=
  exists_norm_eq_iInf_of_complete_convex (K_ne n p Bn hB J) isClosed_closure.isComplete
    (K_conv n p Bn J) x

noncomputable def proj (hB : Bn.Nonempty) (J : Finset (Fin n)) (x : V n p) : V n p :=
  (proj_exists n p Bn hB J x).choose

theorem proj_mem (hB : Bn.Nonempty) (J : Finset (Fin n)) (x : V n p) :
    proj n p Bn hB J x ∈ K n p Bn J := (proj_exists n p Bn hB J x).choose_spec.1

theorem proj_inner (hB : Bn.Nonempty) (J : Finset (Fin n)) (x : V n p) :
    ∀ w ∈ K n p Bn J, ⟪x - proj n p Bn hB J x, w - proj n p Bn hB J x⟫ ≤ 0 :=
  (norm_eq_iInf_iff_real_inner_le_zero (K_conv n p Bn J) (proj_mem n p Bn hB J x)).1
    (proj_exists n p Bn hB J x).choose_spec.2

theorem proj_min (hB : Bn.Nonempty) (J : Finset (Fin n)) (x w : V n p) (hw : w ∈ K n p Bn J) :
    ‖x - proj n p Bn hB J x‖ ≤ ‖x - w‖ := by
  unfold proj
  rw [(proj_exists n p Bn hB J x).choose_spec.2]
  exact ciInf_le ⟨0, by rintro _ ⟨z, rfl⟩; exact norm_nonneg _⟩ (⟨w, hw⟩ : K n p Bn J)

noncomputable def res (hB : Bn.Nonempty) (J : Finset (Fin n)) (x : V n p) : V n p :=
  x - proj n p Bn hB J x

theorem res_nonexp (hB : Bn.Nonempty) (J : Finset (Fin n)) (x y : V n p) :
    ‖res n p Bn hB J x - res n p Bn hB J y‖ ≤ ‖x - y‖ := by
  have h1 := proj_inner n p Bn hB J x _ (proj_mem n p Bn hB J y)
  have h2 := proj_inner n p Bn hB J y _ (proj_mem n p Bn hB J x)
  unfold res
  set a := proj n p Bn hB J x
  set b := proj n p Bn hB J y
  have h3 : 0 ≤ ⟪(x - a) - (y - b), a - b⟫ := by
    rw [inner_sub_left]
    have e : ⟪x - a, b - a⟫ = -⟪x - a, a - b⟫ := by
      rw [← inner_neg_right, neg_sub]
    linarith
  have e : x - y = ((x - a) - (y - b)) + (a - b) := by abel
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), e, norm_add_sq_real]
  nlinarith [sq_nonneg ‖a - b‖]

theorem hit_eq (J : Finset (Fin n)) (ρ : Matrix (Qubits n) (Qubits n) ℂ) (g : PauliString n p → ℝ) :
    (trace (Hhit n p J g * ρ)).re = lin (av n p ρ - mask n p J (av n p ρ)) g := by
  have h1 : (trace (Hsub n p J g * ρ)).re = lin (mask n p J (av n p ρ)) g := by
    unfold Hsub lin
    rw [Matrix.smul_mul, trace_smul, Matrix.sum_mul, trace_sum, smul_eq_mul, Complex.re_ofReal_mul,
      Complex.re_sum, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [mask_apply]
    split_ifs
    · rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      unfold av
      rw [emb_apply]
      unfold profile Energy.cst
      ring
    · simp
  unfold Hhit
  rw [Matrix.sub_mul, trace_sub, Complex.sub_re, h1, ← lin_sub]
  have h2 := energy_eq n p ρ g
  unfold energy at h2
  rw [h2]

/-- the uniform bound for the hit terms -/
noncomputable def Γ (m : ℕ) (g : PauliString n p → ℝ) : ℝ :=
  TroppMatrixConcentration.lambdaMax (L25.Yd n p m g)

theorem hit_abs (m : ℕ) (J : Finset (Fin n)) (hJ : J ∈ admissible n m)
    (ρ : Matrix (Qubits n) (Qubits n) ℂ) (hρ : WildeQIT.IsDensityOperator ρ)
    (g : PauliString n p → ℝ) : |(trace (Hhit n p J g * ρ)).re| ≤ Γ n p m g := by
  have key : ∀ b : Bool, L25.sgn b * (trace (Hhit n p J g * ρ)).re ≤ Γ n p m g := by
    intro b
    have h := L25.block_le n p m g ⟨J, hJ⟩ b
    open scoped MatrixOrder in rw [Matrix.le_iff] at h
    have h2 := trace_mul_nonneg _ ρ h hρ.1
    rw [Matrix.sub_mul, trace_sub, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
      trace_smul, Matrix.smul_mul, trace_smul, hρ.2, Complex.sub_re, Complex.smul_re,
      Complex.smul_re, Complex.one_re, smul_eq_mul, smul_eq_mul, mul_one] at h2
    unfold Γ
    linarith
  have h1 := key true
  have h2 := key false
  simp only [L25.sgn, if_true, Bool.false_eq_true, if_false, one_mul, neg_mul] at h1 h2
  rw [abs_le]
  constructor <;> linarith

def Res (Cn : Set (Matrix (Qubits n) (Qubits n) ℂ)) (hB : Bn.Nonempty) (m : ℕ) (r : ℝ) :
    Set (V n p) :=
  insert 0 {t | ∃ ρ ∈ Cn, ∃ J ∈ admissible n m,
    t = res n p Bn hB J (mask n p J (av n p ρ)) ∧ ‖t‖ ≤ r}

theorem Res_norm (Cn : Set (Matrix (Qubits n) (Qubits n) ℂ)) (hB : Bn.Nonempty) (m : ℕ) (r : ℝ)
    (hr : 0 < r) : ∀ t ∈ Res n p Bn Cn hB m r, ‖t‖ ≤ r := by
  intro t ht
  rcases ht with rfl | ⟨_, _, _, _, _, h⟩
  · simpa using hr.le
  · exact h

theorem pointwise (Cn : Set (Matrix (Qubits n) (Qubits n) ℂ)) (m : ℕ) (r : ℝ) (hr : 0 < r)
    (hpn : p ≤ n)
    (hCne : Cn.Nonempty) (hC : ∀ ρ ∈ Cn, WildeQIT.IsDensityOperator ρ)
    (hB : Bn.Nonempty) (hBd : ∀ σ ∈ Bn, WildeQIT.IsDensityOperator σ)
    (hyp : ∀ ρ ∈ Cn, ∃ J ∈ admissible n m, ∃ σ ∈ convexHull ℝ Bn,
        profileNorm (coordProj J (profile p ρ - profile p σ)) ≤ r)
    (g : PauliString n p → ℝ) :
    deltaRef n p Cn Bn g ≤ G (Res n p Bn Cn hB m r) g + 2 * Γ n p m g := by
  have hS := Res_norm n p Bn Cn hB m r hr
  have h0 : 0 ≤ G (Res n p Bn Cn hB m r) g := by
    have := le_G _ r hS g 0 (Set.mem_insert _ _)
    rwa [lin_zero] at this
  have hΓ : 0 ≤ Γ n p m g := L25.lmax_nonneg n p m g
  have hmain : maxEnergy n p Cn g ≤
      maxEnergy n p Bn g + G (Res n p Bn Cn hB m r) g + 2 * Γ n p m g := by
    unfold maxEnergy
    refine csSup_le (hCne.image _) ?_
    rintro _ ⟨ρ, hρ, rfl⟩
    obtain ⟨J, hJ, σ, hσ, hd⟩ := hyp ρ hρ
    set x := mask n p J (av n p ρ) with hx
    have hKσ : mask n p J (av n p σ) ∈ K n p Bn J := by
      apply subset_closure
      have h := Set.mem_image_of_mem ((mask n p J).comp (avL n p)) hσ
      rw [LinearMap.image_convexHull] at h
      exact h
    have hres : ‖res n p Bn hB J x‖ ≤ r := by
      refine (proj_min n p Bn hB J x _ hKσ).trans (le_trans (le_of_eq ?_) hd)
      rw [hx]
      unfold av
      rw [mask_emb, mask_emb, emb_sub, norm_emb]
      congr 1
      funext P
      unfold coordProj
      by_cases h : P.supp ⊆ J <;> simp [h]
    have hmem : res n p Bn hB J x ∈ Res n p Bn Cn hB m r :=
      Set.mem_insert_of_mem _ ⟨ρ, hρ, J, hJ, rfl, hres⟩
    have hE : ∀ σ' ∈ Bn, energy σ' g ≤ sSup ((fun ρ => energy ρ g) '' Bn) := by
      intro σ' hσ'
      have hb : BddAbove ((fun ρ : Matrix (Qubits n) (Qubits n) ℂ => energy (n := n) (p := p) ρ g) '' Bn) := by
        refine (bdd (av n p '' Bn) (Real.sqrt 3 ^ p) ?_ g).mono ?_
        · rintro _ ⟨τ, hτ, rfl⟩
          exact norm_av_le n p hpn τ (hBd τ hτ)
        · rintro _ ⟨τ, hτ, rfl⟩
          exact ⟨av n p τ, ⟨τ, hτ, rfl⟩, (energy_eq n p τ g).symm⟩
      exact le_csSup hb ⟨σ', hσ', rfl⟩
    have hproj : lin (proj n p Bn hB J x) g ≤
        sSup ((fun ρ => energy ρ g) '' Bn) + Γ n p m g := by
      set b := sSup ((fun ρ : Matrix (Qubits n) (Qubits n) ℂ => energy (n := n) (p := p) ρ g) '' Bn)
        + Γ n p m g with hb
      have hsub : K n p Bn J ⊆ {k : V n p | lin k g ≤ b} := by
        refine closure_minimal (convexHull_min ?_ ?_) ?_
        · rintro _ ⟨σ', hσ', rfl⟩
          change lin (mask n p J (av n p σ')) g ≤ b
          have h1 := hit_abs n p m J hJ σ' (hBd σ' hσ') g
          rw [hit_eq, ← lin_sub] at h1
          have h2 := hE σ' hσ'
          rw [energy_eq] at h2
          have h3 := (abs_le.1 h1).1
          rw [hb]
          simp only [energy_eq] at h2 ⊢
          linarith
        · have : IsLinearMap ℝ (fun k : V n p => lin k g) := by
            constructor
            · intro a c
              simp only [lin_eq_inner, inner_add_left]
            · intro c a
              simp only [lin_eq_inner, real_inner_smul_left, smul_eq_mul]
          exact convex_halfSpace_le this b
        · refine isClosed_le ?_ continuous_const
          simp only [lin_eq_inner]
          exact Continuous.inner continuous_id continuous_const
      exact hsub (proj_mem n p Bn hB J x)
    have hGt := le_G _ r hS g _ hmem
    have hh := (abs_le.1 (hit_abs n p m J hJ ρ (hC ρ hρ) g)).2
    rw [hit_eq] at hh
    have hsplit : lin (av n p ρ) g = lin (proj n p Bn hB J x) g + lin (res n p Bn hB J x) g
        + lin (av n p ρ - x) g := by
      unfold res
      rw [← lin_sub, ← lin_sub]
      ring
    change energy ρ g ≤ _
    rw [energy_eq, hsplit]
    rw [← hx] at hh
    linarith
  unfold deltaRef
  refine max_le ?_ (by linarith)
  linarith

end QPSpinProfile.Dev.L26

namespace QPSpinProfile

open MeasureTheory

theorem chk_lemma_2_6_fixed : ∃ C : ℝ, 0 < C ∧
    ∀ (n p m : ℕ) (Cn Bn : Set (Matrix (Qubits n) (Qubits n) ℂ)) (r : ℝ),
      2 ≤ p → p ≤ n → m ≤ n - p → 0 < r →
      Cn.Nonempty → (∀ ρ ∈ Cn, WildeQIT.IsDensityOperator ρ) →
      Bn.Nonempty → (∀ σ ∈ Bn, WildeQIT.IsDensityOperator σ) →
      (∀ ρ ∈ Cn, ∃ J ∈ admissible n m, ∃ σ ∈ convexHull ℝ Bn,
        profileNorm (coordProj J (profile p ρ - profile p σ)) ≤ r) →
      (∫⁻ g, ENNReal.ofReal (deltaRef n p Cn Bn g) ∂(gaussMeasure n p)
          ≤ ENNReal.ofReal C *
              (∫⁻ ε in Set.Ioc 0 (2 * r),
                (if coverNum ε (profileClass n p Cn) = ⊤ then ⊤ else
                  ENNReal.ofReal (Real.sqrt (Real.log
                    (2 * ((admissible n m).card : ℝ) * ((coverNum ε (profileClass n p Cn)).toNat : ℝ))))))
            + ENNReal.ofReal (C * Real.sqrt 3 ^ p * Real.sqrt ((p : ℝ) * m))) ∧
      Integrable (deltaRef n p Cn Bn) (gaussMeasure n p) ∧
      ∀ t : ℝ, 0 < t →
        gaussMeasure n p
            {g | (∫ g', deltaRef n p Cn Bn g' ∂(gaussMeasure n p)) + t ≤ deltaRef n p Cn Bn g}
          ≤ ENNReal.ofReal (Real.exp (-t ^ 2 / (8 * 3 ^ p))) := by
  classical
  obtain ⟨CD, hCD, hdud⟩ := Dev.Gauss.sup_bound
  refine ⟨max CD 6, lt_max_of_lt_left hCD, ?_⟩
  intro n p m Cn Bn r hp hpn _ hr hCne hC hB hBd hyp
  have hμ : gaussMeasure n p = Dev.Gauss.γ (PauliString n p) := rfl
  -- Lipschitz property
  set R := Real.sqrt 3 ^ p with hR
  have hRpos : 0 < R := by positivity
  have hCa : ∀ t ∈ Dev.Energy.av n p '' Cn, ‖t‖ ≤ R := by
    rintro _ ⟨τ, hτ, rfl⟩
    exact Dev.Energy.norm_av_le n p hpn τ (hC τ hτ)
  have hBa : ∀ t ∈ Dev.Energy.av n p '' Bn, ‖t‖ ≤ R := by
    rintro _ ⟨τ, hτ, rfl⟩
    exact Dev.Energy.norm_av_le n p hpn τ (hBd τ hτ)
  have hLip : ∀ x y, |deltaRef n p Cn Bn x - deltaRef n p Cn Bn y|
      ≤ (2 * R) * Real.sqrt (∑ i, (x i - y i) ^ 2) := by
    intro x y
    unfold deltaRef
    rw [Dev.Energy.maxEnergy_eq, Dev.Energy.maxEnergy_eq]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    have h1 := Dev.Gauss.G_lip _ (hCne.image _) R hCa x y
    have h2 := Dev.Gauss.G_lip _ (hB.image _) R hBa x y
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hconc := fun t ht => GaussianMatrix.gaussian_concentration_vector (deltaRef n p Cn Bn)
    (2 * R) (by positivity) hLip t ht
  have hint : Integrable (deltaRef n p Cn Bn) (gaussMeasure n p) := (hconc 0 le_rfl).1
  refine ⟨?_, hint, ?_⟩
  swap
  · intro t ht
    have h := (hconc (t / (2 * R)) (by positivity)).2
    have e1 : 2 * R * (t / (2 * R)) = t := by field_simp
    have e2 : -(t / (2 * R)) ^ 2 / 2 = -t ^ 2 / (8 * 3 ^ p) := by
      have : R ^ 2 = 3 ^ p := by
        rw [hR, ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
      rw [← this]
      field_simp
      ring
    rw [e1, e2] at h
    exact h
  -- expectation bound
  set S := Dev.L26.Res n p Bn Cn hB m r with hSdef
  have hSn : ∀ t ∈ S, ‖t‖ ≤ r := Dev.L26.Res_norm n p Bn Cn hB m r hr
  have hSne : S.Nonempty := ⟨0, Set.mem_insert _ _⟩
  set I : ℝ → ENNReal := fun ε =>
    (if coverNum ε (profileClass n p Cn) = ⊤ then ⊤ else
      ENNReal.ofReal (Real.sqrt (Real.log
        (2 * ((admissible n m).card : ℝ) * ((coverNum ε (profileClass n p Cn)).toNat : ℝ))))) with hI
  set H : ℝ → ENNReal := fun δ => if δ ≤ r then I δ else 0 with hH
  have hcover : ∀ δ : ℝ, 0 < δ → H δ = ⊤ ∨ ∃ s : Finset (Dev.L26.V n p),
      (∀ t ∈ S, ∃ c ∈ s, dist t c ≤ δ) ∧
        ENNReal.ofReal (Real.sqrt (Real.log (s.card : ℝ))) ≤ H δ := by
    intro δ hδ
    by_cases hδr : δ ≤ r
    swap
    · right
      refine ⟨{0}, fun t ht => ⟨0, Finset.mem_singleton_self _, ?_⟩, ?_⟩
      · rw [dist_zero_right]
        exact (hSn t ht).trans (le_of_lt (not_le.1 hδr))
      · simp
    have hHI : H δ = I δ := if_pos hδr
    by_cases htop : coverNum δ (profileClass n p Cn) = ⊤
    · left
      rw [hHI]
      exact if_pos htop
    right
    have hex : ∃ s : Finset (PauliString n p → ℝ),
        (profileClass n p Cn ⊆ ⋃ c ∈ s, {f | profileNorm (f - c) ≤ δ}) ∧
        (s.card : ℕ∞) = coverNum δ (profileClass n p Cn) := by
      have hne : Nonempty {s : Finset (PauliString n p → ℝ) //
          profileClass n p Cn ⊆ ⋃ c ∈ s, {f | profileNorm (f - c) ≤ δ}} := by
        by_contra hcon
        apply htop
        unfold coverNum
        exact iInf_eq_top.2 fun s => iInf_eq_top.2 fun hs => (hcon ⟨⟨s, hs⟩⟩).elim
      obtain ⟨s, hs⟩ := ciInf_mem (fun s : {s : Finset (PauliString n p → ℝ) //
          profileClass n p Cn ⊆ ⋃ c ∈ s, {f | profileNorm (f - c) ≤ δ}} => (s.1.card : ℕ∞))
      refine ⟨s.1, s.2, ?_⟩
      unfold coverNum
      rw [iInf_subtype'] 
      exact hs
    obtain ⟨s, hs, hcard⟩ := hex
    let T : Finset (Dev.L26.V n p) := insert 0 (((admissible n m) ×ˢ s).image
      (fun q => Dev.L26.res n p Bn hB q.1 (Dev.L26.mask n p q.1 (Dev.Energy.emb n p q.2))))
    refine ⟨T, ?_, ?_⟩
    · intro t ht
      rcases ht with rfl | ⟨ρ, hρ, J, hJ, rfl, _⟩
      · exact ⟨0, Finset.mem_insert_self _ _, by simpa using hδ.le⟩
      have hmem : profile p ρ ∈ profileClass n p Cn := ⟨ρ, hρ, rfl⟩
      have := hs hmem
      simp only [Set.mem_iUnion] at this
      obtain ⟨c, hc, hcd⟩ := this
      refine ⟨_, Finset.mem_insert_of_mem (Finset.mem_image.2
        ⟨(J, c), Finset.mem_product.2 ⟨hJ, hc⟩, rfl⟩), ?_⟩
      rw [dist_eq_norm]
      refine (Dev.L26.res_nonexp n p Bn hB J _ _).trans ?_
      rw [← map_sub]
      refine (Dev.L26.mask_norm_le n p J _).trans ?_
      unfold Dev.Energy.av
      rw [Dev.Energy.emb_sub, Dev.Energy.norm_emb]
      exact hcd
    · rw [hHI]
      have hI' : I δ = ENNReal.ofReal (Real.sqrt (Real.log
          (2 * ((admissible n m).card : ℝ) * ((coverNum δ (profileClass n p Cn)).toNat : ℝ)))) :=
        if_neg htop
      rw [hI', ← hcard, ENat.toNat_coe]
      have hs1 : 1 ≤ s.card := by
        obtain ⟨ρ, hρ⟩ := hCne
        have := hs ⟨ρ, hρ, rfl⟩
        simp only [Set.mem_iUnion] at this
        obtain ⟨c, hc, _⟩ := this
        exact Finset.card_pos.2 ⟨c, hc⟩
      have hA1 : 1 ≤ (admissible n m).card :=
        Finset.card_pos.2 ⟨Finset.univ, by simp [admissible]⟩
      have hT : T.card ≤ 2 * (admissible n m).card * s.card := by
        have h1 : T.card ≤ (admissible n m).card * s.card + 1 := by
          refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
          exact Finset.card_image_le.trans (by rw [Finset.card_product])
        have h2 : 1 ≤ (admissible n m).card * s.card := Nat.mul_pos hA1 hs1
        rw [mul_assoc]
        omega
      have hT0 : 0 < T.card := Finset.card_pos.2 ⟨0, Finset.mem_insert_self _ _⟩
      refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (Real.log_le_log (by exact_mod_cast hT0) ?_))
      exact_mod_cast hT
  have hG := hdud (PauliString n p) S r H hSne hr hSn hcover
  have hHint : ∫⁻ δ in Set.Ioi (0 : ℝ), H δ ≤ ∫⁻ ε in Set.Ioc 0 (2 * r), I ε := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_mono fun δ => ?_
    by_cases h0 : δ ∈ Set.Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem h0]
      by_cases hδr : δ ≤ r
      · have : δ ∈ Set.Ioc 0 (2 * r) := ⟨h0, by linarith⟩
        rw [Set.indicator_of_mem this]
        exact le_of_eq (if_pos hδr)
      · have : H δ = 0 := if_neg hδr
        rw [this]
        exact zero_le
    · rw [Set.indicator_of_notMem h0]
      exact zero_le
  have hGint : Integrable (Dev.Gauss.G S) (gaussMeasure n p) :=
    Dev.Gauss.G_integrable S hSne r hr hSn
  have hG0 : ∀ g, 0 ≤ Dev.Gauss.G S g := by
    intro g
    have := Dev.Gauss.le_G _ r hSn g 0 (Set.mem_insert _ _)
    rwa [Dev.Gauss.lin_zero] at this
  have hΓint : Integrable (Dev.L26.Γ n p m) (gaussMeasure n p) := Dev.L25.lmax_integrable n p m
  have hΓ0 : ∀ g, 0 ≤ Dev.L26.Γ n p m g := Dev.L25.lmax_nonneg n p m
  have hΓE : ∫ g, Dev.L26.Γ n p m g ∂(gaussMeasure n p)
      ≤ 3 * R * Real.sqrt ((p : ℝ) * m) := Dev.L25.expect_le n p m hp hpn
  calc ∫⁻ g, ENNReal.ofReal (deltaRef n p Cn Bn g) ∂(gaussMeasure n p)
      ≤ ∫⁻ g, (ENNReal.ofReal (Dev.Gauss.G S g) + ENNReal.ofReal (2 * Dev.L26.Γ n p m g))
          ∂(gaussMeasure n p) := by
        refine lintegral_mono fun g => ?_
        rw [← ENNReal.ofReal_add (hG0 g) (mul_nonneg zero_le_two (hΓ0 g))]
        exact ENNReal.ofReal_le_ofReal
          (Dev.L26.pointwise n p Bn Cn m r hr hpn hCne hC hB hBd hyp g)
    _ = ENNReal.ofReal (∫ g, Dev.Gauss.G S g ∂(gaussMeasure n p))
          + ENNReal.ofReal (∫ g, 2 * Dev.L26.Γ n p m g ∂(gaussMeasure n p)) := by
        rw [lintegral_add_left' hGint.aemeasurable.ennreal_ofReal,
          ofReal_integral_eq_lintegral_ofReal hGint (Filter.Eventually.of_forall hG0),
          ofReal_integral_eq_lintegral_ofReal (hΓint.const_mul 2)
            (Filter.Eventually.of_forall fun g => mul_nonneg zero_le_two (hΓ0 g))]
    _ ≤ ENNReal.ofReal (max CD 6) * (∫⁻ ε in Set.Ioc 0 (2 * r), I ε)
          + ENNReal.ofReal (max CD 6 * R * Real.sqrt ((p : ℝ) * m)) := by
        refine add_le_add (hG.trans ?_) (ENNReal.ofReal_le_ofReal ?_)
        · exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) hHint
        · rw [integral_const_mul]
          have h6 : 6 * R * Real.sqrt ((p : ℝ) * m) ≤ max CD 6 * R * Real.sqrt ((p : ℝ) * m) := by
            gcongr
            exact le_max_right _ _
          nlinarith

end QPSpinProfile
end

theorem solution : type_of% @QPSpinProfile.chk_lemma_2_6_fixed := @QPSpinProfile.chk_lemma_2_6_fixed
