-- Prove2me | solution 1 for QPSpinProfile.lemma_2_8
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:22:35.95309+00:00
-- url     : https://prove2.me/submissions/0a1e302c-a532-400e-bd9a-e220a85da2e3

import Mathlib
import Definitions.hex_e7.hex_54.Def_QPSpinProfile_PauliString
import Theorems.hex_bc.hex_f6.Thm_HighDimProb_Chaining_dudley_integral_inequality_v2
import Theorems.hex_e9.hex_2f.Thm_GaussianMatrix_gaussian_concentration_vector
import Definitions.hex_f7.hex_73.Def_QPSpinProfile_maxEnergy
import Definitions.hex_ae.hex_77.Def_QPSpinProfile_profile
import Definitions.hex_5f.hex_9a.Def_QPSpinProfile_prodStatesOn

section
set_option autoImplicit false

namespace QPSpinProfile.Dev.Pauli

open Matrix QPSpinProfile

theorem pm_herm (a : Fin 4) (x y : Fin 2) : star (pauliMat a y x) = pauliMat a x y := by
  fin_cases a <;> fin_cases x <;> fin_cases y <;> simp [pauliMat]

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

theorem energy_eq (ρ : Matrix (Qubits n) (Qubits n) ℂ) (g : PauliString n p → ℝ) :
    energy ρ g = lin (av n p ρ) g := by
  unfold energy hamiltonian lin av
  rw [Matrix.smul_mul, trace_smul, Matrix.sum_mul, trace_sum, smul_eq_mul, Complex.re_ofReal_mul,
    Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, emb_apply]
  unfold profile cst
  ring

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

namespace QPSpinProfile.Dev.L28

open Matrix MeasureTheory ProbabilityTheory QPSpinProfile
open QPSpinProfile.Dev.Gauss QPSpinProfile.Dev.Energy
open scoped ENNReal ComplexConjugate

def Bloch (u : Fin 4 → ℝ) : Prop := u 0 = 1 ∧ u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = 1

theorem sum_erase4 (f : Fin 4 → ℝ) : ∑ a ∈ Finset.univ.erase (0 : Fin 4), f a = f 1 + f 2 + f 3 := by
  have h := Finset.sum_erase_add (Finset.univ : Finset (Fin 4)) f (Finset.mem_univ 0)
  rw [Fin.sum_univ_four] at h
  linarith

theorem sum_pauli (n p : ℕ) (h : Fin n → Fin 4 → ℝ) (h0 : ∀ i, h i 0 = 1) :
    ∑ P : PauliString n p, ∏ i, h i (P.1 i)
      = ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard p, ∏ i ∈ I, (h i 1 + h i 2 + h i 3) := by
  classical
  have e1 : ∑ P : PauliString n p, ∏ i, h i (P.1 i)
      = ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin 4 =>
          (Finset.univ.filter (fun i => w i ≠ 0)).card = p), ∏ i, h i (w i) := by
    symm
    exact Finset.sum_subtype _ (fun w => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
      (fun w : Fin n → Fin 4 => ∏ i, h i (w i))
  rw [e1, ← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin n)).powersetCard p)
    (g := fun w : Fin n → Fin 4 => Finset.univ.filter (fun i => w i ≠ 0))]
  swap
  · intro w hw
    rw [Finset.mem_filter] at hw
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, hw.2⟩
  refine Finset.sum_congr rfl fun I hI => ?_
  rw [Finset.mem_powersetCard] at hI
  have e2 : (Finset.univ.filter (fun w : Fin n → Fin 4 =>
        (Finset.univ.filter (fun i => w i ≠ 0)).card = p)).filter
        (fun w => Finset.univ.filter (fun i => w i ≠ 0) = I)
      = Fintype.piFinset (fun i => if i ∈ I then Finset.univ.erase (0 : Fin 4) else {0}) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨_, hw⟩ i
      have : i ∈ I ↔ w i ≠ 0 := by
        rw [← hw]
        simp
      by_cases hi : i ∈ I
      · simp [hi, this.1 hi]
      · have h' : w i = 0 := by
          by_contra hc
          exact hi (this.2 hc)
        simp [hi, h']
    · intro hw
      have : Finset.univ.filter (fun i => w i ≠ 0) = I := by
        ext i
        have := hw i
        by_cases hi : i ∈ I
        · simp [hi] at this
          simp [hi, this]
        · simp [hi] at this
          simp [hi, this]
      exact ⟨this ▸ hI.2, this⟩
  rw [e2, ← Finset.prod_univ_sum (fun i => if i ∈ I then Finset.univ.erase (0 : Fin 4) else {0})
    (fun i a => h i a)]
  have e3 : ∀ i, ∑ a ∈ (if i ∈ I then Finset.univ.erase (0 : Fin 4) else {0}), h i a
      = if i ∈ I then (h i 1 + h i 2 + h i 3) else 1 := by
    intro i
    split_ifs
    · exact sum_erase4 _
    · simp [h0]
  simp only [e3]
  rw [Finset.prod_ite_mem, Finset.univ_inter]

noncomputable def vec (n p : ℕ) (u : Fin n → Fin 4 → ℝ) : EuclideanSpace ℝ (PauliString n p) :=
  emb n p (fun P => ∏ i, u i (P.1 i))

theorem vec_norm (n p : ℕ) (hpn : p ≤ n) (u : Fin n → Fin 4 → ℝ) (hu : ∀ i, Bloch (u i)) :
    ‖vec n p u‖ = 1 := by
  have hch : (0 : ℝ) < n.choose p := by exact_mod_cast Nat.choose_pos hpn
  have h : ‖vec n p u‖ ^ 2 = 1 := by
    unfold vec
    rw [norm_emb_sq]
    have e : ∑ P : PauliString n p, (∏ i, u i (P.1 i)) ^ 2
        = ∑ P : PauliString n p, ∏ i, (fun i a => u i a ^ 2) i (P.1 i) :=
      Finset.sum_congr rfl fun P _ => (Finset.prod_pow _ _ _).symm
    rw [e, sum_pauli n p (fun i a => u i a ^ 2) (fun i => by simp [(hu i).1])]
    have e2 : ∀ I : Finset (Fin n), ∏ i ∈ I, (u i 1 ^ 2 + u i 2 ^ 2 + u i 3 ^ 2) = 1 :=
      fun I => Finset.prod_eq_one fun i _ => (hu i).2
    simp only [e2]
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, inv_mul_cancel₀ hch.ne']
  nlinarith [norm_nonneg (vec n p u)]

theorem one_sub_prod_le {α : Type} (s : Finset α) (c : α → ℝ) (hc : ∀ i ∈ s, |c i| ≤ 1) :
    1 - ∏ i ∈ s, c i ≤ ∑ i ∈ s, (1 - c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have h1 := ih (fun i hi => hc i (Finset.mem_insert_of_mem hi))
    have h2 := (abs_le.1 (hc a (Finset.mem_insert_self _ _))).2
    have h3 : ∏ i ∈ s, c i ≤ 1 := by
      refine (le_abs_self _).trans ?_
      rw [Finset.abs_prod]
      exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i hi => hc i (Finset.mem_insert_of_mem hi)
    nlinarith [mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h2)]

theorem vec_dist (n p : ℕ) (hpn : p ≤ n) (u v : Fin n → Fin 4 → ℝ) (hu : ∀ i, Bloch (u i))
    (hv : ∀ i, Bloch (v i)) (η : ℝ)
    (he : ∀ i, (u i 1 - v i 1) ^ 2 + (u i 2 - v i 2) ^ 2 + (u i 3 - v i 3) ^ 2 ≤ η ^ 2) :
    ‖vec n p u - vec n p v‖ ^ 2 ≤ p * η ^ 2 := by
  have hch : (0 : ℝ) < n.choose p := by exact_mod_cast Nat.choose_pos hpn
  set d : Fin n → ℝ := fun i => u i 1 * v i 1 + u i 2 * v i 2 + u i 3 * v i 3 with hd
  have hde : ∀ i, 2 * (1 - d i)
      = (u i 1 - v i 1) ^ 2 + (u i 2 - v i 2) ^ 2 + (u i 3 - v i 3) ^ 2 := by
    intro i
    have a := (hu i).2
    have b := (hv i).2
    simp only [hd]
    linear_combination (-1 : ℝ) * a - b
  have hd1 : ∀ i, |d i| ≤ 1 := by
    intro i
    have a := (hu i).2
    have b := (hv i).2
    rw [abs_le]
    simp only [hd]
    constructor
    · nlinarith [sq_nonneg (u i 1 + v i 1), sq_nonneg (u i 2 + v i 2), sq_nonneg (u i 3 + v i 3)]
    · nlinarith [sq_nonneg (u i 1 - v i 1), sq_nonneg (u i 2 - v i 2), sq_nonneg (u i 3 - v i 3)]
  have hsub : vec n p u - vec n p v
      = emb n p (fun P => (∏ i, u i (P.1 i)) - ∏ i, v i (P.1 i)) := by
    unfold vec
    rw [emb_sub]
    rfl
  rw [hsub, norm_emb_sq, inv_mul_le_iff₀ hch]
  have e : ∀ P : PauliString n p, ((∏ i, u i (P.1 i)) - ∏ i, v i (P.1 i)) ^ 2
      = (∏ i, (fun i a => u i a ^ 2) i (P.1 i)) + (∏ i, (fun i a => v i a ^ 2) i (P.1 i))
        - 2 * ∏ i, (fun i a => u i a * v i a) i (P.1 i) := by
    intro P
    simp only [Finset.prod_pow, Finset.prod_mul_distrib]
    ring
  simp only [e]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_pauli n p (fun i a => u i a ^ 2) (fun i => by simp [(hu i).1]),
    sum_pauli n p (fun i a => v i a ^ 2) (fun i => by simp [(hv i).1]),
    sum_pauli n p (fun i a => u i a * v i a) (fun i => by simp [(hu i).1, (hv i).1]),
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  have key : ∀ I ∈ (Finset.univ : Finset (Fin n)).powersetCard p,
      (∏ i ∈ I, (u i 1 ^ 2 + u i 2 ^ 2 + u i 3 ^ 2)) + (∏ i ∈ I, (v i 1 ^ 2 + v i 2 ^ 2 + v i 3 ^ 2))
        - 2 * ∏ i ∈ I, (u i 1 * v i 1 + u i 2 * v i 2 + u i 3 * v i 3) ≤ p * η ^ 2 := by
    intro I hI
    rw [Finset.mem_powersetCard] at hI
    rw [Finset.prod_eq_one (fun i _ => (hu i).2), Finset.prod_eq_one (fun i _ => (hv i).2)]
    change 1 + 1 - 2 * ∏ i ∈ I, d i ≤ _
    have h1 := one_sub_prod_le I d (fun i _ => hd1 i)
    have h2 : ∑ i ∈ I, 2 * (1 - d i) ≤ ∑ _i ∈ I, η ^ 2 :=
      Finset.sum_le_sum fun i _ => (hde i).le.trans (he i)
    rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hI.2] at h2
    linarith
  refine (Finset.sum_le_sum key).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Bloch vector of a qubit state -/
noncomputable def beta (ψ : Fin 2 → ℂ) (a : Fin 4) : ℝ :=
  (∑ x, ∑ y, pauliMat a x y * ψ y * conj (ψ x)).re

theorem beta_eq (ψ : Fin 2 → ℂ) (a : Fin 4) :
    ∑ x, ∑ y, pauliMat a x y * ψ y * conj (ψ x) = (beta ψ a : ℂ) := by
  unfold beta
  symm
  rw [← Complex.conj_eq_iff_re]
  simp only [map_sum, map_mul, Complex.conj_conj]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have h : conj (pauliMat a y x) = pauliMat a x y := Dev.Pauli.pm_herm a x y
  rw [h]
  ring

theorem beta_bloch (ψ : Fin 2 → ℂ) (h : ∑ a, ‖ψ a‖ ^ 2 = 1) : Bloch (beta ψ) := by
  rw [Fin.sum_univ_two, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
    Complex.normSq_apply] at h
  have b0 : beta ψ 0 = 1 := by
    unfold beta
    simp [pauliMat, Fin.sum_univ_two, Matrix.one_apply]
    linarith
  have b1 : beta ψ 1 = 2 * ((ψ 0).re * (ψ 1).re + (ψ 0).im * (ψ 1).im) := by
    unfold beta
    simp [pauliMat, Fin.sum_univ_two]
    ring
  have b2 : beta ψ 2 = 2 * ((ψ 0).re * (ψ 1).im - (ψ 0).im * (ψ 1).re) := by
    unfold beta
    simp [pauliMat, Fin.sum_univ_two]
    ring
  have b3 : beta ψ 3 = ((ψ 0).re * (ψ 0).re + (ψ 0).im * (ψ 0).im)
      - ((ψ 1).re * (ψ 1).re + (ψ 1).im * (ψ 1).im) := by
    unfold beta
    simp [pauliMat, Fin.sum_univ_two]
    ring
  refine ⟨b0, ?_⟩
  rw [b1, b2, b3]
  linear_combination (((ψ 0).re * (ψ 0).re + (ψ 0).im * (ψ 0).im)
      + ((ψ 1).re * (ψ 1).re + (ψ 1).im * (ψ 1).im) + 1) * h

theorem av_prod (n p : ℕ) (ρ : Matrix (Qubits n) (Qubits n) ℂ) (hρ : ρ ∈ prodStates n) :
    ∃ u : Fin n → Fin 4 → ℝ, (∀ i, Bloch (u i)) ∧ av n p ρ = vec n p u := by
  obtain ⟨ψ, hψ, rfl⟩ := hρ
  refine ⟨fun i => beta (ψ i), fun i => beta_bloch _ (hψ i), ?_⟩
  unfold av vec
  congr 1
  funext P
  have e : trace (P.mat * vecMulVec (fun x : Qubits n => ∏ s, ψ s (x s))
      (star fun x : Qubits n => ∏ s, ψ s (x s))) = ((∏ i, beta (ψ i) (P.1 i) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    simp only [← beta_eq]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    unfold trace
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [diag_apply, mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [PauliString.mat, of_apply, vecMulVec_apply, Finset.prod_mul_distrib]
    rw [mul_assoc]
    congr 2
    exact map_prod (starRingEnd ℂ) (fun s => ψ s (x s)) Finset.univ
  unfold profile
  rw [e, Complex.ofReal_re]

theorem prod_ne (n : ℕ) : (prodStates n).Nonempty := by
  refine ⟨_, ⟨fun _ => Pi.single 0 1, fun _ => ?_, rfl⟩⟩
  simp [Fin.sum_univ_two]

noncomputable def grid (K : ℕ) (k : Fin (K + 1)) : ℝ := -1 + 2 * (k.val : ℝ) / K

theorem grid_near (K : ℕ) (hK : 0 < K) (x : ℝ) (hx : |x| ≤ 1) :
    ∃ k : Fin (K + 1), |x - grid K k| ≤ 2 / K := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  set y := (x + 1) * K / 2 with hy
  have hy0 : 0 ≤ y := by
    have : 0 ≤ x + 1 := by linarith
    positivity
  have hyK : y ≤ K := by
    rw [hy, div_le_iff₀ two_pos]
    nlinarith
  have hf : ⌊y⌋₊ < K + 1 := by
    have : ⌊y⌋₊ ≤ K := Nat.floor_le_of_le hyK
    omega
  refine ⟨⟨⌊y⌋₊, hf⟩, ?_⟩
  have a := Nat.floor_le hy0
  have b := Nat.lt_floor_add_one y
  have hxy : x = 2 * y / K - 1 := by
    rw [hy]
    field_simp
    ring
  have e : x - grid K ⟨⌊y⌋₊, hf⟩ = (y - ⌊y⌋₊) * (2 / K) := by
    unfold grid
    dsimp only
    rw [hxy]
    ring
  rw [e, abs_of_nonneg (mul_nonneg (by linarith) (by positivity))]
  have : (y - ⌊y⌋₊) * (2 / K) ≤ 1 * (2 / K) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  rwa [one_mul] at this

theorem sphere_net (K : ℕ) (hK : 0 < K) :
    ∃ N : Finset (Fin 4 → ℝ), N.card ≤ (K + 1) ^ 3 ∧ (∀ w ∈ N, Bloch w) ∧
      ∀ u, Bloch u → ∃ w ∈ N, (u 1 - w 1) ^ 2 + (u 2 - w 2) ^ 2 + (u 3 - w 3) ^ 2 ≤ 48 / (K : ℝ) ^ 2 := by
  classical
  let e : Fin 4 → ℝ := ![1, 1, 0, 0]
  have he : Bloch e := by
    refine ⟨rfl, ?_⟩
    simp [e]
  let near : (Fin 3 → Fin (K + 1)) → (Fin 4 → ℝ) → Prop := fun c u =>
    Bloch u ∧ ∀ j : Fin 3, |u j.succ - grid K (c j)| ≤ 2 / K
  let pick : (Fin 3 → Fin (K + 1)) → (Fin 4 → ℝ) := fun c =>
    if h : ∃ u, near c u then h.choose else e
  refine ⟨Finset.univ.image pick, ?_, ?_, ?_⟩
  · refine Finset.card_image_le.trans (le_of_eq ?_)
    simp
  · intro w hw
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 hw
    by_cases h : ∃ u, near c u
    · simp only [pick, dif_pos h]
      exact h.choose_spec.1
    · simp only [pick, dif_neg h]
      exact he
  · intro u hu
    have hb : ∀ j : Fin 3, |u j.succ| ≤ 1 := by
      intro j
      have h := hu.2
      rw [← sq_le_one_iff_abs_le_one]
      fin_cases j
      · change u 1 ^ 2 ≤ 1
        nlinarith [sq_nonneg (u 2), sq_nonneg (u 3)]
      · change u 2 ^ 2 ≤ 1
        nlinarith [sq_nonneg (u 1), sq_nonneg (u 3)]
      · change u 3 ^ 2 ≤ 1
        nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)]
    choose c hc using fun j => grid_near K hK _ (hb j)
    have h : ∃ u, near c u := ⟨u, hu, hc⟩
    refine ⟨pick c, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    have hw : near c (pick c) := by
      simp only [pick, dif_pos h]
      exact h.choose_spec
    have key : ∀ j : Fin 3, (u j.succ - pick c j.succ) ^ 2 ≤ 16 / (K : ℝ) ^ 2 := by
      intro j
      have a := hc j
      have b := hw.2 j
      rw [abs_sub_comm] at b
      have : |u j.succ - pick c j.succ| ≤ 4 / K := by
        refine (abs_sub_le _ (grid K (c j)) _).trans ?_
        have e4 : (4 : ℝ) / K = 2 / K + 2 / K := by ring
        rw [e4]
        exact add_le_add a b
      have h2 := pow_le_pow_left₀ (abs_nonneg _) this 2
      rw [sq_abs, div_pow] at h2
      norm_num at h2
      exact h2
    have k0 : (u 1 - pick c 1) ^ 2 ≤ 16 / (K : ℝ) ^ 2 := key 0
    have k1 : (u 2 - pick c 2) ^ 2 ≤ 16 / (K : ℝ) ^ 2 := key 1
    have k2 : (u 3 - pick c 3) ^ 2 ≤ 16 / (K : ℝ) ^ 2 := key 2
    have e48 : (48 : ℝ) / (K : ℝ) ^ 2 = 16 / (K : ℝ) ^ 2 + 16 / (K : ℝ) ^ 2 + 16 / (K : ℝ) ^ 2 := by
      ring
    rw [e48]
    exact add_le_add (add_le_add k0 k1) k2

noncomputable def LL (p : ℕ) : ℝ := Real.log (10 * Real.sqrt p)

noncomputable def HH (n p : ℕ) (δ : ℝ) : ℝ≥0∞ :=
  if δ < 1 then ENNReal.ofReal (Real.sqrt (3 * n) * (Real.sqrt (LL p) + δ ^ (-(1/2) : ℝ))) else 0

theorem one_le_LL (p : ℕ) (hp : 1 ≤ p) : 1 ≤ LL p := by
  unfold LL
  have hs : 1 ≤ Real.sqrt p := Real.one_le_sqrt.2 (by exact_mod_cast hp)
  have h10 : (10 : ℝ) ≤ 10 * Real.sqrt p := by linarith
  rw [Real.le_log_iff_exp_le (by positivity)]
  have := Real.exp_one_lt_d9
  linarith

theorem cover (n p : ℕ) (hp : 1 ≤ p) (hpn : p ≤ n) (δ : ℝ) (hδ : 0 < δ) :
    ∃ s : Finset (EuclideanSpace ℝ (PauliString n p)),
      (∀ t ∈ av n p '' prodStates n, ∃ c ∈ s, dist t c ≤ δ) ∧
        ENNReal.ofReal (Real.sqrt (Real.log (s.card : ℝ))) ≤ HH n p δ := by
  classical
  by_cases h1 : δ < 1
  swap
  · refine ⟨{0}, ?_, by simp⟩
    rintro _ ⟨ρ, hρ, rfl⟩
    obtain ⟨u, hu, he⟩ := av_prod n p ρ hρ
    refine ⟨0, Finset.mem_singleton_self _, ?_⟩
    rw [dist_zero_right, he, vec_norm n p hpn u hu]
    exact not_lt.1 h1
  have hsp : 1 ≤ Real.sqrt p := Real.one_le_sqrt.2 (by exact_mod_cast hp)
  set K := ⌈7 * Real.sqrt p / δ⌉₊ with hKdef
  have hpos : 0 < 7 * Real.sqrt p / δ := by positivity
  have hK : 0 < K := Nat.ceil_pos.2 hpos
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hKge : 7 * Real.sqrt p / δ ≤ K := Nat.le_ceil _
  have hKlt : (K : ℝ) < 7 * Real.sqrt p / δ + 1 := Nat.ceil_lt_add_one hpos.le
  obtain ⟨N, hNc, hNb, hN⟩ := sphere_net K hK
  let s := (Fintype.piFinset (fun _ : Fin n => N)).image (vec n p)
  refine ⟨s, ?_, ?_⟩
  · rintro _ ⟨ρ, hρ, rfl⟩
    obtain ⟨u, hu, he⟩ := av_prod n p ρ hρ
    choose w hwN hw using fun i => hN (u i) (hu i)
    refine ⟨vec n p w, Finset.mem_image_of_mem _ (Fintype.mem_piFinset.2 hwN), ?_⟩
    rw [he, dist_eq_norm]
    have hbound : (48 : ℝ) / (K : ℝ) ^ 2 ≤ (δ / Real.sqrt p) ^ 2 := by
      have h7 : 7 ≤ (δ / Real.sqrt p) * K := by
        have := mul_le_mul_of_nonneg_left hKge (show 0 ≤ δ / Real.sqrt p by positivity)
        have e : (δ / Real.sqrt p) * (7 * Real.sqrt p / δ) = 7 := by
          field_simp
        linarith
      rw [div_le_iff₀ (by positivity), ← mul_pow]
      nlinarith
    have := vec_dist n p hpn u w hu (fun i => hNb _ (hwN i)) (δ / Real.sqrt p)
      (fun i => (hw i).trans hbound)
    have e : (p : ℝ) * (δ / Real.sqrt p) ^ 2 = δ ^ 2 := by
      have : (0 : ℝ) < p := by exact_mod_cast hp
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      field_simp
    rw [e] at this
    exact (sq_le_sq₀ (norm_nonneg _) hδ.le).1 this
  · unfold HH
    rw [if_pos h1]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard : s.card ≤ (K + 1) ^ (3 * n) := by
      refine Finset.card_image_le.trans ?_
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
      exact Nat.pow_le_pow_left hNc n
    have hsne : 0 < s.card := by
      refine Finset.card_pos.2 (Finset.Nonempty.image ?_ _)
      obtain ⟨w, hw, _⟩ := hN ![1, 1, 0, 0] ⟨rfl, by simp⟩
      exact ⟨fun _ => w, Fintype.mem_piFinset.2 fun _ => hw⟩
    set X := 10 * Real.sqrt p / δ with hX
    have hXpos : 0 < X := by positivity
    have hKX : ((K : ℝ) + 1) ≤ X := by
      have h2 : 2 ≤ 3 * Real.sqrt p / δ := by
        rw [le_div_iff₀ hδ]
        linarith
      have e : X = 7 * Real.sqrt p / δ + 3 * Real.sqrt p / δ := by
        rw [hX]
        ring
      linarith
    have hlog : Real.log s.card ≤ 3 * n * Real.log X := by
      have a : Real.log s.card ≤ Real.log (((K : ℝ) + 1) ^ (3 * n)) :=
        Real.log_le_log (by exact_mod_cast hsne) (by exact_mod_cast hcard)
      rw [Real.log_pow] at a
      push_cast at a
      exact a.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hKX) (by positivity))
    set t : ℝ := δ ^ (-(1/2) : ℝ) with ht
    have ht0 : 0 ≤ t := Real.rpow_nonneg hδ.le _
    have hlogX : Real.log X ≤ LL p + 2 * t := by
      have e : Real.log X = LL p + Real.log δ⁻¹ := by
        unfold LL
        rw [hX, div_eq_mul_inv, Real.log_mul (by positivity) (inv_ne_zero hδ.ne')]
      have e2 : Real.sqrt δ⁻¹ = t := by
        rw [ht, Real.sqrt_eq_rpow, Real.inv_rpow hδ.le, Real.rpow_neg hδ.le]
      have a : Real.log (Real.sqrt δ⁻¹) ≤ Real.sqrt δ⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (inv_pos.2 hδ))
      rw [Real.log_sqrt (inv_nonneg.2 hδ.le), e2] at a
      linarith
    have hL1 := one_le_LL p hp
    have hsL : 1 ≤ Real.sqrt (LL p) := Real.one_le_sqrt.2 hL1
    have hfin : Real.log s.card ≤ (Real.sqrt (3 * n) * (Real.sqrt (LL p) + t)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      refine hlog.trans (mul_le_mul_of_nonneg_left (hlogX.trans ?_) (by positivity))
      have a : Real.sqrt (LL p) ^ 2 = LL p := Real.sq_sqrt (by linarith)
      nlinarith [mul_le_mul_of_nonneg_right hsL ht0, sq_nonneg t]
    refine (Real.sqrt_le_sqrt hfin).trans (le_of_eq (Real.sqrt_sq (by positivity)))

theorem HH_int (n p : ℕ) (hp : 1 ≤ p) :
    ∫⁻ δ in Set.Ioi (0 : ℝ), HH n p δ
      ≤ ENNReal.ofReal (Real.sqrt (3 * n) * (Real.sqrt (LL p) + 2)) := by
  set f : ℝ → ℝ := fun δ => Real.sqrt (3 * n) * (Real.sqrt (LL p) + δ ^ (-(1/2) : ℝ)) with hf
  have h1 : ∫⁻ δ in Set.Ioi (0 : ℝ), HH n p δ ≤ ∫⁻ δ in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (f δ) := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_mono fun δ => ?_
    by_cases h0 : δ ∈ Set.Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem h0]
      unfold HH
      split_ifs with h
      · have : δ ∈ Set.Ioc (0 : ℝ) 1 := ⟨h0, h.le⟩
        rw [Set.indicator_of_mem this]
      · exact zero_le
    · rw [Set.indicator_of_notMem h0]
      exact zero_le
  have hr : IntervalIntegrable (fun δ : ℝ => δ ^ (-(1/2) : ℝ)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hfi : IntervalIntegrable f volume 0 1 :=
    (intervalIntegrable_const.add hr).const_mul _
  have hfi' : IntegrableOn f (Set.Ioc (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hfi
  have hf0 : ∀ᵐ δ ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), 0 ≤ f δ := by
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun δ hδ => ?_)
    have := Real.rpow_nonneg hδ.1.le (-(1/2) : ℝ)
    simp only [hf]
    positivity
  refine h1.trans (le_of_eq ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal hfi' hf0, ← intervalIntegral.integral_of_le zero_le_one]
  congr 1
  simp only [hf]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const hr,
    integral_rpow (Or.inl (by norm_num))]
  norm_num

end QPSpinProfile.Dev.L28

namespace QPSpinProfile

open MeasureTheory

theorem chk_lemma_2_8 : ∃ C : ℝ, 0 < C ∧
    ∀ (n p : ℕ), 2 ≤ p → p ≤ n →
      Integrable (maxEnergy n p (prodStates n)) (gaussMeasure n p) ∧
      ∫ g, maxEnergy n p (prodStates n) g ∂(gaussMeasure n p)
        ≤ C * Real.sqrt (n * Real.log (Real.exp 1 * p)) ∧
      ∀ t : ℝ, 0 < t →
        gaussMeasure n p
            {g | C * Real.sqrt (n * Real.log (Real.exp 1 * p)) + t < maxEnergy n p (prodStates n) g}
          ≤ ENNReal.ofReal (Real.exp (-t ^ 2 / 2)) := by
  obtain ⟨CD, hCD, hdud⟩ := Dev.Gauss.sup_bound
  refine ⟨CD * 8, by positivity, fun n p hp hpn => ?_⟩
  have hp1 : 1 ≤ p := by omega
  set S := Dev.Energy.av n p '' prodStates n with hS
  have hSne : S.Nonempty := (Dev.L28.prod_ne n).image _
  have hSn : ∀ t ∈ S, ‖t‖ ≤ 1 := by
    rintro _ ⟨ρ, hρ, rfl⟩
    obtain ⟨u, hu, he⟩ := Dev.L28.av_prod n p ρ hρ
    rw [he, Dev.L28.vec_norm n p hpn u hu]
  have hE : maxEnergy n p (prodStates n) = Dev.Gauss.G S := Dev.Energy.maxEnergy_eq n p _
  have hμ : gaussMeasure n p = Dev.Gauss.γ (PauliString n p) := rfl
  rw [hE, hμ]
  have hint := Dev.Gauss.G_integrable S hSne 1 one_pos hSn
  have hG := hdud (PauliString n p) S 1 (Dev.L28.HH n p) hSne one_pos hSn
    (fun δ hδ => Or.inr (Dev.L28.cover n p hp1 hpn δ hδ))
  have hlog : Real.log (Real.exp 1 * p) = 1 + Real.log p := by
    have : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
    rw [Real.log_mul (Real.exp_pos 1).ne' this, Real.log_exp]
  have hlp : 0 ≤ Real.log p := Real.log_natCast_nonneg _
  have hbound : Real.sqrt (3 * n) * (Real.sqrt (Dev.L28.LL p) + 2)
      ≤ 8 * Real.sqrt (n * Real.log (Real.exp 1 * p)) := by
    set l := Real.log (Real.exp 1 * p) with hl
    have hl1 : 1 ≤ l := by
      rw [hlog]
      linarith
    have hLL : Dev.L28.LL p ≤ 3 * l := by
      unfold Dev.L28.LL
      have hpr : (0 : ℝ) < p := by exact_mod_cast hp1
      rw [Real.log_mul (by norm_num) (Real.sqrt_pos.2 hpr).ne', Real.log_sqrt hpr.le]
      have h10 : Real.log 10 ≤ 3 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have h1 := Real.exp_one_gt_d9
        have e : Real.exp 3 = Real.exp 1 ^ 3 := by
          rw [← Real.exp_nat_mul]
          norm_num
        rw [e]
        have h2 : (2.7 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
        refine le_trans ?_ h2
        norm_num
      rw [hlog]
      linarith
    have hsl : 1 ≤ Real.sqrt l := Real.one_le_sqrt.2 hl1
    have h4 : Real.sqrt (Dev.L28.LL p) ≤ 2 * Real.sqrt l := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by linarith)]
      linarith
    have h5 : Real.sqrt (3 * n) ≤ 2 * Real.sqrt n := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      linarith
    rw [Real.sqrt_mul (Nat.cast_nonneg n)]
    have h6 : Real.sqrt (Dev.L28.LL p) + 2 ≤ 4 * Real.sqrt l := by linarith
    refine (mul_le_mul h5 h6 (by positivity) (by positivity)).trans (le_of_eq (by ring))
  have hmean : ∫ g, Dev.Gauss.G S g ∂(Dev.Gauss.γ (PauliString n p))
      ≤ CD * 8 * Real.sqrt (n * Real.log (Real.exp 1 * p)) := by
    have h := hG.trans (mul_le_mul' le_rfl (Dev.L28.HH_int n p hp1))
    rw [← ENNReal.ofReal_mul hCD.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    refine h.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hbound hCD.le
  refine ⟨hint, hmean, fun t ht => ?_⟩
  have hc := (GaussianMatrix.gaussian_concentration_vector (Dev.Gauss.G S) 1 one_pos
    (Dev.Gauss.G_lip S hSne 1 hSn) t ht.le).2
  refine le_trans (measure_mono fun g hg => ?_) hc
  simp only [Set.mem_setOf_eq] at hg ⊢
  linarith

end QPSpinProfile
end

theorem solution : type_of% @QPSpinProfile.chk_lemma_2_8 := @QPSpinProfile.chk_lemma_2_8
