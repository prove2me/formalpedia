-- Prove2me | solution 1 for GlobalTheory.SecFactor.key_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:41:38.229129+00:00
-- url     : https://prove2.me/submissions/c43591a2-e957-451f-94ee-08f2e4428c92

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_c9.hex_6f.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLCurveA
import Definitions.hex_d1.hex_6e.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AtlasIndep
import Definitions.hex_c1.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicVanishingDivisibleCoordStatement
import Definitions.hex_7f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InverseMapCoordDerivativeNeZeroStatement
import Definitions.hex_9e.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSmoothPotentialGlueStatement
import Definitions.hex_03.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalSectionSmoothPolydisc
import Theorems.hex_fd.hex_31.Thm_GlobalTheory_SecFactor_holo_chart
import Theorems.hex_86.hex_ec.Thm_GlobalTheory_SecFactor_smooth_chart
import Theorems.hex_3d.hex_90.Thm_GlobalTheory_SecFactor_transition
import Theorems.hex_32.hex_10.Thm_GlobalTheory_SecFactor_sq_norm_exp
import Theorems.hex_bc.hex_db.Thm_GlobalTheory_T_holomorphic_vanishing_divisible_coord
import Theorems.hex_82.hex_3c.Thm_GlobalTheory_T_inverse_map_coord_derivative_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.SecFactor
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace GlobalTheory.SecFactor
theorem _root_.solution (A : FinHolAtlas e X) {m : ℕ} (L : Fin m → LocPot X) (s : Fin m → X → X → ℂ)
    (D : Fin m → Set X) (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) (σ : Fin m → Option (Fin e))
    (hB : IsBoundary A L s D) (hP : IsAdaptedPolydisc A D ψ σ) (i : Fin m)
    (z0 : Fin e → ℂ) (hz0 : z0 ∈ Metric.ball (0 : Fin e → ℂ) 1) :
    ∃ V : Set (Fin e → ℂ), IsOpen V ∧ z0 ∈ V ∧ ∃ F : (Fin e → ℂ) → ℝ, ContDiffOn ℝ ∞ F V ∧
      ∀ z ∈ V ∩ Metric.ball (0 : Fin e → ℂ) 1,
        normSec (L i) (s i) (ψ.symm z) ^ 2 = Option.elim (σ i) 1 (fun k => ‖z k‖ ^ 2) * Real.exp (-F z) := by
  obtain ⟨hPot, hSec, hSNC, -⟩ := hB i
  obtain ⟨hcψ, hball, -, hD⟩ := hP
  set y0 := ψ.symm z0 with hy0def
  obtain ⟨ψ', hc', hy0, hsub, σ', -, hW, u, hu, hu0, hs⟩ := hSNC y0
  set Ω := ψ.target ∩ ψ.symm ⁻¹' ψ'.source ∩ Metric.ball (0 : Fin e → ℂ) 1 with hΩdef
  have hΩ : IsOpen Ω := (ψ.isOpen_inter_preimage_symm ψ'.open_source).inter Metric.isOpen_ball
  have hz0Ω : z0 ∈ Ω := ⟨⟨hball hz0, hy0⟩, hz0⟩
  set mf : (Fin e → ℂ) → ℂ := fun z => Option.elim (σ' i) 1 (fun j => ψ' (ψ.symm z) j) with hmf
  have hs' : ∀ y ∈ ψ'.source, s i y0 y = u y * Option.elim (σ' i) 1 (fun j => ψ' y j) := by
    intro y hy
    rw [hs y hy]
    congr 1
    rw [Finset.prod_eq_single i]
    · cases h : σ' i <;> simp [h]
    · intro k' _ hk'
      cases h : σ' k' <;> simp [h, Pi.single_apply, hk']
    · simp

  have hnorm : ∀ z ∈ Ω, normSec (L i) (s i) (ψ.symm z) ^ 2 =
      (‖u (ψ.symm z)‖ ^ 2 * ‖mf z‖ ^ 2) * Real.exp (-2 * (L i).φ y0 (ψ.symm z)) := by
    intro z hz
    have hy : ψ.symm z ∈ ψ'.source := hz.1.2
    have hg := hSec.2 (ψ.symm z) y0 (ψ.symm z) ⟨(L i).mem_U _, hsub hy⟩
    unfold normSec
    rw [hg, hs' _ hy, sq_norm_exp _ _ (norm_nonneg _), norm_mul, mul_pow]

  have hΦ : ContDiffOn ℝ ∞ (fun z => (L i).φ y0 (ψ.symm z)) Ω :=
    (smooth_chart hcψ ((L i).isOpen_U y0) (hPot.1 y0)).mono fun z hz => ⟨hz.1.1, hsub hz.1.2⟩
  have hU' : AnalyticOnNhd ℂ (fun z => u (ψ.symm z)) Ω :=
    (holo_chart hcψ ψ'.open_source hu).mono fun z hz => hz.1
  have hT : AnalyticOnNhd ℂ (fun z => ψ' (ψ.symm z)) Ω :=
    (transition hcψ hc').mono fun z hz => hz.1
  have hTj : ∀ j, AnalyticOnNhd ℂ (fun z => ψ' (ψ.symm z) j) Ω := fun j z hz =>
    ((ContinuousLinearMap.proj j : (Fin e → ℂ) →L[ℂ] ℂ).analyticAt _).comp (hT z hz)
  have hm : AnalyticOnNhd ℂ mf Ω := by
    cases h : σ' i with
    | none => simp only [hmf, h]; exact analyticOnNhd_const
    | some j => simp only [hmf, h]; exact hTj j

  have hmne : ∀ z ∈ Ω, ψ.symm z ∉ D i → mf z ≠ 0 := by
    intro z hz hzD hzero
    apply hzD
    cases h : σ' i with
    | none => simp [hmf, h] at hzero
    | some j =>
      simp only [hmf, h, Option.elim] at hzero
      have := (Set.ext_iff.1 (hW i) (ψ.symm z)).2 ⟨hz.1.2, j, h, hzero⟩
      exact this.1

  have key : ∃ V ⊆ Ω, IsOpen V ∧ z0 ∈ V ∧ ∃ a : (Fin e → ℂ) → ℂ, ContDiffOn ℝ ∞ a V ∧
      (∀ z ∈ V, a z ≠ 0) ∧ ∀ z ∈ V, ‖mf z‖ ^ 2 = Option.elim (σ i) 1 (fun k => ‖z k‖ ^ 2) * ‖a z‖ ^ 2 := by
    have hmC : ContDiffOn ℝ ∞ mf Ω := (hm.contDiffOn hΩ.uniqueDiffOn).restrict_scalars ℝ
    cases hσ : σ i with
    | none =>
      refine ⟨Ω, subset_rfl, hΩ, hz0Ω, mf, hmC, fun z hz => hmne z hz ?_, fun z _ => by simp⟩
      intro hzD
      obtain ⟨k, hk, -⟩ := (hD z hz.2 i).1 hzD
      simp [hσ] at hk
    | some k =>
      by_cases hk0 : z0 k = 0
      · have hy0D : y0 ∈ D i := (hD z0 hz0 i).2 ⟨k, hσ, hk0⟩
        obtain ⟨j, hj⟩ : ∃ j, σ' i = some j := by
          have := (Set.ext_iff.1 (hW i) y0).1 ⟨hy0D, hy0⟩
          obtain ⟨j, hj, -⟩ := this.2
          exact ⟨j, hj⟩
        have hvan : ∀ z ∈ Ω, z k = 0 → ψ' (ψ.symm z) j = 0 := by
          intro z hz hzk
          have hzD : ψ.symm z ∈ D i := (hD z hz.2 i).2 ⟨k, hσ, hzk⟩
          obtain ⟨j', hj', hzero⟩ := ((Set.ext_iff.1 (hW i) (ψ.symm z)).1 ⟨hzD, hz.1.2⟩).2
          rw [hj] at hj'
          cases hj'
          exact hzero
        obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hΩ z0 hz0Ω
        obtain ⟨g, hg, hg0, hgeq⟩ := GlobalTheory.T.holomorphic_vanishing_divisible_coord (fun z => ψ' (ψ.symm z) j) z0 r k hr hk0
          ((hTj j).mono hrV) (fun z hz hzk => hvan z (hrV hz) hzk)
        have hS : AnalyticOnNhd ℂ (fun w => ψ (ψ'.symm w)) (ψ'.target ∩ ψ'.symm ⁻¹' ψ.source) :=
          transition hc' hcψ
        have hy0ψ : y0 ∈ ψ.source := ψ.map_target (hball hz0)
        have hTz0 : ψ' y0 ∈ ψ'.target ∩ ψ'.symm ⁻¹' ψ.source :=
          ⟨ψ'.map_source hy0, by simp only [Set.mem_preimage, ψ'.left_inv hy0]; exact hy0ψ⟩
        have hne := GlobalTheory.T.inverse_map_coord_derivative_ne_zero (fun z => ψ' (ψ.symm z)) (fun w => ψ (ψ'.symm w)) z0 j k
          ((hT z0 hz0Ω).differentiableAt) ((hS _ hTz0).differentiableAt)
          (by show ψ (ψ'.symm (ψ' y0)) = z0; rw [ψ'.left_inv hy0, hy0def, ψ.right_inv (hball hz0)])
          (by
            filter_upwards [(ψ'.isOpen_inter_preimage_symm ψ.open_source).mem_nhds hTz0] with w hw
            show ψ' (ψ.symm (ψ (ψ'.symm w))) = w
            rw [ψ.left_inv hw.2, ψ'.right_inv hw.1])
          hk0
          (by filter_upwards [hΩ.mem_nhds hz0Ω] with z hz hzk using hvan z hz hzk)
        rw [← hg0] at hne
        refine ⟨Metric.ball z0 r ∩ g ⁻¹' {0}ᶜ, fun z hz => hrV hz.1,
          hg.continuousOn.isOpen_inter_preimage Metric.isOpen_ball isOpen_compl_singleton,
          ⟨Metric.mem_ball_self hr, hne⟩, g, hg.mono Set.inter_subset_left, fun z hz => hz.2,
          fun z hz => ?_⟩
        simp only [hmf, hj, hσ, Option.elim]
        rw [hgeq z hz.1, norm_mul, mul_pow]
      · have hVo : IsOpen (Ω ∩ {z | z k ≠ 0}) :=
          hΩ.inter (isOpen_ne_fun (continuous_apply k) continuous_const)
        have hcoord : AnalyticOnNhd ℂ (fun z : Fin e → ℂ => z k) (Ω ∩ {z | z k ≠ 0}) := fun z _ =>
          (ContinuousLinearMap.proj k : (Fin e → ℂ) →L[ℂ] ℂ).analyticAt z
        have hdiv : AnalyticOnNhd ℂ (fun z => mf z / z k) (Ω ∩ {z | z k ≠ 0}) :=
          (hm.mono Set.inter_subset_left).div hcoord fun z hz => hz.2
        refine ⟨Ω ∩ {z | z k ≠ 0}, Set.inter_subset_left, hVo, ⟨hz0Ω, hk0⟩, fun z => mf z / z k,
          (hdiv.contDiffOn hVo.uniqueDiffOn).restrict_scalars ℝ, fun z hz => ?_, fun z hz => ?_⟩
        · refine div_ne_zero (hmne z hz.1 fun hzD => ?_) hz.2
          obtain ⟨k', hk', hzk'⟩ := (hD z hz.1.2 i).1 hzD
          rw [hσ] at hk'
          cases hk'
          exact hz.2 hzk'
        · have h2 : z k ≠ 0 := hz.2
          simp only [hσ, Option.elim]
          rw [norm_div, div_pow]
          field_simp
  obtain ⟨V, hVΩ, hV, hz0V, a, ha, ha0, hma⟩ := key
  refine ⟨V, hV, hz0V, fun z => -Real.log (‖u (ψ.symm z)‖ ^ 2 * ‖a z‖ ^ 2) + 2 * (L i).φ y0 (ψ.symm z), ?_, ?_⟩
  · have hu2 : ContDiffOn ℝ ∞ (fun z => ‖u (ψ.symm z)‖ ^ 2) V :=
      (contDiff_norm_sq ℝ).comp_contDiffOn (((hU'.contDiffOn hΩ.uniqueDiffOn).restrict_scalars ℝ).mono hVΩ)
    have ha2 : ContDiffOn ℝ ∞ (fun z => ‖a z‖ ^ 2) V := (contDiff_norm_sq ℝ).comp_contDiffOn ha
    refine ((hu2.mul ha2).log fun z hz => ?_).neg.add ((hΦ.mono hVΩ).const_smul (2 : ℝ) |>.congr fun z _ => ?_)
    · exact mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.2 (hu0 _ (hVΩ hz).1.2))) (pow_ne_zero _ (norm_ne_zero_iff.2 (ha0 z hz)))
    · simp [smul_eq_mul]
  · intro z hz
    rw [hnorm z (hVΩ hz.1), hma z hz.1]
    have hpos : 0 < ‖u (ψ.symm z)‖ ^ 2 * ‖a z‖ ^ 2 :=
      mul_pos (pow_pos (norm_pos_iff.2 (hu0 _ (hVΩ hz.1).1.2)) _) (pow_pos (norm_pos_iff.2 (ha0 z hz.1)) _)
    rw [neg_add, neg_neg, Real.exp_add, Real.exp_log hpos]
    have : Real.exp (-(2 * (L i).φ y0 (ψ.symm z))) = Real.exp (-2 * (L i).φ y0 (ψ.symm z)) := by ring_nf
    rw [this]; ring
end GlobalTheory.SecFactor
