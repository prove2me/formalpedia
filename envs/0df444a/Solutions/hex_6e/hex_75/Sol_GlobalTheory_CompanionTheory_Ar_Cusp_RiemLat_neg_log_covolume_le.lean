-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.RiemLat.neg_log_covolume_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:24:11.45182+00:00
-- url     : https://prove2.me/submissions/8633f388-d13f-46f1-a2e7-32e22f1081c1

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_80.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicSublatticeGramDeterminantStatement
import Definitions.hex_4a.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicSublatticeCovolumePositiveStatement
import Definitions.hex_88.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicEigencomponentConjugateFormStatement
import Definitions.hex_b0.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_LinearIndependentRealOfIntOfDiscrete
import Definitions.hex_d6.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_PMinkowskiCovolumeBound
import Definitions.hex_76.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_PCuspWeightBound
import Definitions.hex_f0.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumAndCuspWeightBounds
import Theorems.hex_d6.hex_7d.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_hermite_gram_minkowski
import Theorems.hex_9c.hex_19.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_RiemLat_reForm_apply_alt
import Theorems.hex_6d.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_RiemLat_normSq_nonneg_bis
import Theorems.hex_e3.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_RiemLat_lam1_le_alt
import Theorems.hex_b9.hex_87.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_RiemLat_gram_re_posSemidef
import Theorems.hex_ab.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_RiemLat_card_le_of_isNzFamily
import Theorems.hex_8f.hex_00.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_RiemLat_free_finite_submodule
import Theorems.hex_6a.hex_a1.Thm_GlobalTheory_CompanionTheory_Relay_isotropic_sublattice_covolume_positive
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_ee.hex_c5.Thm_GlobalTheory_T_isotropic_sublattice_covolume_positive
import Theorems.hex_5f.hex_73.Thm_GlobalTheory_T_isotropic_sublattice_gram_determinant
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_fc.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_LowerBound_CuspWeightBound_proof_31f7e20228db
import Theorems.hex_36.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_LowerBound_MinkowskiCovolumeBound_proof_2210cebcfdbc
import Theorems.hex_24.hex_09.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_hodgeAdd_apply_ea5c448a954c
import Theorems.hex_76.hex_49.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_ULogBound_proof_de64449d1f00
import Theorems.hex_6b.hex_06.Thm_P2M_GroundTheory_Heights__Heights_Regular_BoundedGlue_proof_d6b5ddec5d81
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_hodgeAdd_apply_ea5c448a954c
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open scoped MatrixOrder InnerProductSpace
open GlobalTheory.CompanionTheory.Ar.Cusp.RiemLat
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
  {Ψ : Type} [Fintype Ψ] (R : RiemLat E g Λ)
namespace GlobalTheory.CompanionTheory.Ar.Cusp.RiemLat
theorem _root_.solution {σ : Ψ → (𝓞 E →+* ℂ)} {m : ℕ} (hσ : IsCMFam σ) (hm : R.HasRank σ m) (hm1 : 1 ≤ m) (τ : Ψ)
    (hlam : 0 < R.lam1) {I : Submodule (𝓞 E) Λ} (hI : IsIsoSub R.form I) (hI0 : I ≠ ⊥) :
    -Real.log (R.nz σ I) ≤ Fintype.card Ψ * m * (2 * max 0 (Real.log (1 / R.lam1)) +
        Real.log (2 * Fintype.card Ψ * m * (|(discr E : ℝ)| ^ (1 / (Module.finrank ℚ E : ℝ))))) ∧
      Module.finrank (𝓞 E) I ≤ m := by
  obtain ⟨⟨r, v, hv⟩, hall⟩ := GlobalTheory.T.isotropic_sublattice_covolume_positive E g Λ Ψ R σ I hσ hI hI0
  obtain ⟨-, hN, hr⟩ := hall r v hv
  have hrm : r ≤ m := R.card_le_of_isNzFamily hm τ hI hv
  refine ⟨?_, hr ▸ hrm⟩
  obtain ⟨hfree, hfinI⟩ := R.free_finite_submodule I
  set rd : ℝ := |(discr E : ℝ)| ^ (1 / (Module.finrank ℚ E : ℝ)) with hrd
  have hrd1 : 1 ≤ rd := by
    refine Real.one_le_rpow ?_ (by positivity)
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero E)
  let b := Module.finBasis ℤ I
  set n := Module.finrank ℤ I with hndef
  obtain ⟨hn, hdet⟩ := GlobalTheory.T.isotropic_sublattice_gram_determinant E g Λ Ψ R σ I hσ hI hI0 n b
  set f := Fintype.card Ψ with hf
  have hf1 : 1 ≤ f := Fintype.card_pos_iff.2 ⟨τ⟩
  have hr1 : 1 ≤ r := hv.1
  rw [← hr] at hn hdet
  set G : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (R.ip (R.P (b i : Λ)) (R.P (b j : Λ))).re with hG
  have hpos : 0 < R.nz σ I * rd ^ (f * r) := by positivity
  have hdet0 : 0 < G.det := by rw [hdet]; positivity
  have hn1 : 1 ≤ n := by
    rw [hn]; nlinarith [Nat.mul_le_mul hf1 hr1]
  have hmink := hermite_gram_minkowski hn1 G (R.gram_re_posSemidef _) hdet0 R.lam1 hlam.le (by
    intro c hc
    set w : Λ := ∑ i, c i • (b i : Λ) with hw
    have hw0 : w ≠ 0 := by
      intro h0
      apply hc
      have h1 : ∑ i, c i • b i = 0 := by
        apply Subtype.ext
        simpa [hw] using h0
      funext i
      exact Fintype.linearIndependent_iff.1 b.linearIndependent c h1 i
    have h1 := R.lam1_le_alt w hw0
    have h2 : R.lam1 ^ 2 ≤ R.normSq w := by
      have := pow_le_pow_left₀ hlam.le h1 2
      rwa [Real.sq_sqrt (R.normSq_nonneg_bis w)] at this
    have h3 : R.P w = ∑ i, (c i : ℝ) • R.P (b i : Λ) := by
      rw [hw, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, Int.cast_smul_eq_zsmul]
    have h4 : R.normSq w = ∑ i, ∑ j, (c i : ℝ) * (c j : ℝ) * G i j := by
      show (R.ip (R.P w) (R.P w)).re = _
      rw [h3, ← reForm_apply_alt]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, reForm_apply_alt]
      simp only [smul_eq_mul, Finset.mul_sum, hG, of_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rwa [h4] at h2)
  rw [hdet, Real.sqrt_sq hpos.le] at hmink
  have hcast : (n : ℝ) = 2 * f * r := by rw [hn]; push_cast; ring
  rw [hcast] at hmink
  rw [hn] at hmink
  have := GroundTheory.Heights₂.Heights.LowerBound.CuspWeightBound.proof f m r rd R.lam1 (R.nz σ I) _
    { one_le_f := hf1
      one_le_j' := hm1
      one_le_ρ := hr1
      ρ_le_j' := hrm
      one_le_rd := hrd1
      lam_pos := hlam
      NI_pos := hN
      covol_pos := hpos
      covol_eq := rfl
      minkowski := hmink }
  exact this
end GlobalTheory.CompanionTheory.Ar.Cusp.RiemLat
