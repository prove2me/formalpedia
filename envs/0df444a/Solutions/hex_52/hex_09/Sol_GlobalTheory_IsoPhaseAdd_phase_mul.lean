-- Prove2me | solution 1 for GlobalTheory.IsoPhaseAdd.phase_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:02:08.793423+00:00
-- url     : https://prove2.me/submissions/4833fc67-8cc9-4df9-92da-7e21dd1a804c

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralEqZeroOfMulRight
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_dc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentFundamentalDomain
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_f7.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPhaseAdditive
import Theorems.hex_24.hex_3e.Thm_GlobalTheory_IsoPhaseAdd_hA_smul_add_left
import Theorems.hex_ac.hex_a3.Thm_GlobalTheory_IsoPhaseAdd_hA_mat_mulVec
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_a0.hex_00.Thm_GlobalTheory_IdemModTwo_SplitAt_orth
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_9f.hex_4b.Thm_GlobalTheory_Orb_IsGroupCoord_inv_mem
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_c3.hex_de.Thm_GlobalTheory_RatRow_phase
import Theorems.hex_52.hex_a8.Thm_GlobalTheory_RootExch_hA_add_right
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_30.hex_25.Thm_GlobalTheory_UnipCT_unip_eq
import Theorems.hex_d5.hex_54.Thm_GlobalTheory_UnipMass_ProdFormula_hA_add_right
import Theorems.hex_1c.hex_cd.Thm_GlobalTheory_UnipMass_Unitary_hA_add_right
import Theorems.hex_5a.hex_c2.Thm_GlobalTheory_UnipMass_hA_add_right
import Theorems.hex_89.hex_7a.Thm_GlobalTheory_UnipMass_hA_incV
import Theorems.hex_ce.hex_ad.Thm_GlobalTheory_UnipMass_incM_mulVec_incV
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IsoPhaseAdd
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.IsoPhaseAdd
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (d d₁ : ℕ) (W : Spc F E d) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (i₀ i₁ r' s' : ℕ), IsCMExt F E σ → W.IsSkew σ B r' s' →
    H'.IsAdapted σ B W W₁ i₀ i₁ → ∀ w : Fin d₁ → E, ∀ u ∈ unip σ W H', ∀ v ∈ unip σ W H',
      GlobalTheory.IsoPhase.phase σ W H' w (u * v) = GlobalTheory.IsoPhase.phase σ W H' w u + GlobalTheory.IsoPhase.phase σ W H' w v := by
  intro F E _ _ _ _ _ σ B d d₁ W W₁ H' i₀ i₁ r' s' _ _ hH w u hu v hv
  rw [GlobalTheory.UnipCT.unip_eq] at hu hv
  have hui := (GlobalTheory.UnipCT.unipSet σ W H').inv_mem hu
  set a : Fin d → AE F E := incV F (H'.ι *ᵥ w) with ha
  set X : Fin d → AE F E := incV F H'.x
  set Y : Fin d → AE F E := incV F H'.y

  have haY : GlobalTheory.UnipMass.hA σ W.J a Y = 0 := by
    rw [ha, GlobalTheory.UnipMass.hA_incV, (hH.orth w).2, map_zero]

  set t : Fin d → AE F E := mat u⁻¹ *ᵥ Y - Y with ht
  have hXt : GlobalTheory.UnipMass.hA σ W.J X t = 0 := by
    have hx : mat u⁻¹ *ᵥ X = X := hui.1
    have h1 := hA_mat_mulVec σ u⁻¹ X Y
    rw [hx] at h1
    have h2 : mat u⁻¹ *ᵥ Y = t + Y := by rw [ht, sub_add_cancel]
    rw [h2, GlobalTheory.UnipMass.hA_add_right] at h1
    exact add_eq_right.1 h1

  obtain ⟨c, hc⟩ := hv.2 (incV F w)
  rw [GlobalTheory.UnipMass.incM_mulVec_incV] at hc
  have hc' : mat v *ᵥ a = a + c • X := hc
  have hvt : GlobalTheory.UnipMass.hA σ W.J a (mat v⁻¹ *ᵥ t) = GlobalTheory.UnipMass.hA σ W.J a t := by
    have h1 := hA_mat_mulVec σ v a (mat v⁻¹ *ᵥ t)
    rw [Matrix.mulVec_mulVec, ← GlobalTheory.UnipCT.mat_mul', mul_inv_cancel, hc'] at h1
    have h3 : mat (1 : UA σ W.J) = 1 := rfl
    rw [h3, Matrix.one_mulVec, add_comm, hA_smul_add_left, hXt, mul_zero, zero_add] at h1
    exact h1.symm
  have key : GlobalTheory.UnipMass.hA σ W.J a (mat (u * v)⁻¹ *ᵥ Y) =
      GlobalTheory.UnipMass.hA σ W.J a (mat u⁻¹ *ᵥ Y) + GlobalTheory.UnipMass.hA σ W.J a (mat v⁻¹ *ᵥ Y) := by
    have e1 : mat u⁻¹ *ᵥ Y = Y + t := by rw [ht, add_sub_cancel]
    rw [mul_inv_rev, GlobalTheory.UnipCT.mat_mul', ← Matrix.mulVec_mulVec, e1, Matrix.mulVec_add, GlobalTheory.UnipMass.hA_add_right,
      hvt, GlobalTheory.UnipMass.hA_add_right, haY, zero_add, add_comm]
  unfold GlobalTheory.IsoPhase.phase
  rw [← ha, key, map_add, neg_add]
end GlobalTheory.IsoPhaseAdd
