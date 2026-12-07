-- Prove2me | solution 1 for GlobalTheory.XTermFinParts.exists_compact_annihilator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:15:48.760278+00:00
-- url     : https://prove2.me/submissions/40e13dd2-9c4e-457a-a9f8-9b91f31de58f

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationLeviIntegralImports
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_60.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAddCharSymplecticLocalLatticeEqOne
import Definitions.hex_fb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPrimeAdditiveCharacterUnramified
import Definitions.hex_2d.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPosNatMemOpenAdeleSubgroup
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCompactLatticeStabilizerBoundedReal
import Definitions.hex_af.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanCommutingIsometriesBounded
import Definitions.hex_15.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedNormCompactPreimage
import Definitions.hex_eb.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCompletionStableBaseChange
import Definitions.hex_09.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaFinite
import Theorems.hex_ab.hex_52.Thm_GlobalTheory_XTermFinParts_exists_factorial
import Theorems.hex_ed.hex_e7.Thm_GlobalTheory_XTermFinParts_isCompact_mul_mem
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_6f.hex_20.Thm_GlobalTheory_BaseIdeleTriv_adele_mul_apply
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_4a.hex_4f.Thm_GlobalTheory_LatVacArith_psi_fin_rat
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_bd.hex_54.Thm_GlobalTheory_SplitUnram_mem_adelicIdeal_codiff_iff
import Theorems.hex_cf.hex_82.Thm_GlobalTheory_StdDual_codiff_ne_zero
import Theorems.hex_a3.hex_e1.Thm_GlobalTheory_StdDual_mem_adelicIdeal_codiff_iff
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.XTermFinParts
variable {F : Type} [Field F] [NumberField F]
variable {ψ : AddChar (AF F) ℂ}
namespace GlobalTheory.XTermFinParts
theorem _root_.solution (hψ : IsStd ψ) {N : Set (Af F)} (hN : N ∈ 𝓝 (0 : Af F)) :
    ∃ C : Set (Af F), IsCompact C ∧ ∀ y, (∀ a ∈ N, ψ (pairA F 0 (y * a)) = 1) → y ∈ C := by
  obtain ⟨n, hn⟩ := exists_factorial hN
  have hx : ((n.factorial : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have hI : (GlobalTheory.StdDual.codiff F)⁻¹ ≠ 0 := inv_ne_zero GlobalTheory.StdDual.codiff_ne_zero
  obtain ⟨a, ha, ha0⟩ : ∃ a : F, a ∈ (GlobalTheory.StdDual.codiff F)⁻¹ ∧ a ≠ 0 := by
    by_contra h
    push_neg at h
    exact hI (FractionalIdeal.eq_zero_iff.2 h)
  refine ⟨_, isCompact_mul_mem (mul_ne_zero ha0 hx), fun y hy v => ?_⟩
  have h1 := (GlobalTheory.SplitUnram.mem_adelicIdeal_codiff_iff hψ.1 (GlobalTheory.LatVacArith.psi_fin_rat hψ)
    (((n.factorial : ℕ) : Af F) * y)).2 fun α hα => by
      have := hy _ (hn α hα)
      rwa [show y * (((n.factorial : ℕ) : Af F) * α) = α * (((n.factorial : ℕ) : Af F) * y) by ring] at this
  have h2 := (GlobalTheory.Idele.mem_adelicIdeal_iff GlobalTheory.StdDual.codiff_ne_zero).1 h1 v
  have h3 := (GlobalTheory.Idele.mem_adelicIdeal_iff hI).1 ((GlobalTheory.Idele.algebraMap_mem_adelicIdeal hI a).2 ha) v
  rw [FractionalIdeal.count_inv, neg_neg] at h3
  rw [map_mul, map_natCast, mul_assoc, HeightOneSpectrum.mem_adicCompletionIntegers, GlobalTheory.Idele.adele_mul_apply, map_mul]
  refine (mul_le_mul' h3 h2).trans ?_
  rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
end GlobalTheory.XTermFinParts
