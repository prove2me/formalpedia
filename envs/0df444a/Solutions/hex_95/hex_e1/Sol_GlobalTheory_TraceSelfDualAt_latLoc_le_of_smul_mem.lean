-- Prove2me | solution 1 for GlobalTheory.TraceSelfDualAt.latLoc_le_of_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:07:13.235322+00:00
-- url     : https://prove2.me/submissions/f13c728c-052c-4a9a-8dc8-eaa22e4a2df4

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
import Definitions.hex_75.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactAndIwasawaOf
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_50.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualLatticeLocalisedByDifferent
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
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
open GlobalTheory.Doubling GlobalTheory.ThK.DblKer
noncomputable section
open GlobalTheory GlobalTheory.TraceSelfDualAt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
omit [NumberField E]
namespace GlobalTheory.TraceSelfDualAt
theorem _root_.solution {n : ℕ} (v : HeightOneSpectrum (𝓞 F)) (s : 𝓞 F) (hs : s ∉ v.asIdeal)
    (L L' : Submodule (𝓞 E) (Fin n → E)) (h : ∀ y ∈ L, algebraMap F E (s : F) • y ∈ L') :
    latLoc F L v ≤ latLoc F L' v := by
  have hs0 : (s : F) ≠ 0 := by
    intro h0
    exact hs (by rw [show s = 0 from Subtype.ext h0]; exact zero_mem _)
  have hv : v.valuation F (s : F) = 1 := by
    exact (v.valuation_of_algebraMap (K := F) s).trans (HeightOneSpectrum.intValuation_eq_one_iff.2 hs)
  have hinv : algebraMap F (Fv F v) (s : F)⁻¹ ∈ v.adicCompletionIntegers F := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    refine le_of_eq ((HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v _).trans ?_)
    change v.valuation F (s : F)⁻¹ = 1
    rw [map_inv₀, hv, inv_one]
  intro y hy
  refine latLoc_induction (p := fun y => y ∈ latLoc F L' v) (fun a ha x hx => ?_) (zero_mem _)
    (fun _ _ => add_mem) (fun _ => neg_mem) hy
  have h2 := tmul_mem_latLoc (mul_mem hinv ha) (h x hx)
  convert h2 using 2 with i
  rw [Pi.smul_apply, algebraMap_smul, ← TensorProduct.smul_tmul, ← Algebra.smul_def, smul_smul,
    mul_inv_cancel₀ hs0, one_smul]
end GlobalTheory.TraceSelfDualAt
