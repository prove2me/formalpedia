-- Prove2me | solution 1 for GlobalTheory.WeightIrred.exists_perp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:23:35.914056+00:00
-- url     : https://prove2.me/submissions/e77964aa-dc60-4e53-bd57-92a7e0f5efbc

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_bc.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsOperators
import Definitions.hex_9b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AddHomExtSingle
import Definitions.hex_d9.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGlobalGenerators
import Definitions.hex_17.hex_59.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LinearIndependentOfCommSmul
import Definitions.hex_7e.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WeightSpaceIrreducibleResidue
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_e7.hex_df.Thm_GlobalTheory_ZH_Weights_addHom_ext_single
import Theorems.hex_07.hex_b5.Thm_GlobalTheory_ZH_Weights_eLeft_apply
import Theorems.hex_01.hex_fd.Thm_GlobalTheory_ZH_Weights_eStd_swap
import Theorems.hex_64.hex_a0.Thm_GlobalTheory_ZH_Weights_exists_eStd_eq
import Theorems.hex_da.hex_45.Thm_GlobalTheory_ZModPerp_exists_eq_nsmul_zmod
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.WeightIrred
open ThetaReal GlobalGen
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω}
namespace GlobalTheory.WeightIrred
theorem _root_.solution {T : AddSubgroup S.Gam} (hT : S.IsoFree T) (x : S.Gam)
    (h : ∀ t : T, S.r • eStd S.g _ t x = 0) : ∃ b : S.Gam, x - S.N • b ∈ S.perp T := by
  obtain ⟨-, d, ⟨E⟩⟩ := hT
  choose a ha using fun t : T => ZModPerp.exists_eq_nsmul_zmod (mul_comm S.N S.r) _ (h t)
  obtain ⟨b, hb⟩ := Weights.exists_eStd_eq (T.subtype.comp E.symm.toAddMonoidHom)
    (Subtype.val_injective.comp E.symm.injective) (fun i => a (E.symm (Pi.single i 1)))
  have h3 := Weights.addHom_ext_single ((Weights.eLeft S.g _ x).comp (T.subtype.comp E.symm.toAddMonoidHom))
    (S.N • (Weights.eLeft S.g _ b).comp (T.subtype.comp E.symm.toAddMonoidHom)) fun i => by
      exact (ha _).trans (congrArg (S.N • ·) (hb i).symm)
  refine ⟨b, fun t ht => ?_⟩
  have h5 : eStd S.g _ t x = S.N • eStd S.g _ t b := by
    simpa [Weights.eLeft_apply] using DFunLike.congr_fun h3 (E ⟨t, ht⟩)
  rw [← Weights.eLeft_apply, map_sub, map_nsmul, Weights.eLeft_apply, Weights.eLeft_apply, Weights.eStd_swap, h5,
    Weights.eStd_swap _ _ t b]
  simp
end GlobalTheory.WeightIrred
