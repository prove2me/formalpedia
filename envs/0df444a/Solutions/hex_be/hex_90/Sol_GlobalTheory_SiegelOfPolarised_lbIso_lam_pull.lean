-- Prove2me | solution 1 for GlobalTheory.SiegelOfPolarised.lbIso_lam_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:15:21.498454+00:00
-- url     : https://prove2.me/submissions/5ce0913c-b730-430a-8e65-c91063641129

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecImageNonzeroLocus
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_08.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenMovePow
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_e9.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_KTrivExternalTensorPowerLineBundle
import Definitions.hex_48.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSiegPreOfPolAV
import Theorems.hex_00.hex_9e.Thm_GlobalTheory_SiegelOfPolarised_prod_lam
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_15.hex_ca.Thm_GlobalTheory_PrimNorm_lbIso_nested
import Theorems.hex_8e.hex_53.Thm_GlobalTheory_PrimNorm_prod_square_id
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
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.SiegelOfPolarised
open PrimNorm
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A] {L : LB A.left}
namespace GlobalTheory.SiegelOfPolarised
theorem _root_.solution (hL : L.IsLB) (x y : A ⊗ A ⟶ A)
    (h : diff₂ (ptCls L _) x y = diff₂ (ptCls L _) (fst A A) (snd A A)) :
    LBIso (abelian₂ A L) ((abelian₂ A L).pull (lift x y).left) :=
  LBIso.symm (lbIso_nested hL _ _ _ _ _ _ (by
    rw [Fintype.prod_unique, zpow_one]
    exact (prod_lam x y (cls L)).trans (h.trans (prod_square_id _ _ (cls L)).symm)))
end GlobalTheory.SiegelOfPolarised
