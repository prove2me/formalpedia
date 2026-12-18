-- Prove2me | solution 1 for P2M_GlobalTheory_PreValForm_Q_neg__222dbccc2ff5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T12:15:46.881863+00:00
-- url     : https://prove2.me/submissions/748fcc6f-da1b-42d5-a395-bae52bde04ef

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_b9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPelUnifPsiCoord
import Definitions.hex_2f.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ValuationFormPsiBalancedSymmetricPeriodForm
import Definitions.hex_26.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFiniteCubeInduction
import Definitions.hex_65.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValEqOfAppInjective
import Definitions.hex_06.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TauBimultOfIsPullDeg
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_b9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullbackDegPreStrictLineBundleIso
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_fe.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSymmetricFormAlongDvr
import Theorems.hex_8c.hex_b7.Thm_GlobalTheory_PreValForm_qVal_unique
import Theorems.hex_06.hex_c0.Thm_GlobalTheory_PrincipalIntegral_sym
import Theorems.hex_54.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_genHasVal_corr
import Theorems.hex_5b.hex_f1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_genHasVal_mulGen
import Theorems.hex_9b.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_genHasVal_pullGen_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.PolFan GlobalTheory.TorRef
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PreValForm
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {ϖ : V} (hϖ : Irreducible ϖ) (D : DegPre V)
variable {Q : D.X → ℤ}
include hϖ
namespace GlobalTheory.PreValForm
theorem _root_.solution (hE : D.PsiEven) (hQ : QForm.IsQ D ϖ Q) (χ : D.X) : Q (-χ) = Q χ := by
  have hL := D.P.isLB
  have hsym := genHasVal_pullGen_of (ϖ := ϖ) D.P.L _ _ D.sym D.sym_gen (D.c χ).left (D.xK χ)
    (QForm.ptK_eq D χ)
  have h1 := genHasVal_mulGen hϖ D.P.L hL _ _ _ _ _ _ _ _ _ _ (hQ (-χ)) hsym
  have := qVal_unique hϖ D
    (genHasVal_corr hϖ D.P.L hL D.P.A.hom _ _ _ _ _ _ _ _ (by ((simp [Sum.forall, Fin.forall_fin_succ, Over.w, Over.w_assoc, eSec, Matrix.cons_val_zero, Matrix.cons_val_succ]))) (by ((simp [Sum.forall, Fin.forall_fin_succ, Over.w, Over.w_assoc, eSec, Matrix.cons_val_zero, Matrix.cons_val_succ]))) _ _ (D.psi_gen χ) (hE χ) h1) (hQ χ)
  linarith
end GlobalTheory.PreValForm
