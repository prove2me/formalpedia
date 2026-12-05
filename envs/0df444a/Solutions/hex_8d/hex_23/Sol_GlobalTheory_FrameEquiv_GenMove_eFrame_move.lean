-- Prove2me | solution 1 for GlobalTheory.FrameEquiv.GenMove.eFrame_move
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:45:22.995546+00:00
-- url     : https://prove2.me/submissions/e85ab649-28a9-46a9-afc6-4bea01b3f9a1

import Mathlib
import Definitions.hex_a7.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasWitness
import Definitions.hex_59.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPushFrame
import Definitions.hex_53.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanThetaAnFib
import Definitions.hex_c5.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsApplyPvNeZero
import Definitions.hex_50.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsObjMapPhi
import Definitions.hex_84.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnFibFrEqOfExLeftEq
import Definitions.hex_ca.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalMatrixIsRatOf
import Definitions.hex_eb.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvREqOfReadsSmul
import Definitions.hex_6c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermFormReindex
import Definitions.hex_6e.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsLetterRowWeightDictionary
import Definitions.hex_ef.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FramedPointGeneratorIsThetaLevelOne
import Definitions.hex_57.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianFormAtFrameLaws
import Definitions.hex_35.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CastFrMemDom
import Definitions.hex_b0.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelOneThetaEqSmulOfSelfDualLattice
import Definitions.hex_8d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_UniformisationComponentLatticesMarkings
import Definitions.hex_0b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitFrameEqOrthonormalMulTriangular
import Definitions.hex_5e.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaMultiplierUnitary
import Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
import Definitions.hex_22.hex_df.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_NegBaseElementImNegBaseEmbedding
import Definitions.hex_95.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HostHalfRootAddConjEqOne
import Theorems.hex_80.hex_5a.Thm_GlobalTheory_OneMapRef_RatPt_isTheta_heisO

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.FrameEquiv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.FrameEquiv GlobalTheory.FrameEquiv.GenMove
open GlobalTheory.IndefiniteRowSideFullHecke.ColumnDataLaws
variable {D : D7}
theorem solution {V W : HSp D} {ψ : AddChar (AF D.host.F) ℂ}
    {om : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)} (hψ : IsStdChar D ψ (-1))
    (hom : GlobalTheory.Ker.IsWeak ψ V W om) {f : WO V W → ℂ} (hf : IsThetaFunO ψ V W f) {δ κ : GA D W} (hδ : δ ∈ GQ W)
    {m : ℂ} (hκ : om (1, κ) f = m • f) (g : GA D W) (w : WO V W) :
    eFrame ψ V W om f (δ * g * κ) (actO V W 1 δ w) = m * eFrame ψ V W om f g w := by
  have e : ((1, δ * g * κ) : GA D V × GA D W) = (1, δ) * (1, g) * (1, κ) := by simp
  have hg := hom.om_pres (1, g) f hf
  have h1 := hom.om_aut 1 (one_mem _) δ hδ _ (GlobalTheory.OneMapRef.RatPt.isTheta_heisO hψ hg w)
  rw [hom.om_heis 1 δ w _ hg] at h1
  unfold eFrame
  rw [← h1, e, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hκ, map_smul, map_smul]
  simp only [heisO, Pi.smul_apply, smul_eq_mul]
  ring
