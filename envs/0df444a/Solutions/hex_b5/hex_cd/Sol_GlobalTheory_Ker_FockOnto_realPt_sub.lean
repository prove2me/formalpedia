-- Prove2me | solution 1 for GlobalTheory.Ker.FockOnto.realPt_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T12:20:42.619151+00:00
-- url     : https://prove2.me/submissions/8991cf2d-7449-4dfd-a8cd-31ebeffebe78

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_39.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPeriodMapHomeomorphRiemannFormDensity
import Definitions.hex_99.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_GaussRMulFactor
import Definitions.hex_c8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsThetaEqOfTranslationInvariantMultipleStatement
import Definitions.hex_de.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPointsClassicalModelRealVectorSpaceStatement
import Definitions.hex_23.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelOrthonormalFrameInDomainPeriodLinearStatement
import Definitions.hex_df.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaFunctionSpaceHeisenbergLawsStatement
import Definitions.hex_55.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicZakThetaExistsUniqueStatement
import Definitions.hex_d0.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AnnihilationCreationPeriodCoordinatesStatement
import Definitions.hex_a1.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsTestFunctionOfFockVacuumThetaFunction
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.FockOnto
variable {D : D7} {S T : HSp D}
namespace GlobalTheory.Ker.FockOnto
theorem _root_.solution (C : Ctx S T) (y : Matrix (Fin S.rank) (Fin T.rank) D.host.E) :
    C.realPt (ratW T S yᵀ - finW S T y) = embR C.X y := by
  funext σ k a
  change conj (C.θ (C.m.e.symm σ) (infPart D (incA D (y k a) - (pairA D.host.F 0 1) ⊗ₜ[D.host.F] y k a))) =
    σ.1 (y k a)
  have h0 : infPart D ((pairA D.host.F 0 1) ⊗ₜ[D.host.F] y k a) = 0 := by
    have : infPart D (pairA D.host.F 0 1 ⊗ₜ[D.host.F] y k a) = (0 : Ainf D.host.F) ⊗ₜ[D.host.F] y k a := rfl
    rw [this, TensorProduct.zero_tmul]
  have h1 : infPart D (incA D (y k a)) = (1 : Ainf D.host.F) ⊗ₜ[D.host.F] y k a := rfl
  have h2 := C.m.e_emb (C.m.e.symm σ)
  rw [Equiv.apply_symm_apply] at h2
  rw [RingHom.map_sub, h0, h1, sub_zero, (C.inf _).1, h2, ComplexEmbedding.conjugate_coe_eq]
end GlobalTheory.Ker.FockOnto
