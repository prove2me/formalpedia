-- Prove2me | solution 1 for GlobalTheory.Ker.FockAlg.aPlus_rho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:07:35.949003+00:00
-- url     : https://prove2.me/submissions/9770fd98-60c0-4747-98ad-869cbfd1afcb

import Mathlib
import Definitions.hex_23.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelOrthonormalFrameInDomainPeriodLinearStatement
import Definitions.hex_df.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaFunctionSpaceHeisenbergLawsStatement
import Definitions.hex_90.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HeisenbergDerivativeThetaFunctionLaws
import Definitions.hex_39.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPeriodMapHomeomorphRiemannFormDensity
import Definitions.hex_eb.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FockPolynomialVectorLaws
import Theorems.hex_8a.hex_e6.Thm_GlobalTheory_Ker_FockAlg_rho_add
import Theorems.hex_3b.hex_2a.Thm_GlobalTheory_Ker_FockAlg_rho_smul
import Theorems.hex_01.hex_d8.Thm_GlobalTheory_Ker_FockAlg_aPlus_eq
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_b1.hex_a9.Thm_GlobalTheory_Ker_HeisDeriv_dRho_laws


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
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.FockAlg
variable {D : D7} {S T : HSp D} (C : Ctx S T)
variable (τ : D.what₂.Tau) (J : Matrix (Fin T.rank) (Fin S.rank) ℂ → Matrix (Fin T.rank) (Fin S.rank) ℂ)
  (z : Matrix (Fin T.rank) (Fin S.rank) ℂ)
namespace GlobalTheory.Ker.FockAlg
theorem _root_.solution {u : WO S T} (hu : IsFinPt u) {f : WO S T → ℂ} (hf : C.IsTh f) :
    aPlus (heisO C.ψ S T) C.θ τ J z (C.rho u f) = C.rho u (aPlus (heisO C.ψ S T) C.θ τ J z f) := by
  have L := HeisDeriv.dRho_laws D S T C f hf τ
  rw [aPlus_eq, aPlus_eq, (L z).2.2.2.2.2.2.1 u hu, (L (J z)).2.2.2.2.2.2.1 u hu, rho_smul, rho_add, rho_smul]
end GlobalTheory.Ker.FockAlg
