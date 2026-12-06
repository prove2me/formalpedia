-- Prove2me | solution 1 for GlobalTheory.FinApprox.exists_rat_approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:11:41.331224+00:00
-- url     : https://prove2.me/submissions/ba075436-5e50-4733-a7bd-2af20fc4b9f8

import Mathlib
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_HkSupSizedOfHkSup
import Definitions.hex_70.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitLinearModelNorm
import Definitions.hex_85.hex_84.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_UnramifiedCharacter
import Definitions.hex_85.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckePrimeDetection
import Definitions.hex_38.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SqrtDivMulEqSqrtMul
import Definitions.hex_91.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentApproximation_AddDense
import Definitions.hex_ee.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalApproxFinitePointVacuumLevel
import Theorems.hex_0e.hex_b4.Thm_GlobalTheory_FinApprox_exists_approx
import Theorems.hex_7c.hex_e1.Thm_GlobalTheory_AdeleBaseChange_exists_approx
import Theorems.hex_02.hex_78.Thm_GlobalTheory_AdelicApprox_exists_approx
import Theorems.hex_55.hex_3a.Thm_GlobalTheory_BaseIdeleTriv_exists_approx
import Theorems.hex_9c.hex_5c.Thm_GlobalTheory_HeckeVal_exists_approx
import Theorems.hex_24.hex_e7.Thm_GlobalTheory_HilbertRecip_exists_approx
import Theorems.hex_98.hex_bd.Thm_GlobalTheory_LocalGlobalChar_exists_approx
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_d5.hex_00.Thm_GlobalTheory_UnRep_SmallMat_exists_approx
import Theorems.hex_78.hex_86.Thm_PI_UnipApproxD_IntegersDenseFiniteAdeles_exists_approx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.L2.Pj Formalism.IndefR.Datum ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.NTheta (IsIdemAt)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory GlobalTheory.FinApprox
variable {D : D7}
namespace GlobalTheory.FinApprox
theorem _root_.solution : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T0 : Type) (A : FamIn D.what₂.LL G Pl0 T0 D.R.m)
    (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F),
    R.toLevCh.Is A.μ0 → R.IsFam → R.IsThP → ∀ (i : Fin D.R.m) (g : GA D (Wc D i)) (x : WO (Vc D i) (Wc D i)),
    x.map (infPart D) = 0 → ∃ (ℓ : Matrix (Fin (Wc D i).rank) (Fin (Vc D i).rank) D.host.E) (w : WO (Vc D i) (Wc D i)),
      w.map (infPart D) = 0 ∧ heisO R.ψ (Vc D i) (Wc D i) w (R.vacP i) = R.vacP i ∧
      x = actO (Vc D i) (Wc D i) 1 g⁻¹ (ratW (Wc D i) (Vc D i) ℓ - GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalLatticeThetaValues.realPt (Vc D i) (Wc D i) ℓ) + w := by
  intro D G _ _ Pl0 T0 A T _ R _ _ hP i g x hx
  exact exists_approx (hP.vP i A.μ0).1.2.theta g hx
end GlobalTheory.FinApprox
