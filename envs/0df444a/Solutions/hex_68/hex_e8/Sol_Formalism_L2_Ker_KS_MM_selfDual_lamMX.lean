-- Prove2me | solution 1 for Formalism.L2.Ker.KS.MM.selfDual_lamMX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:40:03.167067+00:00
-- url     : https://prove2.me/submissions/074bfe93-3043-47ff-b1fc-2bc834d4b14e

import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_04.hex_89.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_StdOK
import Definitions.hex_1e.hex_b5.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated
import Definitions.hex_e1.hex_98.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_SelfDualFourfoldCurveIdealLattice
import Theorems.hex_9b.hex_2c.Thm_Formalism_L2_Ker_KS_MM_selfDual_lamM
import Theorems.hex_ec.hex_36.Thm_Formalism_L2_Ker_KS_MM_lamMX_eq
import Theorems.hex_b5.hex_aa.Thm_Formalism_L2_Ker_KS_MM_isom_rx
import Theorems.hex_c3.hex_0e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_selfDual_img
import Theorems.hex_6f.hex_57.Thm_Formalism_L2_Th1_H_Cay_selfDual_img
import Theorems.hex_0c.hex_ae.Thm_Formalism_L2_Th1_H_CmData_selfDual_img
import Theorems.hex_4c.hex_eb.Thm_PI_UnitaryGroupMassFormula_UnimodLocStd_selfDual_img


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.KS Formalism.L2.Ker.KS.MM
open Formalism.MainNotions Formalism.L2.Col Formalism.L2.Th1.H Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open Formalism.L2.Th1.F (cmTheta)
open Formalism.L2.Th1.GD (LocNorm)
variable {D : D7} {X : Fields} (s : Seam D X) {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ)
namespace Formalism.L2.Ker.KS.MM
theorem _root_.solution (hcc : TaylorLogMetric.IsCurveIdeal D cc) (hδ : TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ) :
    IsSelfDual (matH (hOne B.L X.Tau)) (lamMX s B) := by
  rw [lamMX_eq]
  exact CmData.selfDual_img _ _ (rx s.iT) (isom_rx s B) _ (selfDual_lamM B hcc hδ)
end Formalism.L2.Ker.KS.MM
