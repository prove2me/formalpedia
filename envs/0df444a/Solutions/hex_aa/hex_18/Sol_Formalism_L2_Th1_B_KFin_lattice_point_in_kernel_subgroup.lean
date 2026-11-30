-- Prove2me | solution 1 for Formalism.L2.Th1.B.KFin.lattice_point_in_kernel_subgroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:23:59.730448+00:00
-- url     : https://prove2.me/submissions/43205755-0a63-43dd-9d73-a46ca107df14

import Definitions.hex_56.hex_6d.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalJ
import Definitions.hex_9a.hex_d1.Def_Formalism_EllipticTorsion_FormalGroupPointsNoTorsion
import Definitions.hex_42.hex_3d.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_Th0FromPhPrime
import Definitions.hex_d9.hex_de.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_GoodModelLattice
import Definitions.hex_80.hex_92.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementK
import Definitions.hex_e5.hex_4e.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_LatticePointInKernelSubgroup
import Theorems.hex_3b.hex_5a.Thm_Formalism_L2_Th1_E_ptWZero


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
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.KFin
open Formalism.InvariantFactorPaths.G7 (Simeq)
open Formalism.ELL (InFormalGroupPoints)
open Formalism.L2.Th1.F (MulStable IsKerReps)
open Formalism.L2.Th1.E (Unif ptW inW px py IntCurve OneUnit GaussOne)
variable {L : PeriodPair} {ι : ℂ ≃+* ℂ_[2]} {W : WeierstrassCurve ℂ_[2]}
namespace Formalism.L2.Th1.B.KFin
theorem _root_.solution (hU : Unif 2 L ι W) (t : ℂ) (ht : t ∈ L.lattice) : InFormalGroupPoints (ptW 2 L ι W t) := by
  rw [(Formalism.L2.Th1.E.ptWZero 2 L ι W hU t).2 ht]
  trivial
end Formalism.L2.Th1.B.KFin
