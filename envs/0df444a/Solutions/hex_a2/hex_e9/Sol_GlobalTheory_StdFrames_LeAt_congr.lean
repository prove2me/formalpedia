-- Prove2me | solution 1 for GlobalTheory.StdFrames.LeAt.congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:09:11.002602+00:00
-- url     : https://prove2.me/submissions/cd143c75-aef6-4c36-b543-5ebeb0fe256e

import Mathlib
import Definitions.hex_22.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ChainMatrices
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_b5.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSelfDualAdelicFrameLevelOne
import Definitions.hex_d6.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitaryOfOrderDvd
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_2a.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RightInvariantOfFiniteCovolume
import Definitions.hex_33.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseFrameIntegralGramMatrix
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
open scoped TensorProduct
open GlobalTheory GlobalTheory.StdFrames
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.ChainMatrices GlobalTheory.IdemSupport Formalism.IndefR.Datum Formalism.L2.NTheta
variable {D : D7}
namespace GlobalTheory.StdFrames
namespace LeAt
theorem _root_.solution {Q : Pl D.host.E} {n : ℕ} {b a b' a' : GL (Fin n) (Ef D)} (h : LeAt Q b a)
    (hb : loc Q b' = loc Q b) (ha : loc Q a' = loc Q a) : LeAt Q b' a' := by
  intro i j
  have : loc Q (a'⁻¹ * b') = loc Q (a⁻¹ * b) := by rw [map_mul, map_mul, map_inv, map_inv, ha, hb]
  have h2 : cpt Q ((a'⁻¹ * b').val i j) = cpt Q ((a⁻¹ * b).val i j) := congrArg (fun g => g.val i j) this
  rw [h2]
  exact h i j
end LeAt
end GlobalTheory.StdFrames
