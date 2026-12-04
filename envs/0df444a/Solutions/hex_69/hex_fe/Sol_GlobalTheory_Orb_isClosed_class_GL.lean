-- Prove2me | solution 1 for GlobalTheory.Orb.isClosed_class_GL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:27:51.213546+00:00
-- url     : https://prove2.me/submissions/b92f0614-2768-439f-9081-3f467cb20429

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_33.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SecondCountableAndT2LocalField
import Definitions.hex_68.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeftMulMatrixTransfer
import Definitions.hex_c7.hex_06.Def_Formalism_RealPlaceAnalysis_InstMeasurableSpaceUJ
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Theorems.hex_12.hex_51.Thm_GlobalTheory_Orb_isClosed_charpoly_eq
import Theorems.hex_f5.hex_50.Thm_GlobalTheory_Orb_range_conj_GL
import Theorems.hex_d6.hex_d6.Thm_GlobalTheory_ClassParam_exists_cyclic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Matrix Polynomial GlobalTheory.AdelicU NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.ClassParam (krylov exists_cyclic)
open Formalism.UG (cT IsHerm cT_mul cT_one)
open scoped TensorProduct Topology
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {A n : Type} [CommRing A] [IsArtinianRing A] [Fintype n] [DecidableEq n]
variable [TopologicalSpace A] [IsTopologicalRing A] [T2Space A]
namespace GlobalTheory.Orb
theorem _root_.solution {g : GL n A} (hg : IsRegSS g.1) : IsClosed (range fun x : GL n A => x⁻¹ * g * x) :=
  range_conj_GL hg ▸ (isClosed_charpoly_eq _).preimage Units.continuous_val
end GlobalTheory.Orb
