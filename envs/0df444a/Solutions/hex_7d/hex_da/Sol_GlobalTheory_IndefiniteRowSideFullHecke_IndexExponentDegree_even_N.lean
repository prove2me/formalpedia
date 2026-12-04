-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree.even_N
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:51:09.745836+00:00
-- url     : https://prove2.me/submissions/5db33564-c55a-4e88-930e-a4ac3ae4b124

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_07.hex_c5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_IndexExponentDegree
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
namespace GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree
theorem _root_.solution (R : Ranks) (j : ℕ) : Even (R.N j) :=
  R.k_even.add ((R.t_odd.add_one).mul_left j)
end GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree
