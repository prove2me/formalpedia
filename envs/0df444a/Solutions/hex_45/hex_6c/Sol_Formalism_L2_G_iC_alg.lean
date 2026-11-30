-- Prove2me | solution 1 for Formalism.L2.G.iC_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:43:00.848044+00:00
-- url     : https://prove2.me/submissions/61ebdf0b-1a15-4811-8b8f-7cccde3a242a

import Definitions.hex_70.hex_93.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_IntermediateMapWittQuadratic
import Definitions.hex_51.hex_47.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_ICIntCp
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.MainNotions.FormalGroupSystem
variable {p : ℕ} [hp : Fact p.Prime] {C : Type} [NormedField C] [IsUltrametricDist C] [IsAlgClosed C]
  (f : K0 p →+* C)
namespace Formalism.L2.G
theorem _root_.solution (y : K0 p) : iC f (algebraMap (K0 p) (Kc p) y) = f y := by
  let : Algebra (K0 p) C := f.toAlgebra
  exact (IsAlgClosed.lift : Kc p →ₐ[K0 p] C).commutes y
end Formalism.L2.G
