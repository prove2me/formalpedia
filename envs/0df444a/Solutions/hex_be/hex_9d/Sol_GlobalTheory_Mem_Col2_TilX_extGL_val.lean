-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TilX.extGL_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:49:42.660876+00:00
-- url     : https://prove2.me/submissions/3c18b2fc-77d2-4432-8819-7574a79e2036

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_dd.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExtMCastSuccLast

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col GlobalTheory.Mem.Col2 Matrix
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TilX
variable {A : Type} [CommRing A] {N n : ℕ} (hN : N = n + 1)
namespace GlobalTheory.Mem.Col2.TilX
theorem _root_.solution (g : GL (Fin n) A) : (extGL hN g : Matrix (Fin N) (Fin N) A) = extM hN g := rfl
end GlobalTheory.Mem.Col2.TilX
