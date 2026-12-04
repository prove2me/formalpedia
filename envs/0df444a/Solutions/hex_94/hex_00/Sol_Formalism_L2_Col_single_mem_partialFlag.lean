-- Prove2me | solution 1 for Formalism.L2.Col.single_mem_partialFlag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:36:12.171647+00:00
-- url     : https://prove2.me/submissions/59d749bd-2f52-4b5e-85ea-59bb3bc4ae49

import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_a4.hex_cc.Def_Formalism_LocalToGlobal_Columns_BlockTriangularMulVecMemPartialFlag
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {k : Type} [CommRing k]
namespace Formalism.L2.Col
theorem _root_.solution {n c i : ℕ} (s : Fin (n + c)) (hs : s.1 < n + i) : (Pi.single s (1 : k) : Fin (n + c) → k) ∈ Loc.Ufl k n c i := by
  intro l hl
  have hl' : ¬ l.1 < n + i := hl
  rw [Pi.single_eq_of_ne (fun h => hl' (by rw [h]; exact hs))]
end Formalism.L2.Col
