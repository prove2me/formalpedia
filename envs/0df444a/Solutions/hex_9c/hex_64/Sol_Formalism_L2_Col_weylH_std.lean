-- Prove2me | solution 1 for Formalism.L2.Col.weylH_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T18:24:27.931899+00:00
-- url     : https://prove2.me/submissions/693595e7-7d58-4140-bfad-c57a037a5ec1

import Mathlib
import Definitions.hex_b1.hex_4b.Def_Formalism_LocalToGlobal_Columns_BrzColLatOneLattice
import Definitions.hex_31.hex_ad.Def_Formalism_LocalToGlobal_Columns_SummandSlopeOfThreeLemmas
import Theorems.hex_98.hex_78.Thm_Formalism_L2_Col_stdDelL_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLattices.TraceIntegrality
variable (K : Type) [Field K] [NumberField K] [StarRing K] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (lam : DomWeight n) : weylH K lam (colLat (1 : GL (Fin n) K)) = stdDelH K lam := by
  unfold weylH stdDelH
  rw [stdDelL_eq]
end Formalism.L2.Col
