-- Prove2me | solution 1 for Formalism.L2.Col.centralIdempotent_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T18:22:42.179159+00:00
-- url     : https://prove2.me/submissions/45d080e6-a844-4aab-8ce1-4258fc374757

import Mathlib
import Definitions.hex_ba.hex_1d.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceCoordsX
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
import Definitions.hex_26.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PDetAll
import Definitions.hex_45.hex_cc.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceNonzeroXOfRegular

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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {K : Type} [Field K] {A : Type} [Group A] {M : Type} [Group M] [Fintype M]
open Classical
namespace Formalism.L2.Col
theorem _root_.solution (j : M →* A) (ε : M →* Kˣ) (u : A) :
    (v0eZ j ε).coeff u = ∑ ζ : M, if j ζ = u then (Fintype.card M : K)⁻¹ * (((ε ζ)⁻¹ : Kˣ) : K) else 0 := by
  classical
  rw [v0eZ, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun ζ _ => ?_
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
end Formalism.L2.Col
