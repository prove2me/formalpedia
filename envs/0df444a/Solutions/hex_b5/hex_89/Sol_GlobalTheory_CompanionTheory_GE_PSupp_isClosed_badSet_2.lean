-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.GE.PSupp.isClosed_badSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T18:46:18.486036+00:00
-- url     : https://prove2.me/submissions/abf77ca3-0efd-40a1-aba8-e98f25adff18

import Mathlib
import Definitions.hex_e1.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishing
import Definitions.hex_01.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedMissingClosedFibreEmpty
import Definitions.hex_61.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsetOfClosedFibre
import Theorems.hex_3d.hex_f3.Thm_GlobalTheory_CompanionTheory_GE_PSupp_badSet_compl_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.PSupp
namespace GlobalTheory.CompanionTheory.GE.PSupp
theorem _root_.solution {X : Scheme.{0}} {P : X.Modules} (S : Subobject P) : IsClosed (badSet S) := by
  rw [← isOpen_compl_iff, badSet_compl_eq]
  exact isOpen_biUnion fun V _ => (V : X.Opens).isOpen
end GlobalTheory.CompanionTheory.GE.PSupp
