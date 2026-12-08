-- Prove2me | solution 3 for Formalism.HermitianLatticesTheory.unimodUnramUnique_mem_J
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:56:48.003552+00:00
-- url     : https://prove2.me/submissions/23f1a772-5f49-4763-b51b-172cd525481e

import Mathlib
import Definitions.hex_ae.hex_94.Def_Formalism_HermitianLattices_StatementJac
import Definitions.hex_de.hex_9f.Def_Formalism_HermitianLattices_HermitianLatticesProofs_UnimodUnramUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.HermitianLatticesTheory
open Polynomial IsLocalRing Matrix
variable {R : Type} [CommRing R] [StarRing R] {R₀ : Subring R}
theorem solution [IsLocalRing R₀] (hR₀ : ∀ x, x ∈ R₀ ↔ star x = x) (r : R) :
    r ∈ unimodUnramUnique_J hR₀ ↔ ∀ c : R, ¬ IsUnit (c * r + star (c * r)) := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold IsUnit; try unfold star; first | tauto | simp_all | grind | aesop)
