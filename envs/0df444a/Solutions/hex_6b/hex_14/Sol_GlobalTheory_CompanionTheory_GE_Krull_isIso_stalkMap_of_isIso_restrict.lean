-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.Krull.isIso_stalkMap_of_isIso_restrict
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-04T21:26:07.934922+00:00
-- url     : https://prove2.me/submissions/ce574c06-ca61-40c2-aa27-180b362dd58a

import Mathlib
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_aa.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProperBirationalPrimeCriterion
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Krull
theorem solution {Y Z : Scheme.{0}} (ψ : Z ⟶ Y) (W : Y.Opens)
    (h : IsIso (ψ ∣_ W)) (z : Z) (hz : z ∈ ψ ⁻¹ᵁ W) : IsIso (ψ.stalkMap z) := by
  have : IsOpenImmersion (ψ ∣_ W) := inferInstance
  have key : ∀ x, IsIso ((ψ ∣_ W).stalkMap x) := fun x => inferInstance
  have := key ⟨z, hz⟩
  exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff (morphismRestrictStalkMap ψ W ⟨z, hz⟩)).mp this
