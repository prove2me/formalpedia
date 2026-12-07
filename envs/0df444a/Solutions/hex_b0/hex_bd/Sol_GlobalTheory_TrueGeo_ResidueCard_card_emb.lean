-- Prove2me | solution 1 for GlobalTheory.TrueGeo.ResidueCard.card_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T18:45:33.892057+00:00
-- url     : https://prove2.me/submissions/53b9340d-0e0c-4feb-8717-17a895231148

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_33.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointGeometricFibresFinite
import Definitions.hex_1f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEmbeddingsCard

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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.ResidueCard
namespace GlobalTheory.TrueGeo.ResidueCard
theorem _root_.solution (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [Module.Finite F L] :
    Nat.card (L →+* ℂ) = Module.finrank ℚ F * Nat.card (L →ₐ[F] AlgebraicClosure F) := by
  haveI : NumberField L := NumberField.of_module_finite F L
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, AlgHom.card, NumberField.Embeddings.card,
    Module.finrank_mul_finrank]
end GlobalTheory.TrueGeo.ResidueCard
