-- Prove2me | solution 1 for GlobalTheory.T.dualNumberGraphFiltration_exists_isCompl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T04:03:41.235485+00:00
-- url     : https://prove2.me/submissions/aa158161-60fb-4b4c-9ce0-0dab3a7ebbf4

import Mathlib
import Definitions.hex_25.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberGraphFiltrationExistsIsCompl
import Mathlib
import Definitions.hex_89.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoords
import Definitions.hex_4b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CanonicalOfAbelianDeRham_c9016fb181591eb4
import Definitions.hex_af.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberGraphFiltrationExistsIsComplStatement
import Theorems.hex_63.hex_43.Thm_GlobalTheory_HTRealise_graphFil_exists_isCompl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] (A₀ : Over (Sp k)) [GrpObj A₀], IsAbelianScheme A₀ → ∀ f : HdR A₀ →ₗ[k] HdR A₀, ∃ M : Submodule (DualNumber k) (Crys (epsDP k) (GlobalTheory.DeRham.epsRed k) A₀), IsCompl (GlobalTheory.HTRealise.graphFil A₀ f) M := by
  first | exact @GlobalTheory.HTRealise.graphFil_exists_isCompl | exact GlobalTheory.HTRealise.graphFil_exists_isCompl | (intros; apply GlobalTheory.HTRealise.graphFil_exists_isCompl <;> assumption)
end _root_.GlobalTheory.T
