-- Prove2me | solution 1 for GlobalTheory.T.exists_linear_endomorphism_of_conjugate_adjoint_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:01:36.555506+00:00
-- url     : https://prove2.me/submissions/1bb65be6-7c9c-4540-8a36-38e2d23bc427

import Mathlib
import Definitions.hex_fc.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearEndomorphismOfConjugateAdjointForm
import Mathlib
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_ce.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearEndomorphismOfConjugateAdjointFormStatement
import Theorems.hex_6e.hex_53.Thm_GlobalTheory_GramAdj_exists_endo_of_adjoint


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory GlobalTheory.CM GlobalTheory.FlatCM
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (β : D.La → D.La → ℤ), (∀ x y z, β (x + y) z = β x z + β y z) → (∀ x y z, β x (y + z) = β x y + β x z) → (∀ (s : 𝓞 E) x y, β (s • x) y = β x (H.bar s • y)) → ∃ γ : D.La →+ D.La, (∀ (s : 𝓞 E) x, γ (s • x) = s • γ x) ∧ ∀ x y, β x y = D.EF (γ x) y := by
  first | exact @GlobalTheory.GramAdj.exists_endo_of_adjoint | exact GlobalTheory.GramAdj.exists_endo_of_adjoint | (intros; apply GlobalTheory.GramAdj.exists_endo_of_adjoint <;> assumption)
end _root_.GlobalTheory.T
