-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.splitSection_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:55:59.073937+00:00
-- url     : https://prove2.me/submissions/ba2d6e07-3eb5-492d-b321-fc9ce9566661

import Mathlib
import Definitions.hex_f8.hex_e8.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ZariskiLocal
import Definitions.hex_c1.hex_57.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ZariskiSplit
import Theorems.hex_7f.hex_4f.Thm_GroundTheory_Arith_SchemeCoh_supportedIn_fibreQuot_closedFibre


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits IsLocalRing MonoidalCategory
universe u
noncomputable section
attribute [local instance] algebraOfOver
variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A] {X : Scheme.{u}}
  [X.Over (Spec (.of A))]
variable {W₁ W₂ : X.Opens} (hcov : W₁ ⊔ W₂ = ⊤)
  (hdisj : Disjoint ((W₁ ⊓ W₂ : X.Opens) : Set X) (closedFibre (A := A) X))
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (n : ℕ) :
    resF (fibreQuot A X n) (le_top : W₁ ≤ ⊤) (splitSection A hcov hdisj n) =
        resF (fibreQuot A X n) (le_top : W₁ ≤ ⊤) (fibreOne A X n) ∧
      resF (fibreQuot A X n) (le_top : W₂ ≤ ⊤) (splitSection A hcov hdisj n) = 0 :=
  (existsUnique_glue_of_supportedIn (supportedIn_fibreQuot_closedFibre n) hcov hdisj
    (resF (fibreQuot A X n) (le_top : W₁ ≤ ⊤) (fibreOne A X n)) 0).exists.choose_spec
end GroundTheory.Arith.SchemeCoh
