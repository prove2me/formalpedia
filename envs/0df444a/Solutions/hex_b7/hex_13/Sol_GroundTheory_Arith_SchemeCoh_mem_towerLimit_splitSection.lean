-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.mem_towerLimit_splitSection
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:37:51.445665+00:00
-- url     : https://prove2.me/submissions/915c8600-0dc4-4fbb-88c7-56c640c423b4

import Mathlib
import Definitions.hex_f8.hex_e8.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ZariskiLocal
import Definitions.hex_c1.hex_57.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ZariskiSplit
import Theorems.hex_f3.hex_a2.Thm_GroundTheory_Arith_SchemeCoh_quotPowMap_splitSection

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
theorem _root_.solution :
    (fun n => (Sheaf.H.equiv₀ (modulesAb (fibreQuot A X n)) isTerminalTop).symm
      (splitSection A hcov hdisj n)) ∈ towerLimit (fibreTower A X) := by
  intro n
  change Sheaf.H.map.{u} (modulesAbMap (quotPowMap (maximalIdeal A) (𝟙_ X.Modules) n)) 0
    ((Sheaf.H.equiv₀ _ isTerminalTop).symm (splitSection A hcov hdisj (n + 1))) = _
  exact (Sheaf.H.equiv₀_symm_naturality isTerminalTop _ _).trans
    (congrArg _ (quotPowMap_splitSection hcov hdisj n))
end GroundTheory.Arith.SchemeCoh
