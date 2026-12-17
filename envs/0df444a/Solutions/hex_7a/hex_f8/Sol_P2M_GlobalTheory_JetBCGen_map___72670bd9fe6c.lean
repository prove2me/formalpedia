-- Prove2me | solution 1 for P2M_GlobalTheory_JetBCGen_map___72670bd9fe6c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:02:41.782355+00:00
-- url     : https://prove2.me/submissions/c4d41ecd-22b4-4b28-b4c7-d450e17fcda5

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_18.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetMorphismIsBaseChangeStatement
import Definitions.hex_4f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieFiltrationSpannedCorrespondenceStatement
import Definitions.hex_41.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieImageCorrespondenceStatement
import Definitions.hex_52.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetFamilyPullbackSecond
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult DividedPowers GlobalTheory.LatJet
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.JetBCGen
variable {R R' : Type} [CommRing R] [CommRing R'] {I : Type} [Fintype I] {n : ℕ}
variable (σ : R →+* R') (J : JetRing R I n) (J' : JetRing R' I n) (τ : J.B →+* J'.B)
  (hτ : ∀ x ν, J'.b.repr (τ x) ν = σ (J.b.repr x ν))
include hτ
namespace GlobalTheory.JetBCGen
theorem _root_.solution (x : J.B) : J'.π (τ x) = σ (J.π x) := by rw [J'.π_eq, J.π_eq, hτ]
end GlobalTheory.JetBCGen
