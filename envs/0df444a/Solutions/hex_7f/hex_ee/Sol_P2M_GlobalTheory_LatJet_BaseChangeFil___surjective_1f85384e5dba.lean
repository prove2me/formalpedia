-- Prove2me | solution 1 for P2M_GlobalTheory_LatJet_BaseChangeFil___surjective_1f85384e5dba
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:04:32.518485+00:00
-- url     : https://prove2.me/submissions/2c8929d6-1847-4585-9641-b069a4b2fad4

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_18.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetMorphismIsBaseChangeStatement
import Definitions.hex_4f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieFiltrationSpannedCorrespondenceStatement
import Definitions.hex_e5.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentDividedPowersCompatibleStatement
import Definitions.hex_ff.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetFamilyPullbackFirst
import Theorems.hex_45.hex_7d.Thm_GlobalTheory_LatJet_BaseChangeFil_repr_algebraMap
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult DividedPowers GlobalTheory.LatJet
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatJet GlobalTheory.LatJet.BaseChangeFil
variable {R R' : Type} [CommRing R] [CommRing R'] {I : Type} [Fintype I] {n : ℕ}
namespace GlobalTheory.LatJet.BaseChangeFil
theorem _root_.solution (J : JetRing R I n) : Function.Surjective J.π := fun r ↦
  ⟨algebraMap R J.B r, by rw [J.π_eq, repr_algebraMap, Finsupp.single_eq_same]⟩
end GlobalTheory.LatJet.BaseChangeFil
