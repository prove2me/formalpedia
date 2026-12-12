-- Prove2me | solution 1 for GlobalTheory.FibreRing.tensorIntEquiv_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T12:25:19.634623+00:00
-- url     : https://prove2.me/submissions/3586a9b9-78c6-434b-bbc0-d848472d412f

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_3e.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FlatBCSec
import Definitions.hex_83.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalFibresCharUnit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FibreRing
variable (R A K : Type) [CommRing R] [CommRing A] [CommRing K] [Algebra R A] [Algebra R K]
  (hR : ∀ f g : R →+* A ⊗[ℤ] K, f = g)
namespace GlobalTheory.FibreRing
theorem _root_.solution (a : A) (k : K) : tensorIntEquiv R A K hR (a ⊗ₜ[ℤ] k) = a ⊗ₜ[R] k := toR_tmul R A K a k
end GlobalTheory.FibreRing
