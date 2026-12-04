-- Prove2me | solution 1 for GlobalTheory.TwistSpanExample.exists_degPre_ell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:05:37.882707+00:00
-- url     : https://prove2.me/submissions/6c98db1d-4d29-462a-a8b8-5adc6a269126

import Mathlib
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_93.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistedPrincipalPolarisationSectionsBaseChange
import Definitions.hex_9e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HasTrivialKernelIff
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_5c.hex_ea.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ExistsSecNeZero
import Theorems.hex_af.hex_bf.Thm_GlobalTheory_TwistCompare_exists_degPre


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory GlobalTheory.TwistSpanExample
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R] (D : DegPre R) {k : ℕ}
namespace GlobalTheory.TwistSpanExample
theorem _root_.solution (W : _root_.WeierstrassCurve R) [W.IsElliptic]
    (c : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ (GlobalTheory.WeierstrassCurve.ellPolAV W).A) :
    ∃ (D : DegPre R) (α : D.X) (e : D.P = GlobalTheory.WeierstrassCurve.ellPolAV W), D.P.g = 1 ∧ e ▸ D.c α = c := by
  obtain ⟨D, α, e, h⟩ := GlobalTheory.TwistCompare.exists_degPre (GlobalTheory.WeierstrassCurve.ellPolAV W) c
  exact ⟨D, α, e, by rw [e]; rfl, h⟩
end GlobalTheory.TwistSpanExample
