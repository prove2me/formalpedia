-- Prove2me | solution 1 for GlobalTheory.CoordSep.eq_and_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:38:46.364424+00:00
-- url     : https://prove2.me/submissions/6b3f916f-9843-43b4-9355-6ca26d24fcdc

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_56.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfMemChart
import Definitions.hex_90.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocGenOfTrivial
import Definitions.hex_b7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecMInvariantEqBotOrUnivAtGeometricPoint
import Definitions.hex_7e.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSecValueIsUnit
import Definitions.hex_8f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfAssociated
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTheoremAndSectionsFiniteGrowthAbelianVariety
import Definitions.hex_a8.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaCoordinatesExistUniqueSeparatePoints
import Theorems.hex_9d.hex_b4.Thm_GlobalTheory_CoordSep_IsThetaFam_span_eq_top
import Theorems.hex_68.hex_20.Thm_GlobalTheory_CoordSep_eq_of_span
import Theorems.hex_c1.hex_06.Thm_GlobalTheory_CoordSep_ne_zero_of_span
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
open GlobalTheory GlobalTheory.CoordSep
open GlobalTheory.ThetaCoord GlobalTheory.CommPairing GlobalTheory.GlobalLift GlobalTheory.VVRank
variable {S : Scheme.{0}} (P : PolAV S) {T : Over S}
variable {P}
variable (hLaw : Laws) {K : Type} [Field K] [IsAlgClosed K] [IsLocallyNoetherian S] (s : Sp K ⟶ S)
include hLaw
namespace GlobalTheory.CoordSep
theorem _root_.solution {k : ℕ} (hk : 3 ≤ k) (hK : (k : K) ≠ 0) {a : ℤ} (ha : a = (k ^ 2 : ℕ)) {I : Type}
    {x : I → (Over.mk s ⟶ P.A)} (hx : ∀ y : Over.mk s ⟶ P.A, y ^ k ^ 2 = 1 → ∃ i, x i = y)
    {t : I → LB.Sec (LPow P.A P.L a (Over.mk s))} (H : IsThetaFam P k a x t)
    {z z' : Over.mk s ⟶ P.A} {τ : Frame P.L a z} {τ' : Frame P.L a z'} (hτ : τ.IsGen) (hτ' : τ'.IsGen)
    {v : I → Γ((Over.mk s).left, ⊤)} (hv : ∀ i, IsValueAt P.A P.L a (t i) z τ (v i))
    (hv' : ∀ i, IsValueAt P.A P.L a (t i) z' τ' (v i)) : z = z' ∧ ¬ ∀ i, v i = 0 := by
  subst ha
  have h4 : 4 ≤ k ^ 2 := by nlinarith
  have hs := H.span_eq_top hLaw s (by omega) h4 (by rw [Nat.cast_pow]; exact pow_ne_zero _ hK) hx
  exact ⟨eq_of_span hLaw s (by omega) hs hτ hτ' hv hv', ne_zero_of_span hLaw s (by omega) hs hv⟩
end GlobalTheory.CoordSep
