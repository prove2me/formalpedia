-- Prove2me | solution 1 for GlobalTheory.SymFrame.HasGen.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:57:15.747249+00:00
-- url     : https://prove2.me/submissions/13a7de36-a027-4fce-9f21-d47396f94ca6

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_66.hex_78.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FamEqOfCoefEq
import Definitions.hex_a6.hex_18.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SvalOfIsTwistPull
import Definitions.hex_09.hex_88.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpBijFAndExpandsFLin
import Definitions.hex_68.hex_46.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsNsmulAndNeg
import Definitions.hex_5f.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpansionPullbackSectionEndomorphismStatement
import Definitions.hex_de.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFamOfReps
import Definitions.hex_2d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FrameSqEqOfSymmetricThetaElement
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_50.hex_dd.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_unique__84c95b4ccdb0
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.SymFrame
variable {S : Scheme.{0}} {B : Over S} (L : LB B.left) (Y : Over S)
variable {L Y}
namespace GlobalTheory.SymFrame
namespace HasGen
theorem _root_.solution (hL : L.IsLB) {fm fm' f f'} (a : HasGen L Y fm f) (b : HasGen L Y fm' f')
    (hF : ∀ (U : Type) [CommGroup U] (h : (Y.left ⟶ B.left) → U), fm U h = fm' U h)
    (hY : Function.Surjective Y.hom.appTop.hom) (e : 𝟙_ (Over S) ⟶ Y)
    (he : ∀ z J, Good L z J → f _ e z J = f' _ e z J) (T : Over S) (ρ : T ⟶ Y) (z : T.left) (J) (hJ : Good L z J) :
    f T ρ z J = f' T ρ z J := by
  obtain ⟨K, _, φ, ε, t, ht, p, v⟩ := a
  obtain ⟨K', _, φ', ε', t', ht', p', v'⟩ := b
  exact (v T ρ z J hJ).symm.trans ((gen_unique' hL (fun U _ h => (p' U h).trans ((hF U h).symm.trans (p U h).symm))
    Y.hom e.left (Over.w e) hY ht ht' (fun y I hI => (v _ e y I hI).trans ((he y I hI).trans (v' _ e y I hI).symm))
    _ ρ.left z J hJ).trans (v' T ρ z J hJ))
end HasGen
end GlobalTheory.SymFrame
