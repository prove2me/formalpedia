-- Prove2me | solution 1 for GlobalTheory.Conormal.pullback_hom_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:30:52.070486+00:00
-- url     : https://prove2.me/submissions/3abe15c0-c3b9-46a9-ab10-d39f698ac244

import Mathlib
import Definitions.hex_67.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualPullback
import Definitions.hex_43.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameOfProjective
import Definitions.hex_8d.hex_62.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FinrankOfIsStandardSmoothOfRelativeDimension
import Definitions.hex_4a.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAffineOpenAndIsPushout
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_ProjSpace_resG_appLE
import Theorems.hex_5d.hex_0c.Thm_GlobalTheory_SS_Model_le_refl
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_94.hex_30.Thm_GlobalTheory_Twist_sec_ext_of_cover
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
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
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (resG_resG resG_self homOfLinear homOfLinear_app)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM sec_ext_of_cover)
open GlobalTheory.QCoh (IsFiniteQC pullbackSections appLEAlgebra)
open GlobalTheory.DualPull (adj adj_app pull_ext appLE_resG resG_appLE)
open GlobalTheory.VB
open GlobalTheory GlobalTheory.Conormal
variable {S S' S'' X X' X'' : Scheme.{0}}
variable {π : X ⟶ S} {e : S ⟶ X} {F F' : S.Modules} {U V V' : S.Opens} {W W' : X.Opens}
variable (he : e ≫ π = 𝟙 S)
variable {π' : X' ⟶ S'} {e' : S' ⟶ X'} {φ : X' ⟶ X} {f : S' ⟶ S}
variable (he' : e' ≫ π' = 𝟙 S') (w : φ ≫ π = π' ≫ f) (we : e' ≫ φ = f ≫ e)
namespace GlobalTheory.Conormal
theorem _root_.solution {F : S'.Modules}
    {α β : (Scheme.Modules.pullback f).obj (conormal e) ⟶ F}
    (H : ∀ (W : X.Opens) (a : Γ(X, W)),
      α.app _ (pullbackSections f _ (le_refl (f ⁻¹ᵁ e ⁻¹ᵁ W)) (d he le_rfl a)) =
        β.app _ (pullbackSections f _ le_rfl (d he le_rfl a))) : α = β := by
  obtain ⟨α, rfl⟩ := ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm.surjective α
  obtain ⟨β, rfl⟩ := ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm.surjective β
  refine congrArg _ (hom_ext he fun W a => ?_)
  have := (adj_app f α _ _).symm.trans ((H W a).trans (adj_app f β _ _))
  exact (resM_self (F := F) le_rfl _).symm.trans (this.trans (resM_self le_rfl _))
end GlobalTheory.Conormal
