-- Prove2me | solution 1 for GlobalTheory.Obs.Model.isOb1_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:21:13.876416+00:00
-- url     : https://prove2.me/submissions/79551200-8c03-49b9-98f2-b90be9aa4123

import Mathlib
import Definitions.hex_58.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveStructureSheafDegTwoVanish
import Definitions.hex_4b.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsOb1NeZero
import Theorems.hex_5e.hex_43.Thm_GlobalTheory_Obs_Model_sig_inj
import Theorems.hex_5a.hex_f6.Thm_GlobalTheory_Obs_Model_sig_unique
import Theorems.hex_d2.hex_7d.Thm_GlobalTheory_Obs_Model_theta_unique
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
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
open CategoryTheory AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Obs GlobalTheory.Obs.Model
variable {R R₀ : Type} [CommRing R] [CommRing R₀] {I : Ideal R} {π : R →+* R₀} {R₁ : Type} [CommRing R₁] [Algebra R₀ R₁]
variable {C C' : Type} [Category.{0} C] [Category.{0} C'] {F : C ⥤ CommAlgCat.{0} R₀} {F' : C' ⥤ CommAlgCat.{0} R₀}
namespace GlobalTheory.Obs.Model
theorem _root_.solution (L : Pre I π F) (L' : Pre I π F') (n : CoefMap (RingHom.id R₀) F F')
    (l : ∀ T : C', L.B (n.G.obj T) →ₐ[R] L'.B T) (α : Aug I π R₁) (w : Glob1 F) {c c' : CatCoh.H1 (ext R₁ F')}
    (h : L.IsOb1 L' n l α w c) (h' : L.IsOb1 L' n l α w c') : c = c' := by
  obtain ⟨θ, σ, z, hθ, hσ, rfl, hz⟩ := h
  obtain ⟨θ', σ', z', hθ', hσ', rfl, hz'⟩ := h'
  refine congrArg _ (Subtype.ext ?_)
  funext T T' a
  haveI := L'.smooth T'
  refine sub_eq_zero.1 (sig_inj α (L'.p T') (L'.semi _) (L'.surj _) (hσ T') ?_ ?_)
  · exact (map_sub _ _ _).trans (by rw [(hz T T' a).1, (hz' T T' a).1, sub_zero])
  · rw [map_sub, sig_unique α _ (L'.surj _) (hσ T') (hσ' T') (z'.1 _ _ a), (hz T T' a).2,
      (hz' T T' a).2, theta_unique (L.surj _) (hθ T T' a) (hθ' T T' a), sub_self]
end GlobalTheory.Obs.Model
