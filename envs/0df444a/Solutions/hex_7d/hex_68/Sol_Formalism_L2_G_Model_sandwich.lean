-- Prove2me | solution 1 for Formalism.L2.G.Model.sandwich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:50:17.920848+00:00
-- url     : https://prove2.me/submissions/84916f6a-c3eb-4da1-a0e8-3268472fe956

import Definitions.hex_51.hex_0f.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SpanTopOf
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_13.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_ExistsHypothesesNonempty
import Definitions.hex_5f.hex_7b.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_Sandwich
import Theorems.hex_86.hex_86.Thm_Formalism_L2_G_Model_sandwichO
import Theorems.hex_0f.hex_56.Thm_Formalism_L2_G_Model_good_ring_of_setting
import Theorems.hex_5c.hex_cc.Thm_Formalism_L2_G_Model_ellWt_nuOf
import Theorems.hex_44.hex_78.Thm_Formalism_GradedWeylDivisibility_weylLeDual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
variable {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
  [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O}
namespace Formalism.L2.G.Model
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h : HidaSetting p n' W Qq O Kf ι σ j w) (m : ℕ) (lam : Fin (m + 1) → ℤ)
    (hlam : Antitone lam) :
    (∀ x ∈ Submodule.map (MvPolynomial.mapAlgHom (Algebra.ofId O Kf)).toLinearMap
        (dualWeyl O (m + 1) (m + 1) (nuOf lam)),
      ((p : O) ^ Formalism.MainNotions.G.Joints.wExp p m lam) • x ∈
        Submodule.map (MvPolynomial.mapAlgHom (Algebra.ofId O Kf)).toLinearMap
          (weyl O (m + 1) (m + 1) le_rfl (nuOf lam))) ∧
    Submodule.map (MvPolynomial.mapAlgHom (Algebra.ofId O Kf)).toLinearMap
        (weyl O (m + 1) (m + 1) le_rfl (nuOf lam)) ≤
      Submodule.map (MvPolynomial.mapAlgHom (Algebra.ofId O Kf)).toLinearMap
        (dualWeyl O (m + 1) (m + 1) (nuOf lam)) := by
  have hν : Antitone (nuOf lam) := fun a b hab =>
    Int.toNat_le_toNat (sub_le_sub_right (hlam hab) _)
  refine ⟨?_, ?_⟩
  · rintro x ⟨x0, hx0, rfl⟩
    have h1 := sandwichO D O (dvrSettingOfSetting h) (good_ring_of_setting h) m (nuOf lam) hν x0 hx0
    rw [ellWt_nuOf] at h1
    exact ⟨_, h1, LinearMap.map_smul _ _ _⟩
  · exact Submodule.map_mono (Formalism.GradedWeylDivisibility.weylLeDual O (m + 1) (m + 1) le_rfl (nuOf lam) hν)
end Formalism.L2.G.Model
