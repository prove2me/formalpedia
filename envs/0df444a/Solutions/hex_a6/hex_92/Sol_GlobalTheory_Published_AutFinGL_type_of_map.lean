-- Prove2me | solution 1 for GlobalTheory.Published.AutFinGL.type_of_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:52:40.876895+00:00
-- url     : https://prove2.me/submissions/f17a0f27-b6e6-4ebc-a194-1ea06ed9b72c

import Mathlib
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.Published
open GlobalTheory.Published.AutFinGL
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.Published.AutFinGL
theorem _root_.solution {W : Type} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (Kinf E a) W)
    (T : W →ₗ[ℂ] Sm E a) (hT : ∀ k w, T (ρ k w) = cptRep E a k (T w)) (w : W) (g : GA E a) :
    (fun k : Kinf E a => (cptRep E a k (T w)).1 g) ∈ AutFin.coeffSpan ρ :=
  Submodule.subset_span ⟨(LinearMap.proj g).comp ((Sm E a).subtype.comp T), w,
    funext fun k => (congrFun (congrArg Subtype.val (hT k w)) g).symm⟩
end GlobalTheory.Published.AutFinGL
