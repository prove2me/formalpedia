-- Prove2me | solution 1 for GlobalTheory.existsUnique_lift_finitePart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:38:17.011605+00:00
-- url     : https://prove2.me/submissions/89d3e4f0-8d79-43ad-b677-fd684049fd60

import Mathlib
import Definitions.hex_e8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteAlgebrasOverHenselianAndComplete
import Definitions.hex_64.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsGrpObjOfFlatClosed
import Definitions.hex_c2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinitePartLePreimageOfClosedFibreSubset
import Theorems.hex_e0.hex_5e.Thm_P2M_GlobalTheory_finitePartLift___cd2ab59ffeba
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [reassoc (attr := simp)] GlobalTheory.finitePartLift_ι

set_option autoImplicit false
noncomputable section
open GlobalTheory
open IsLocalRing TensorProduct CategoryTheory Limits AlgebraicGeometry
universe u
variable {R : CommRingCat.{u}} [HenselianLocalRing R] {X Y Z : Scheme.{u}}
namespace GlobalTheory
theorem _root_.solution (f : X ⟶ Spec R) [LocallyOfFiniteType f]
    [LocallyQuasiFinite f] (g : Y ⟶ Spec R) [IsFinite g] (h : Y ⟶ X) (w : h ≫ f = g) :
    ∃! l : Y ⟶ finitePart f, l ≫ (finitePart f).ι = h := by
  subst w
  exact ⟨finitePartLift f h, finitePartLift_ι f h, fun l hl ↦ by
    rw [← cancel_mono (finitePart f).ι, hl, finitePartLift_ι]⟩
end GlobalTheory
