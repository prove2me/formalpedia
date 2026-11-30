-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.wt_in_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:57:12.931136+00:00
-- url     : https://prove2.me/submissions/04bec5b6-d04f-4924-8414-7e1ed98e34a8

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_49.hex_e6.Thm_Formalism_MainNotions_G_Joints_weightSp_indep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (E : GLOps n K V)
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution [CharZero K] (lam nu : Fin n → ℤ) (w x : V) (hw : w ∈ weightSp E lam) (hx : x ∈ weightSp E nu)
    (hx0 : x ≠ 0) (hne : nu ≠ lam)
    (hmem : x ∈ Submodule.span K {w} ⊔ ⨆ (mu : Fin n → ℤ) (_ : htW mu < htW lam), weightSp E mu) :
    htW nu < htW lam := by
  by_contra hge
  have hle : Submodule.span K {w} ⊔ ⨆ (mu : Fin n → ℤ) (_ : htW mu < htW lam), weightSp E mu ≤
      ⨆ (mu : Fin n → ℤ) (_ : mu ≠ nu), weightSp E mu := by
    refine sup_le ?_ (iSup_le fun mu => iSup_le fun hmu => ?_)
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.mem_iSup_of_mem lam (Submodule.mem_iSup_of_mem (Ne.symm hne) hw)
    · exact le_iSup_of_le mu (le_iSup_of_le (fun h : mu = nu => hge (h ▸ hmu)) le_rfl)
  have hd := (weightSp_indep E) nu
  exact hx0 ((Submodule.mem_bot K).1 (hd.le_bot ⟨hx, hle hmem⟩))
end Formalism.MainNotions.G.Joints
