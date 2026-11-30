-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.stab_wt_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:55:47.136748+00:00
-- url     : https://prove2.me/submissions/431e3531-8602-487f-9792-8fb79fa80f94

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_5a.hex_a0.Thm_Formalism_MainNotions_G_Joints_wt_comp_mem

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
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (E : GLOps n K V) [CharZero K] (hwt : (⨆ mu : Fin n → ℤ, weightSp E mu) = ⊤)
    (W : Submodule K V) (hW : ∀ a, ∀ x ∈ W, E a a x ∈ W) (x : V) (hx : x ∈ W) :
    ∃ (T : Finset (Fin n → ℤ)) (f : (Fin n → ℤ) → V), (∀ mu ∈ T, f mu ∈ weightSp E mu ∧ f mu ∈ W) ∧
      x = ∑ mu ∈ T, f mu := by
  have hx' : x ∈ ⨆ mu : Fin n → ℤ, weightSp E mu := by rw [hwt]; trivial
  obtain ⟨f, hf, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hx'
  have hsum' : ∑ mu ∈ f.support, f mu = x := hsum
  refine ⟨f.support, f, fun mu hmu => ⟨hf mu, ?_⟩, hsum'.symm⟩
  exact wt_comp_mem E W hW f.support f (fun k _ => hf k) (by rw [hsum']; exact hx) mu hmu
end Formalism.MainNotions.G.Joints
