-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.genSub_le_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:21:56.928901+00:00
-- url     : https://prove2.me/submissions/79d47531-088a-4853-acd9-aafdad430190

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_1f.hex_ab.Thm_Formalism_MainNotions_G_Joints_genSub_le
import Theorems.hex_2b.hex_57.Thm_Formalism_MainNotions_G_Joints_isoH_Z_stab
import Theorems.hex_3a.hex_bd.Thm_Formalism_MainNotions_G_Joints_isoH_mem_Z
import Theorems.hex_35.hex_84.Thm_Formalism_MainNotions_G_Joints_isoH_lowMon_Y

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
theorem _root_.solution (E : GLOps n K V) (h : GLRel E) (lam : Fin n → ℤ) (v : V) (hv : IsHWV E lam v) :
    genSub E v ≤ Submodule.span K {v} ⊔ ⨆ (mu : Fin n → ℤ) (_ : htW mu < htW lam), weightSp E mu := by
  refine le_trans (genSub_le E v (isoH_Z E v) (isoH_Z_stab E h lam v hv) (isoH_mem_Z E v)) ?_
  unfold isoH_Z
  rw [Submodule.span_le]
  rintro x ⟨u, hu, rfl⟩
  exact isoH_lowMon_Y E h lam v hv u hu v
    (Submodule.mem_sup_left (Submodule.mem_span_singleton_self v))
end Formalism.MainNotions.G.Joints
