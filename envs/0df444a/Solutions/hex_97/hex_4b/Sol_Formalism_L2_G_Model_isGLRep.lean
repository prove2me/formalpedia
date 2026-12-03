-- Prove2me | solution 1 for Formalism.L2.G.Model.isGLRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:35:44.820873+00:00
-- url     : https://prove2.me/submissions/811d8020-a4e1-42be-9c6e-3f779a4bf25b

import Definitions.hex_ed.hex_02.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SwRowGenMonomial
import Definitions.hex_e4.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_ElementaryDivisorBasis
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_51.hex_0f.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SpanTopOf
import Theorems.hex_1a.hex_f6.Thm_Formalism_L2_G_Model_rel_EV
import Theorems.hex_51.hex_70.Thm_Formalism_L2_G_Model_rel_zero
import Theorems.hex_7a.hex_20.Thm_Formalism_L2_G_Model_rel_mul
import Theorems.hex_98.hex_e3.Thm_Formalism_L2_G_Model_rel_sub
import Theorems.hex_22.hex_7a.Thm_Formalism_L2_G_Model_rel_inj
import Theorems.hex_da.hex_37.Thm_Formalism_L2_G_Model_wt_mem
import Theorems.hex_67.hex_5a.Thm_Formalism_L2_G_Model_fin_VK
import Theorems.hex_fb.hex_66.Thm_Formalism_L2_G_Model_span_top_of
import Theorems.hex_34.hex_a8.Thm_Formalism_GradedWeylDivisibility_sSBasis
import Theorems.hex_2d.hex_fd.Thm_Formalism_L2_G_Model_sw_rel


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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
variable (K : Type) [Field K] (k : ℕ) (ν : Fin k → ℕ)
variable {K k ν}
namespace Formalism.L2.G.Model
theorem _root_.solution : IsGLRep (EV K k ν) := by
  have := fin_VK (K := K) (k := k) (ν := ν)
  refine ⟨fun a b c d => ?_, fun x => ⟨⊤, inferInstance, trivial, fun _ _ _ _ => trivial⟩, ?_⟩
  · apply rel_inj (U := DL K a b * DL K c d - DL K c d * DL K a b)
    · exact rel_sub (rel_mul (rel_EV a b) (rel_EV c d)) (rel_mul (rel_EV c d) (rel_EV a b))
    · rw [sw_rel]
      refine rel_sub ?_ ?_ <;> split_ifs <;> first | exact rel_EV _ _ | exact rel_zero
  · obtain ⟨b, hb, -⟩ := sSBasis K k k ν
    have hm : ∀ i, b i ∈ dualWeyl K k k ν := fun i => by
      rw [← hb.2.1]; exact Submodule.subset_span ⟨i, rfl⟩
    rw [eq_top_iff, ← span_top_of (fun i => (⟨b i, hm i⟩ : VK K k ν)) hb.2.1, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.mem_iSup_of_mem _ (wt_mem _ (rowWt i.1) (hb.2.2 i))
end Formalism.L2.G.Model
