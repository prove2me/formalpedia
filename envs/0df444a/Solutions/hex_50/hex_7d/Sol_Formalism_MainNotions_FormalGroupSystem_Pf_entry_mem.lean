-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.entry_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:05:23.067962+00:00
-- url     : https://prove2.me/submissions/859c1ae4-8d0d-403a-8ae9-2dcc96177ee9

import Definitions.hex_d7.hex_7e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_InLatCSmulC
import Definitions.hex_fa.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_KernelSumOfClassData
import Theorems.hex_62.hex_9c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_mem_Int_iff
import Theorems.hex_94.hex_88.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_map_smulK
import Theorems.hex_cb.hex_b1.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_kernel_sum_of_class_data
import Theorems.hex_ee.hex_fd.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_descent
import Theorems.hex_65.hex_b3.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_inLatC_smulC
import Theorems.hex_e9.hex_45.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_inLatC_sum
import Theorems.hex_54.hex_ec.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_wt_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable {X}
variable (X)
variable {X}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (D : Formalism.BasicNotions.D7) (Y : Pend X) (hA : admitted D X Y) {j : ℕ} (hj : j < X.mm) (i0 : X.Pl → ℕ) (g : ℝ)
    (hi0 : ∀ v, i0 v ≤ X.G.P.r) (hE : EntB X Y j i0 g) (G : X.Fm j) (hG : G ∈ X.Int j) (c' : X.Lv.comp (j + 1))
    (L' L'' : (X.Pj (j + 1)).Tup) (hL' : (X.Pj (j + 1)).IsLatTup L') (hrel : ERel X (j + 1) i0 L'' L') :
    (∏ v : X.Pl, pN X (j + 1) i0 v) • X.Kz j G c' L'' ∈
      scale (X.vsc (g - X.dG j)) ((X.Pj (j + 1)).HtupW L') := by
  obtain ⟨_, _, _, _, _, _, h4, _, _, _, h7, _, _⟩ := hA
  apply descent Y
  have hL'' : (X.Pj (j + 1)).IsLatTup L'' := fun v' =>
    (hrel v').elim (fun h => h.2 ▸ hL' v') (fun h => h.2.1)
  obtain ⟨cK, hcK, Cl, Yb, iC, iY, wt, La, hlat, hwt, h4'⟩ := kernel_sum_of_class_data D Y h4 hj
  have e := h4' G (Submodule.subset_span hG) c' L'' hL''
  rw [map_smulK, e, Finset.smul_sum]
  apply inLatC_sum
  intro x _
  rw [smul_comm]
  have hb : (((wt x : Y.Kc))⁻¹ * cK) * (p : Y.Kc) ^ ((X.dG j : ℕ) : ℤ) ∈ Y.Oc := by
    have := Y.Oc.mul_mem (wt_inv Y (wt x) (X.dG j) (hwt x).1 (hwt x).2) hcK
    convert this using 1
    ring
  have hy : Y.inLatC (j + 1) g L' ((∏ v : X.Pl, pN X (j + 1) i0 v) •
      ∑ y : Yb, Y.ker j (La x y) (c', L'') (G (La x y).1 (La x y).2)) := by
    rw [Finset.smul_sum]
    apply inLatC_sum
    intro y _
    have hLaL := hlat x y
    obtain ⟨φ, hφ⟩ := h7 j hj (La x y) c' L' L'' i0 hLaL hL' hi0 hrel
    have h7' := hφ (X.ThZA Y.Kc j (Y.ThA j (La x y) (c', L'') φ)) g
      (fun I n => hE (La x y) (c', L'') hLaL hL'' φ I n)
      (G (La x y).1 (La x y).2) (((mem_Int_iff X j G).mp hG).1 (La x y).1 (La x y).2 hLaL)
    rw [← Y.ThF_frm] at h7'
    exact h7'
  have := inLatC_smulC Y _ _ hb hy
  rw [Int.cast_natCast] at this
  exact this
end Formalism.MainNotions.FormalGroupSystem.Pf
