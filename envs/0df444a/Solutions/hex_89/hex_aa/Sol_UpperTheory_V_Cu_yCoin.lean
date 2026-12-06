-- Prove2me | solution 1 for UpperTheory.V.Cu.yCoin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:52:08.964026+00:00
-- url     : https://prove2.me/submissions/03d6c7a8-38f4-44e8-97d3-0627dc9ed84b

import Definitions.hex_5a.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_PromodularityCaseThree
import Definitions.hex_77.hex_42.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_PYCoin
import Theorems.hex_a6.hex_d1.Thm_UpperTheory_V_Cu_YCoincidenceMatrices_psi_mul
import Theorems.hex_7c.hex_e5.Thm_UpperTheory_V_Cu_YCoincidenceMatrices_key
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
open UpperTheory.V.Cu.YCoincidenceMatrices
namespace UpperTheory.V.Cu
theorem _root_.solution : YCoin := by
  intro O Γ _ _ Φ K _ a P hP hS v hv
  have hν : ∀ s, a (Φ.ν s : O) ≠ 0 := fun s => ((Φ.ν s).isUnit.map a).ne_zero
  have hpt : ∀ s ∈ Φ.Gv v, P.ψ v 0 s * P.ψ v 3 s = a (Φ.ν s) ∧ P.ψ v 1 s * P.ψ v 2 s = a (Φ.ν s) ∧
      (P.ψ v 1 s - P.ψ v 0 s) * (P.ψ v 1 s - P.ψ v 3 s) = 0 := fun s hs =>
    key (P.r s) (P.n v) _ (hν s) (hP.mult s) (hS s) (hP.low v) (hP.flag v s hs) hv
  have hm : ∀ s ∈ Φ.Gv v, ∀ t ∈ Φ.Gv v, ∀ i, P.ψ v i (s * t) = P.ψ v i s * P.ψ v i t := fun s hs t ht i =>
    psi_mul P v (hP.low v) s t (hP.flag v s hs) (hP.flag v t ht) i
  by_contra hc
  rw [not_or] at hc
  obtain ⟨h1, h2⟩ := hc
  push_neg at h1 h2
  obtain ⟨x, hx, hx'⟩ := h1
  obtain ⟨y, hy, hy'⟩ := h2
  obtain ⟨-, -, ex⟩ := hpt x hx
  obtain ⟨-, ey2, ey⟩ := hpt y hy
  obtain ⟨ex0, -, -⟩ := hpt x hx
  have hx3 : P.ψ v 1 x = P.ψ v 3 x := by
    rcases mul_eq_zero.mp ex with h | h
    · exact absurd (sub_eq_zero.mp h).symm hx'
    · exact sub_eq_zero.mp h
  have hy0 : P.ψ v 1 y = P.ψ v 0 y := by
    rcases mul_eq_zero.mp ey with h | h
    · exact sub_eq_zero.mp h
    · exact absurd (sub_eq_zero.mp h) hy'
  have hy1 : P.ψ v 1 y ≠ 0 := fun h => hν y (by rw [← ey2, h, zero_mul])
  have hx1 : P.ψ v 1 x ≠ 0 := fun h => hν x (by rw [← ex0, ← hx3, h, mul_zero])
  obtain ⟨-, -, exy⟩ := hpt (x * y) (Subgroup.mul_mem _ hx hy)
  rw [hm x hx y hy 0, hm x hx y hy 1, hm x hx y hy 3] at exy
  rcases mul_eq_zero.mp exy with h | h
  · apply hx'
    have : (P.ψ v 0 x - P.ψ v 1 x) * P.ψ v 1 y = 0 := by linear_combination P.ψ v 0 x * hy0 - h
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hy1)
  · apply hy'
    have : (P.ψ v 1 y - P.ψ v 3 y) * P.ψ v 1 x = 0 := by linear_combination h - P.ψ v 3 y * hx3
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hx1)
end UpperTheory.V.Cu
