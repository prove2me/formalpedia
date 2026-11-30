-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Telescope_proof_1fa19b0518b8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:29:59.448178+00:00
-- url     : https://prove2.me/submissions/8743e76f-8939-499e-9d37-4378442c48cd

import Mathlib
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_1f.hex_5e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDerived
import Definitions.hex_73.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PTelescope
import Theorems.hex_f5.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_TelescopingSum_comp_swap_1fad1a80f92e
import Theorems.hex_67.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_metricChange


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
namespace GroundTheory.Heights₂.Heights
namespace Telescope
theorem _root_.solution : TelescopeStatement := by
  intro K _ ι _ I hI P D A u hu hP hA hus
  set W := HermLine.ofWeight u hu with hWdef
  have hW : IsSmoothHerm W := by
    have : W.h = fun z => Real.exp (-u z) := rfl
    unfold IsSmoothHerm
    rw [this]
    exact Real.contDiff_exp.comp_contDiffOn hus.neg
  have hA' : IsSmoothHerm (A.tensor W) := by
    unfold IsSmoothHerm at hA hW ⊢
    exact hA.mul hW
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℝ, ∀ m, T m =
      I P (D + 1) (fun j : Fin (D + 1) => if (j : ℕ) < m then A.tensor W else A) := ⟨_, fun _ => rfl⟩
  have hsm : ∀ (m : ℕ) (j : Fin (D + 1)), IsSmoothHerm (if (j : ℕ) < m then A.tensor W else A) :=
    fun m j => by split_ifs <;> assumption
  have hstep : ∀ k ∈ Finset.range (D + 1), T (k + 1) - T k =
      -ptsIntegral P (pot fun j : Fin D => if (j : ℕ) < k then A.tensor W else A) u := by
    intro k hk
    have hk' : k < D + 1 := Finset.mem_range.mp hk
    have hL : ∀ j : Fin D, IsSmoothHerm (if (j : ℕ) < k then A.tensor W else A) :=
      fun j => by split_ifs <;> assumption
    have e1 : T (k + 1) = I P (D + 1)
        (Fin.snoc (fun j : Fin D => if (j : ℕ) < k then A.tensor W else A) (A.tensor W)) := by
      rw [hT, ← hI.1 P (D + 1) _ (Equiv.swap ⟨k, hk'⟩ (Fin.last D)) hP (hsm (k + 1)),
        TelescopingSum.comp_swap D k hk' _ _ (k + 1) (Or.inr rfl), if_pos (Nat.lt_succ_self k)]
    have e0 : T k = I P (D + 1)
        (Fin.snoc (fun j : Fin D => if (j : ℕ) < k then A.tensor W else A) A) := by
      rw [hT, ← hI.1 P (D + 1) _ (Equiv.swap ⟨k, hk'⟩ (Fin.last D)) hP (hsm k),
        TelescopingSum.comp_swap D k hk' _ _ k (Or.inl rfl), if_neg (lt_irrefl k)]
    have hmc := metricChange K ι I hI P D (fun j : Fin D => if (j : ℕ) < k then A.tensor W else A)
      A u hu hP hL hA hus
    rw [e1, e0, hmc]
    ring
  have h0 : T 0 = I P (D + 1) (fun _ => A) := by
    rw [hT]
    simp
  have hD : T (D + 1) = I P (D + 1) (fun _ => A.tensor W) := by
    rw [hT]
    congr 1
    funext j
    rw [if_pos j.isLt]
  rw [← h0, ← hD, ← Finset.sum_range_sub, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl hstep
end Telescope
end GroundTheory.Heights₂.Heights
