-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.exists_ofRad_fintype
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:43:39.073691+00:00
-- url     : https://prove2.me/submissions/513339b2-b51d-4632-8607-20124ef53b66

import Mathlib
import Definitions.hex_c0.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaEigenStep
import Definitions.hex_31.hex_0f.Def_GroundTheory_PAdicHodge_ExtRobbaEigen
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_83.hex_4f.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRad
import Theorems.hex_f2.hex_17.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRadRoot
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRad
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRadRoot
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {ι : Type*} [Fintype ι] (f : ι → T.RobbaTilde) :
    ∃ (ρ : Set.Ioo (0 : ℝ) 1) (g : ι → T.RobbaExt ρ), ∀ i, T.ofRad ρ (g i) = f i := by
  classical
  have key : ∀ s : Finset ι, ∃ (ρ : Set.Ioo (0 : ℝ) 1) (g : ι → T.RobbaExt ρ),
      ∀ i ∈ s, T.ofRad ρ (g i) = f i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨⟨1 / 2, by norm_num, by norm_num⟩, 0, fun i hi => by simp at hi⟩
    | insert a s ha ih =>
      obtain ⟨ρ1, g1, h1⟩ := ih
      obtain ⟨ρ2, y, hy⟩ := T.exists_ofRad (f a)
      let m : Set.Ioo (0 : ℝ) 1 := ⟨min (ρ1 : ℝ) ρ2, lt_min ρ1.2.1 ρ2.2.1, min_lt_of_left_lt ρ1.2.2⟩
      have hm1 : (m : ℝ) ≤ ρ1 := min_le_left _ _
      have hm2 : (m : ℝ) ≤ ρ2 := min_le_right _ _
      refine ⟨m, fun i => if i = a then T.res hm2 y else T.res hm1 (g1 i), fun i hi => ?_⟩
      by_cases hia : i = a
      · subst hia; simp only [↓reduceIte, T.ofRad_res, hy]
      · rcases Finset.mem_insert.1 hi with h | hi'
        · exact absurd h hia
        · simp only [if_neg hia, T.ofRad_res, h1 i hi']
  obtain ⟨ρ, g, h⟩ := key Finset.univ
  exact ⟨ρ, g, fun i => h i (Finset.mem_univ i)⟩
end GroundTheory.PAdicHodge.TeichLift
