-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.exists_norm_diffSum_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:22:12.264533+00:00
-- url     : https://prove2.me/submissions/6d00d001-e022-4f16-9768-eef486c58c12

import Mathlib
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_25.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_AltSum
import Definitions.hex_b2.hex_18.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDiff
import Theorems.hex_c8.hex_b1.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_abs_archBasis_repr_le
import Theorems.hex_5f.hex_07.Thm_GroundTheory_Automorphic_CuspidalSpectrum_norm_diffSum_le
import Theorems.hex_e0.hex_1a.Thm_GroundTheory_Automorphic_CuspidalSpectrum_hasGrowth_uAction
import Theorems.hex_7e.hex_ee.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_isSmoothKZ
import Theorems.hex_86.hex_7e.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_uAction
import Theorems.hex_55.hex_99.Thm_GroundTheory_Automorphic_AutomorphicForm_height_mul_le
import Theorems.hex_c6.hex_e9.Thm_GroundTheory_Automorphic_AutomorphicForm_height_pos
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra
import Theorems.hex_39.hex_74.Thm_GroundTheory_Automorphic_AutomorphicForm_one_le_heightConst
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution {φ : AdelicGLn.AdelicGL K n → ℂ} (hφ : IsAutomorphicForm φ) :
    ∃ N : ℕ, ∀ (k : ℕ) (T : ℝ), ∃ C : ℝ, ∀ (x : AdelicGLn.AdelicGL K n)
      (Y : Fin k → ArchMatrix K n), (∀ i j, Y i * Y j = 0) → (∀ i, ‖Y i‖ ≤ T) →
      ‖diffSum φ x Y‖ ≤ C * (∏ i, ‖Y i‖) * height x ^ N := by
  obtain ⟨C₀, N, hC₀⟩ := hφ.hasModerateGrowth
  refine ⟨N, fun k T => ?_⟩
  obtain ⟨c, hc0, hc⟩ := exists_abs_archBasis_repr_le (K := K) (n := n)
  have hgrowth : ∀ J : Fin k → Fin (archDim K n),
      HasGrowth (uAction (uJ k J) ⟨φ, hφ.isSmooth.1⟩ : AdelicGLn.AdelicGL K n → ℂ) N :=
    fun J => hasGrowth_uAction (uJ k J) hφ.isSmoothKZ ⟨C₀, hC₀⟩
  choose CJ hCJ using hgrowth
  set T' := (k : ℝ) * max T 0
  set S : Set (archGroup K n) :=
    (fun Z : ArchMatrix K n => (isExpLieAlgebra K n).expG ⟨Z, Submodule.mem_top⟩) ''
      Metric.closedBall 0 T'
  have hS : IsCompact S := (isCompact_closedBall _ _).image
    ((isExpLieAlgebra K n).continuous_expG.comp (continuous_id.subtype_mk _))
  obtain ⟨Mh, hMh⟩ := exists_height_infEmb_le (K := K) (n := n) hS
  set Mh' := max Mh 1
  set Cs := ∑ J, |CJ J|
  have hCs : 0 ≤ Cs := Finset.sum_nonneg fun J _ => abs_nonneg _
  have hc0' : 0 ≤ heightConst K n := le_trans zero_le_one one_le_heightConst
  refine ⟨(archDim K n * c) ^ k * (Cs * (heightConst K n * Mh') ^ N), fun x Y hYY hYT => ?_⟩
  have hcomm : ∀ i j, Commute (Y i) (Y j) := fun i j => (hYY i j).trans (hYY j i).symm
  have hB0 : 0 ≤ Cs * (heightConst K n * Mh') ^ N * height x ^ N := by
    have := height_pos x
    have : 0 ≤ Mh' := le_trans zero_le_one (le_max_right _ _)
    positivity
  have h := norm_diffSum_le hc0 hc k ⟨φ, hφ.isSmooth.1⟩ x Y hcomm _ hB0 fun J t ht => by
    have hZ : ‖∑ i, t i • Y i‖ ≤ T' := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i, ‖t i • Y i‖ ≤ ∑ _i : Fin k, max T 0 := Finset.sum_le_sum fun i _ => by
            rw [norm_smul, Real.norm_of_nonneg (ht i).1]
            calc t i * ‖Y i‖ ≤ 1 * max T 0 :=
                  mul_le_mul (ht i).2 ((hYT i).trans (le_max_left _ _)) (norm_nonneg _) zero_le_one
              _ = max T 0 := one_mul _
        _ = T' := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmem : (isExpLieAlgebra K n).expG ⟨∑ i, t i • Y i, Submodule.mem_top⟩ ∈ S :=
      ⟨_, mem_closedBall_zero_iff.2 hZ, rfl⟩
    have hh : height (x * archExp (∑ i, t i • Y i)) ≤ heightConst K n * height x * Mh' :=
      (height_mul_le _ _).trans (mul_le_mul_of_nonneg_left ((hMh _ hmem).trans (le_max_left _ _))
        (mul_nonneg hc0' (height_pos x).le))
    calc ‖(uAction (uJ k J) ⟨φ, hφ.isSmooth.1⟩ : AdelicGLn.AdelicGL K n → ℂ)
          (x * archExp (∑ i, t i • Y i))‖
        ≤ CJ J * height (x * archExp (∑ i, t i • Y i)) ^ N := hCJ J _
      _ ≤ |CJ J| * (heightConst K n * height x * Mh') ^ N :=
          mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (height_pos _).le hh _)
            (pow_nonneg (height_pos _).le _) (abs_nonneg _)
      _ ≤ Cs * (heightConst K n * height x * Mh') ^ N :=
          mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun J => |CJ J|)
            (fun J _ => abs_nonneg _) (Finset.mem_univ J)) (by
              have := height_pos x
              have : 0 ≤ Mh' := le_trans zero_le_one (le_max_right _ _)
              positivity)
      _ = Cs * (heightConst K n * Mh') ^ N * height x ^ N := by ring
  refine h.trans (le_of_eq ?_)
  ring
end GroundTheory.Automorphic.CuspidalSpectrum
