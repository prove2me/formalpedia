-- Prove2me | solution 1 for UpperTheory.Esk.KernelLevelTransform.near_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:04:39.174263+00:00
-- url     : https://prove2.me/submissions/dd6ead8b-d142-4e4d-826d-09ab7e07d3d6

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_26.hex_4e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_AutomorphyFactorScalarMatrix
import Theorems.hex_5e.hex_87.Thm_UpperTheory_Esk_KernelLevelTransform_cst_nonneg
import Theorems.hex_93.hex_42.Thm_UpperTheory_Esk_KernelLevelTransform_nrm_pos
import Theorems.hex_69.hex_28.Thm_UpperTheory_Esk_KernelLevelTransform_nrm_cont
import Theorems.hex_dd.hex_36.Thm_UpperTheory_Esk_KernelLevelTransform_Kap_nonneg
import Theorems.hex_93.hex_75.Thm_UpperTheory_Esk_KernelLevelTransform_Kap_symm
import Theorems.hex_2f.hex_8e.Thm_UpperTheory_Esk_KernelLevelTransform_norm_tm_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.KernelLevelTransform
open UpperTheory.Esk Classical
set_option linter.unusedSectionVars false
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
namespace UpperTheory.Esk.KernelLevelTransform
theorem _root_.solution (hD : D.Ax) (hB : B1b) (hC : B1c) (hI : KapInt) (k : I → ℕ) (hk : ∀ v, 4 ≤ k v) (y : D.Y) (x : Gf) (z₀ : X I) :
    ∃ U : Set (X I), IsOpen U ∧ z₀ ∈ U ∧ ∃ M : ℝ, ∀ z ∈ U, ∀ γ : PG F,
      ‖tm D k y.1 y.2 (z, x) γ.out‖ ≤ {δ : PG F | δ • y.1 = ((x : Gf) : Gf ⧸ D.H)}.indicator (fun δ => Kap k z₀ (D.act δ.out y.2)) γ * M := by
  have hk1 : ∀ v, 1 ≤ k v := fun v => le_trans (by norm_num) (hk v)
  obtain ⟨C', A, hA⟩ := hI I k hk
  have hn0 := nrm_pos k z₀
  refine ⟨(⋂ v, {z : X I | 1 / 2 < kap (z v) (z₀ v)}) ∩ {z | nrm k z₀ / 2 < nrm k z}, ?_, ?_,
    A * (cst k * nrm k y.2 / (nrm k z₀ / 2)), ?_⟩
  · refine (isOpen_iInter_of_finite fun v => isOpen_lt continuous_const ?_).inter (isOpen_lt continuous_const (nrm_cont k))
    exact hC.2.2.2.2.1.comp (((continuous_apply v).prodMk continuous_const : Continuous fun z : X I => (z v, z₀ v)))
  · refine ⟨Set.mem_iInter.2 fun v => ?_, ?_⟩
    · change 1 / 2 < kap (z₀ v) (z₀ v)
      rw [hC.2.1]
      norm_num
    · change nrm k z₀ / 2 < nrm k z₀
      linarith
  · rintro z ⟨hz1, hz2⟩ γ
    have hz1' : ∀ v, 1 / 2 < kap (z v) (z₀ v) := fun v => Set.mem_iInter.1 hz1 v
    have hz2' : nrm k z₀ / 2 < nrm k z := hz2
    refine (norm_tm_le D hD hB k hk1 y γ z x).trans ?_
    by_cases hγ : γ • y.1 = ((x : Gf) : Gf ⧸ D.H)
    · have hγm : γ ∈ {δ : PG F | δ • y.1 = ((x : Gf) : Gf ⧸ D.H)} := hγ
      rw [Set.indicator_of_mem hγm, Set.indicator_of_mem hγm]
      have hK : Kap k z (D.act γ.out y.2) ≤ A * Kap k z₀ (D.act γ.out y.2) := by
        rw [Kap_symm hC k z, Kap_symm hC k z₀]
        exact ((hA (D.act γ.out y.2)).2.2.2 z z₀ fun v => (hz1' v).le).1
      have hc : 0 ≤ cst k * nrm k y.2 := mul_nonneg (cst_nonneg k hk1) (nrm_pos k _).le
      have hd : cst k * nrm k y.2 / nrm k z ≤ cst k * nrm k y.2 / (nrm k z₀ / 2) :=
        div_le_div_of_nonneg_left hc (by linarith) hz2'.le
      calc Kap k z (D.act γ.out y.2) * (cst k * nrm k y.2 / nrm k z)
            ≤ (A * Kap k z₀ (D.act γ.out y.2)) * (cst k * nrm k y.2 / (nrm k z₀ / 2)) :=
            mul_le_mul hK hd (div_nonneg hc (nrm_pos k z).le) (mul_nonneg A.2 (Kap_nonneg hC k _ _))
        _ = _ := by ring
    · simp [Set.indicator_apply, hγ]
end UpperTheory.Esk.KernelLevelTransform
