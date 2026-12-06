-- Prove2me | solution 1 for PI.AprimeInfW.placeChartV_of
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:58:37.239396+00:00
-- url     : https://prove2.me/submissions/70656432-4957-4faf-a704-bfabc12e2e90

import Mathlib
import Definitions.hex_75.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PlaceCh
import Definitions.hex_09.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PsiInv
import Definitions.hex_5e.hex_2e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PlaceV
import Theorems.hex_7c.hex_b2.Thm_PI_AprimeInfW_chart_injOn
import Theorems.hex_a6.hex_d8.Thm_PI_AprimeInfW_continuous_expU
import Theorems.hex_65.hex_a9.Thm_PI_AprimeInfW_frob_ur
import Theorems.hex_ae.hex_7a.Thm_PI_AprimeInfW_orth_CB
import Theorems.hex_98.hex_30.Thm_PI_AprimeInfW_rl_ur
import Theorems.hex_ec.hex_c3.Thm_PI_AprimeInfW_sup_eq_gLie
import Theorems.hex_d3.hex_20.Thm_PI_AprimeInfW_ur_rl
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Topology Filter Metric Set Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
open scoped Matrix
theorem solution (hE : ExpProdU) : PlaceChartV := by
  intro n ε S hSε hgd
  set m := (subC ε S).map (rlM n) with hm
  set h := (subB ε S).map (rlM n) with hh
  let bm := stdOrthonormalBasis ℝ m
  let bh := stdOrthonormalBasis ℝ h
  let L0' : EuclideanSpace ℝ (Fin (Module.finrank ℝ m)) ≃ₗᵢ[ℝ] m := bm.repr.symm
  let L1' : EuclideanSpace ℝ (Fin (Module.finrank ℝ h)) ≃ₗᵢ[ℝ] h := bh.repr.symm
  obtain ⟨r, hr, D, hDc, hD0, hDm, hdens⟩ :=
    hE n ε m h (sup_eq_gLie ε S) (orth_CB ε S) _ _ L0' L1' hgd
  let L₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ m)) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    (urM n).comp (m.subtype.comp L0'.toLinearEquiv.toLinearMap)
  let P₀ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ m)) :=
    L0'.symm.toLinearEquiv.toLinearMap.comp ((m.orthogonalProjection : _ →L[ℝ] m).toLinearMap.comp (rlM n))
  let L₁ : EuclideanSpace ℝ (Fin (Module.finrank ℝ h)) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    (urM n).comp (h.subtype.comp L1'.toLinearEquiv.toLinearMap)
  let P₁ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ h)) :=
    L1'.symm.toLinearEquiv.toLinearMap.comp ((h.orthogonalProjection : _ →L[ℝ] h).toLinearMap.comp (rlM n))
  have hL0 : ∀ z, L₀ z = urM n (L0' z : EuclideanSpace ℝ (Fin n × Fin n × Bool)) := fun z => rfl
  have hL1 : ∀ z, L₁ z = urM n (L1' z : EuclideanSpace ℝ (Fin n × Fin n × Bool)) := fun z => rfl
  have h1 : ∀ z, P₀ (L₀ z) = z := by
    intro z
    show L0'.symm (m.orthogonalProjection (rlM n (urM n (L0' z : EuclideanSpace ℝ (Fin n × Fin n × Bool))))) = z
    rw [rl_ur, Submodule.orthogonalProjection_mem_subspace_eq_self, LinearIsometryEquiv.symm_apply_apply]
  have h2 : ∀ M, InCompl ε S M → L₀ (P₀ M) = M := by
    intro M hM
    have hmem : rlM n M ∈ m := Submodule.mem_map_of_mem (p := subC ε S) hM
    show urM n (L0' (L0'.symm (m.orthogonalProjection (rlM n M))) : EuclideanSpace ℝ (Fin n × Fin n × Bool)) = M
    rw [LinearIsometryEquiv.apply_symm_apply,
      Submodule.orthogonalProjection_mem_subspace_eq_self (⟨rlM n M, hmem⟩ : m)]
    exact ur_rl M
  have h3 : ∀ z, InCompl ε S (L₀ z) := by
    intro z
    obtain ⟨X, hX, hXe⟩ := (L0' z).2
    rw [hL0, ← hXe, ur_rl]
    exact hX
  have h4 : ∀ z, frob (L₀ z) = ‖z‖ ^ 2 := by
    intro z
    rw [hL0, frob_ur]
    exact congrArg (· ^ 2) ((Submodule.coe_norm (L0' z)).symm.trans (L0'.norm_map z))
  have h5 : ∀ z, P₁ (L₁ z) = z := by
    intro z
    show L1'.symm (h.orthogonalProjection (rlM n (urM n (L1' z : EuclideanSpace ℝ (Fin n × Fin n × Bool))))) = z
    rw [rl_ur, Submodule.orthogonalProjection_mem_subspace_eq_self, LinearIsometryEquiv.symm_apply_apply]
  have h6 : ∀ M, InBlock ε S M → L₁ (P₁ M) = M := by
    intro M hM
    have hmem : rlM n M ∈ h := Submodule.mem_map_of_mem (p := subB ε S) hM
    show urM n (L1' (L1'.symm (h.orthogonalProjection (rlM n M))) : EuclideanSpace ℝ (Fin n × Fin n × Bool)) = M
    rw [LinearIsometryEquiv.apply_symm_apply,
      Submodule.orthogonalProjection_mem_subspace_eq_self (⟨rlM n M, hmem⟩ : h)]
    exact ur_rl M
  have h7 : ∀ z, InBlock ε S (L₁ z) := by
    intro z
    obtain ⟨X, hX, hXe⟩ := (L1' z).2
    rw [hL1, ← hXe, ur_rl]
    exact hX
  have h8 : ∀ z, frob (L₁ z) = ‖z‖ ^ 2 := by
    intro z
    rw [hL1, frob_ur]
    exact congrArg (· ^ 2) ((Submodule.coe_norm (L1' z)).symm.trans (L1'.norm_map z))
  obtain ⟨rI, hrI, hinj⟩ := chart_injOn ε S L₀ L₁ h3 h4 h7 h8
  have hofr : ∀ z, ENNReal.ofReal (max (D z) 0) = ENNReal.ofReal (D z) := by
    intro z
    rcases le_total (D z) 0 with hz | hz
    · rw [max_eq_right hz, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos hz]
    · rw [max_eq_left hz]
  refine ⟨_, _, inferInstance, inferInstance, L₀, P₀, L₁, P₁, min r rI, fun z => max (D z) 0,
    h1, h2, h3, h4, h5, h6, h7, h8, lt_min hr hrI, hDc.max continuousAt_const, ?_, hDm.max measurable_const,
    fun z => le_max_right _ _, ?_, hinj.mono (ball_subset_ball (min_le_right _ _)), fun A hA hAm => ?_⟩
  · simp only
    rw [hD0]
    exact max_eq_left hgd.2.le
  · exact (continuous_expU ε (fun z : EuclideanSpace ℝ (Fin (Module.finrank ℝ m)) ×
        EuclideanSpace ℝ (Fin (Module.finrank ℝ h)) => L₀ z.1)
      (L₀.continuous_of_finiteDimensional.comp continuous_fst) fun z => (h3 z.1).1).mul
      (continuous_expU ε (fun z : EuclideanSpace ℝ (Fin (Module.finrank ℝ m)) ×
        EuclideanSpace ℝ (Fin (Module.finrank ℝ h)) => L₁ z.2)
      (L₁.continuous_of_finiteDimensional.comp continuous_snd) fun z => (h7 z.2).1)
  · have := hdens A (hA.trans (ball_subset_ball (min_le_left _ _))) hAm
    simp_rw [hofr]
    exact this
