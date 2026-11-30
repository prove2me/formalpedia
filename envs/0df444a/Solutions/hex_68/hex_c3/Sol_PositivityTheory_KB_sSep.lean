-- Prove2me | solution 1 for PositivityTheory.KB.sSep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:29:27.736928+00:00
-- url     : https://prove2.me/submissions/e0d5239d-d334-4342-98e3-e11f74741163

import Definitions.hex_09.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBridgeAlt
import Definitions.hex_27.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_EvaluationSums_EvhEqSum
import Definitions.hex_e0.hex_17.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SeparationCase_SSepOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB
open ChainCochainPairing
namespace PositivityTheory.KB
theorem _root_.solution : SSep := by
  intro G _ k z _ hnb
  classical
  obtain ⟨φ, hφz, hφp⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnb inferInstance
  have hφ : ∀ w, φ (bd G (k + 1) w) = 0 := by
    intro w
    have hw : φ (bd G (k + 1) w) ∈ (LinearMap.range (bd G (k + 1))).map φ :=
      Submodule.mem_map_of_mem (LinearMap.mem_range_self _ w)
    rw [hφp] at hw
    exact (Submodule.mem_bot ℝ).mp hw
  refine ⟨fun y => φ (Finsupp.single (fun i : Fin (k + 1) => (y i.castSucc)⁻¹ * y i.succ) 1), ?_, ?_, ?_⟩
  · intro g y
    simp [smul_eq_mul, mul_assoc]
  · funext y
    have key : dC (fun y : Fin (k + 2) → G =>
        φ (Finsupp.single (fun i : Fin (k + 1) => (y i.castSucc)⁻¹ * y i.succ) 1)) y
        = φ (bd G (k + 1) (Finsupp.single (fun i : Fin (k + 2) => (y i.castSucc)⁻¹ * y i.succ) 1)) := by
      simp only [dC, bd, Finsupp.linearCombination_single, one_smul, map_add, map_sum, map_smul]
      rw [Fin.sum_univ_succ]
      congr 1
      · simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, Fin.succ_castSucc]
      · refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Fin.val_succ, smul_eq_mul]
        congr 3
        funext l
        rcases lt_trichotomy (l : ℕ) (j : ℕ) with h | h | h
        · rw [Fin.contractNth_apply_of_lt _ _ _ _ h]
          have e1 : j.succ.succAbove l.castSucc = l.castSucc.castSucc :=
            Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_iff_val_lt_val]; simp; omega)
          have e2 : j.succ.succAbove l.succ = l.succ.castSucc :=
            Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_iff_val_lt_val]; simp; omega)
          rw [e1, e2, Fin.succ_castSucc]
        · rw [Fin.contractNth_apply_of_eq _ _ _ _ h]
          have e1 : j.succ.succAbove l.castSucc = l.castSucc.castSucc :=
            Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_iff_val_lt_val]; simp; omega)
          have e2 : j.succ.succAbove l.succ = l.succ.succ :=
            Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_iff_val_le_val]; simp; omega)
          rw [e1, e2, Fin.succ_castSucc]
          group
        · rw [Fin.contractNth_apply_of_gt _ _ _ _ h]
          have e1 : j.succ.succAbove l.castSucc = l.castSucc.succ :=
            Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_iff_val_le_val]; simp; omega)
          have e2 : j.succ.succAbove l.succ = l.succ.succ :=
            Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_iff_val_le_val]; simp; omega)
          rw [e1, e2, Fin.succ_castSucc]
    rw [key, hφ]
    rfl
  · have hev : ev (MonoidHom.id G) (fun y : Fin (k + 2) → G =>
        φ (Finsupp.single (fun i : Fin (k + 1) => (y i.castSucc)⁻¹ * y i.succ) 1)) 1 z = φ z := by
      unfold ev
      simp only [MonoidHom.id_apply, smul_eq_mul, mul_one]
      conv_rhs => rw [← Finsupp.sum_single z]
      simp only [Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl (fun g _ => ?_)
      have hg : (fun i : Fin (k + 1) => (Fin.partialProd g i.castSucc)⁻¹ * Fin.partialProd g i.succ) = g := by
        funext i
        simp [Fin.partialProd_succ]
      rw [hg, ← smul_eq_mul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hev]
    exact hφz
end PositivityTheory.KB
