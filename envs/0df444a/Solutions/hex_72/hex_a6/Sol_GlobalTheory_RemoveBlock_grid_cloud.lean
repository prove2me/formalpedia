-- Prove2me | solution 1 for GlobalTheory.RemoveBlock.grid_cloud
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:43:56.553765+00:00
-- url     : https://prove2.me/submissions/70da3a99-f89b-4b45-b874-874f87248097

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_98.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRealThetaParameterPairThetaPartnerSignedParameStatement
import Definitions.hex_c5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContragredientThetaParamsRemoveBlockArrow
import Theorems.hex_3a.hex_d9.Thm_GlobalTheory_RemoveBlock_grid_b
import Theorems.hex_82.hex_a7.Thm_GlobalTheory_RemoveBlock_grid_v
import Theorems.hex_8c.hex_eb.Thm_GlobalTheory_SignedHC_GridData_mem_cloud
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.RemoveBlock
open GlobalTheory.SignedHC
variable (D : D7) (τ : D.what₂.Tau)
theorem solution {x : ℚ} (hx : x ∈ (grid D τ).cloud) : -((grid D τ).b 1 : ℚ) < x ∧ x ≤ (grid D τ).v 2 := by
  obtain ⟨i, hi2, hik, rfl⟩ := GridData.mem_cloud.1 hx
  have hk := D.R.m_add_three_le_k
  have hm := D.R.two_le_m
  refine ⟨?_, ?_⟩
  · have hvk : ((grid D τ).v D.R.k : ℚ) ≤ (grid D τ).v i := by
      rcases hik.eq_or_lt with h | h
      · exact le_of_eq (by rw [h]; rfl)
      · exact_mod_cast ((grid D τ).v_anti i D.R.k hi2 h le_rfl).le
    refine lt_of_lt_of_le ?_ hvk
    rw [grid_v D τ (by omega) le_rfl, grid_b D τ le_rfl (by omega)]
    have h1 := (D.hc τ).v_gt_u ⟨D.R.k - 2, by omega⟩
    have h2 := (D.hc τ).u_last_gt (by omega) (by omega)
    have e1 : (⟨(⟨D.R.k - 2, by omega⟩ : Fin (D.R.k - 1)).1 + 1, by omega⟩ : Fin D.R.k) = ⟨D.R.k - 1, by omega⟩ :=
      Fin.ext (by simp only; omega)
    rw [e1] at h1
    exact h2.trans h1
  · rcases hi2.eq_or_lt with h | h
    · rw [← h]
    · exact_mod_cast ((grid D τ).v_anti 2 i le_rfl h hik).le
