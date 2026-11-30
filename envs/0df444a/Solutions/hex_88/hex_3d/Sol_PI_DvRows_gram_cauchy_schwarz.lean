-- Prove2me | solution 1 for PI.DvRows.gram_cauchy_schwarz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:32:48.677715+00:00
-- url     : https://prove2.me/submissions/fa67afee-2df3-4eae-ae79-63de2a3f4a0b

import Mathlib
import Definitions.hex_3a.hex_7a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProjectionRows_Pieces
import Definitions.hex_38.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProjectionRows_MulVecInjectiveOfKer
import Theorems.hex_c7.hex_d5.Thm_PI_DvRows_GramDeterminantPositive_gram_cs
import Theorems.hex_f9.hex_24.Thm_PI_DvRows_GramDeterminantPositive_rho_apply
import Theorems.hex_bd.hex_40.Thm_PI_DvRows_GramDeterminantPositive_gramPl_eq
import Theorems.hex_47.hex_a6.Thm_PI_DvRows_GramDeterminantPositive_map_det_of
import Theorems.hex_47.hex_6f.Thm_PI_DvRows_GramDeterminantPositive_sigma_hmatrix
import Theorems.hex_a8.hex_e9.Thm_PI_DvRows_GramDeterminantPositive_rhoGram_det
import Theorems.hex_bb.hex_f3.Thm_PI_DvRows_GramDeterminantPositive_sum_piv
import Theorems.hex_aa.hex_b8.Thm_PI_DvRows_GramDeterminantPositive_gramPl_pos
import Theorems.hex_90.hex_f2.Thm_PI_DvRows_GramDeterminantPositive_log_abs_norm
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open PI PI.DvRows
open NumberField Formalism.BasicNotions PI.Dv GramDeterminantPositive Matrix
namespace PI.DvRows
theorem _root_.solution : GramCS := by
  intro K _ _ _ _ _ A e n h hyp d y hy
  obtain ⟨hS, hP, _, hC1, _, hC3⟩ := hyp
  have hX : ∀ v, IsUnit (A.X v).det := hP.1.1
  set Hm : Matrix (Fin d) (Fin d) K := Matrix.of fun i j => h (y i) (y j) with hHm
  have hG : ∀ v, 0 < (Formalism.HN.gramPl A.b A.X v y).det.re := fun v => gramPl_pos A v (hX v) y hy
  have hσ : ∀ v : InfinitePlace K, v.embedding Hm.det =
      (((A.X v)⁻¹ * cmat A (rho v.embedding) y)ᴴ * ((A.X v)⁻¹ * cmat A v.embedding y)).det := by
    intro v; rw [hHm, map_det_of, sigma_hmatrix A h hC3]
  have hne : Hm.det ≠ 0 := by
    obtain ⟨σ0, hσ0⟩ := hS
    have hrho : rho (InfinitePlace.mk σ0).embedding = (InfinitePlace.mk σ0).embedding := by
      ext x
      rw [rho_apply]
      rcases InfinitePlace.embedding_mk_eq σ0 with h1 | h1 <;> rw [h1]
      · rw [hσ0, star_star]
      · simp [ComplexEmbedding.conjugate_coe_eq, hσ0]
    intro h0
    have h1 := hσ (InfinitePlace.mk σ0)
    rw [h0, map_zero, hrho, ← gramPl_eq] at h1
    have h2 := hG (InfinitePlace.mk σ0)
    rw [← h1] at h2
    simp at h2
  have hv : ∀ v : InfinitePlace K, 2 * Real.log ‖v.embedding Hm.det‖ ≤
      Real.log (Formalism.HN.gramPl A.b A.X (piv v) y).det.re +
        Real.log (Formalism.HN.gramPl A.b A.X v y).det.re := by
    intro v
    have hcs := gram_cs ((A.X v)⁻¹ * cmat A (rho v.embedding) y) ((A.X v)⁻¹ * cmat A v.embedding y)
    rw [← hσ v, rhoGram_det A h hC1 hC3, ← gramPl_eq] at hcs
    have hpos : 0 < ‖v.embedding Hm.det‖ := norm_pos_iff.2 ((map_ne_zero _).2 hne)
    rw [← Real.log_mul (hG _).ne' (hG _).ne']
    have h2 : 2 * Real.log ‖v.embedding Hm.det‖ = Real.log (‖v.embedding Hm.det‖ ^ 2) := by
      rw [Real.log_pow]; norm_num
    rw [h2]
    exact Real.log_le_log (by positivity) hcs
  refine ⟨hne, ?_⟩
  rw [log_abs_norm _ hne]
  calc ∑ v, 2 * Real.log ‖v.embedding Hm.det‖
      ≤ ∑ v, (Real.log (Formalism.HN.gramPl A.b A.X (piv v) y).det.re +
          Real.log (Formalism.HN.gramPl A.b A.X v y).det.re) := Finset.sum_le_sum fun v _ => hv v
    _ = 2 * ∑ v, Real.log (Formalism.HN.gramPl A.b A.X v y).det.re := by
        rw [Finset.sum_add_distrib, sum_piv (fun v => Real.log (Formalism.HN.gramPl A.b A.X v y).det.re)]
        ring
end PI.DvRows
