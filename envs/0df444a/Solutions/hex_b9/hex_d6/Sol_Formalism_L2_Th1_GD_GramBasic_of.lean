-- Prove2me | solution 1 for Formalism.L2.Th1.GD.GramBasic_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:06:40.934529+00:00
-- url     : https://prove2.me/submissions/134fb2c4-025f-47cb-b703-e73f8f3aa345

import Definitions.hex_6d.hex_b4.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementF
import Definitions.hex_06.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_MatrixFormDiagBlocksBlockEmbed
import Definitions.hex_8a.hex_e7.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_EigenCompatOf
import Theorems.hex_8c.hex_41.Thm_Formalism_L2_Th1_GD_GramDeterminantPositive_nsum
import Theorems.hex_9d.hex_e0.Thm_Formalism_L2_Th1_GD_GramDeterminantPositive_nmul
import Theorems.hex_1e.hex_d8.Thm_Formalism_L2_Th1_GD_GramDeterminantPositive_nneg
import Theorems.hex_3a.hex_71.Thm_Formalism_L2_Th1_GD_GramDeterminantPositive_nsub
import Theorems.hex_06.hex_be.Thm_Formalism_L2_Th1_GD_GramDeterminantPositive_nbil
import Theorems.hex_c8.hex_a2.Thm_Formalism_L2_Th1_GD_GramDeterminantPositive_bb_eq
import Theorems.hex_10.hex_a9.Thm_Formalism_L2_Th1_GD_GramDeterminantPositive_gamma_inj
import Theorems.hex_85.hex_d3.Thm_Formalism_L2_Th1_GD_GramDeterminantPositive_first_position
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_6e.hex_14.Thm_Formalism_L2_Th1_A_Q2_nmul
import Theorems.hex_c8.hex_11.Thm_Formalism_L2_Th1_A_Q2_nneg
import Theorems.hex_a7.hex_6c.Thm_Formalism_L2_Th1_A_Q2_nsub
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_a5.hex_83.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_le
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.H (cmL CmOK matH stdH stdLat blk4 pow4 imgLat relIdx IsIsom)
open Formalism.L2.Th1.D.GaussNormEstimates (normZ_le)
open GramDeterminantPositive
namespace Formalism.L2.Th1.GD
theorem _root_.solution (hG : GramTransfer) (hI : IotaOK) : GramBasic := by
  intro a b c d ha hd lam hlam hcm n _ _ h Λ g hg p _ ι hp J _ v hv B' B hB' hB
  obtain ⟨D, q0, hD, hq0, hDg, hDD⟩ := hG a b c d ha hd lam hlam hcm n h Λ g hg p ι hp J v hv
  have hd4 : d % 4 = 3 := by have := hcm.2.2.1; omega
  have hθ : ‖ι (Complex.I * ((Real.sqrt d : ℝ) : ℂ))‖ ≤ 1 := by
    rw [(hI d hd4 p ι).1]
    exact Real.rpow_le_one (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _) (by norm_num)
  let W : Fin 4 × J → Fin 4 × J → ℂ_[p] := fun x y =>
    if x.1 = y.1 then ι (hOK (cmL a b d ha hd lam hlam) h (v x.2) (v y.2)) else 0
  have hQ : ∀ x y, ∑ w, D w x * D w y = W x y + ι (Complex.I * ((Real.sqrt d : ℝ) : ℂ)) * q0 x y := hDD
  let ext : (J → ℂ_[p]) → Fin 4 × J → ℂ_[p] := fun B0 x => if x.1 = 0 then B0 x.2 else 0
  have hext : ∀ B0 : J → ℂ_[p], (∀ j, ‖B0 j‖ ≤ 1) → ∀ x, ‖ext B0 x‖ ≤ 1 := by
    intro B0 hB0 x
    simp only [ext]
    split_ifs
    · exact hB0 _
    · simp
  have hS : ∀ B1 B2 : J → ℂ_[p], ∑ x, ∑ y, ext B1 x * W x y * ext B2 y =
      ∑ j, ∑ k, B1 j * ι (hOK (cmL a b d ha hd lam hlam) h (v j) (v k)) * B2 k := by
    intro B1 B2
    simp [ext, W, Fintype.sum_prod_type, Fin.sum_univ_four]
  have hbb := fun B1 B2 => bb_eq W q0 D (ι (Complex.I * ((Real.sqrt d : ℝ) : ℂ))) hQ (ext B1) (ext B2)
  have hPn : ∀ B1 B2 : J → ℂ_[p], (∀ j, ‖B1 j‖ ≤ 1) → (∀ j, ‖B2 j‖ ≤ 1) →
      ‖∑ w, (∑ x, ext B1 x * D w x) * (∑ y, ext B2 y * D w y)‖ ≤ 1 := fun B1 B2 h1 h2 =>
    nsum _ _ fun w _ => nmul (nsum _ _ fun x _ => nmul (hext B1 h1 x) (hD w x))
      (nsum _ _ fun y _ => nmul (hext B2 h2 y) (hD w y))
  have hu : ∀ B0 : J → ℂ_[p], (∀ i, ∑ k, B0 k * ι (v k i) = 0) → ∀ w, ∑ y, ext B0 y * D w y = 0 := by
    intro B0 h0 w
    refine gamma_inj ι g (fun w => ∑ y, ext B0 y * D w y) (fun w' => ?_) w
    obtain ⟨a', i⟩ := w'
    calc ∑ w, ι (g.symm (Pi.single w 1) (a', i)) * ∑ y, ext B0 y * D w y
        = ∑ y, ext B0 y * ∑ w, ι (g.symm (Pi.single w 1) (a', i)) * D w y := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by
          rw [Fintype.sum_prod_type, Finset.sum_eq_single (0 : Fin 4)]
          · simp only [ext, hDg]
            by_cases ha' : a' = 0
            · simp [ha', h0 i]
            · simp [ha']
          · intro b' _ hb'
            simp [ext, hb']
          · simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hS B' B, hbb]
    exact nsub (hPn B' B hB' hB) (nmul hθ (nbil hq0 (hext B' hB') (hext B hB)))
  · have hP : ∑ w, (∑ x, ext B' x * D w x) * (∑ y, ext B y * D w y) =
        ∑ w, (∑ x, ext B x * D w x) * (∑ y, ext B' y * D w y) :=
      Finset.sum_congr rfl fun w _ => mul_comm _ _
    refine ⟨_, nsub (nbil hq0 (hext B hB) (hext B' hB')) (nbil hq0 (hext B' hB') (hext B hB)), ?_⟩
    rw [← hS B' B, ← hS B B', hbb, hbb]
    linear_combination hP
  · intro h0
    refine ⟨_, nneg (nbil hq0 (hext B' hB') (hext B hB)), ?_⟩
    rw [← hS B' B, hbb, Finset.sum_eq_zero fun w _ => by rw [hu B h0 w, mul_zero]]
    ring
  · intro h0
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← Finset.sum_mul, first_position ι _ h v B' (v k)]
    simp [h0]
end Formalism.L2.Th1.GD
