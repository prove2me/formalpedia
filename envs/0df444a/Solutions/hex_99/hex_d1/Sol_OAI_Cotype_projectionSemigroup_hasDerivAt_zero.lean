-- Prove2me | solution 1 for OAI.Cotype.projectionSemigroup_hasDerivAt_zero
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T20:48:34.345007+00:00
-- url     : https://prove2.me/submissions/a68b9775-06b6-4c4a-831b-51fd2b51c28f

import Mathlib
import Definitions.hex_92.hex_f0.Def_Cotype
import Definitions.hex_d1.hex_d4.Def_OAI_Analysis_Cotype_ComplexDualLift
import Definitions.hex_84.hex_2c.Def_OAI_Analysis_Cotype_Cube
import Definitions.hex_65.hex_30.Def_OAI_Analysis_Cotype_Target
import Definitions.hex_7d.hex_c6.Def_OAI_Analysis_Cotype_Moments
import Definitions.hex_a7.hex_2c.Def_OAI_Analysis_Cotype_Fourier
import Definitions.hex_0b.hex_cd.Def_OAI_Analysis_Cotype_ScalarWalsh
import Definitions.hex_3f.hex_f6.Def_OAI_Analysis_Cotype_VectorWalsh
import Definitions.hex_13.hex_ae.Def_OAI_Analysis_Cotype_WalshNorm
import Definitions.hex_c4.hex_bc.Def_OAI_Analysis_Cotype_WalshCoordinates
import Definitions.hex_f0.hex_05.Def_OAI_Analysis_Cotype_WalshDuality
import Definitions.hex_e7.hex_e2.Def_OAI_Analysis_Cotype_CubeNoise
import Definitions.hex_55.hex_df.Def_OAI_Analysis_Cotype_ProjectionProducts
import Definitions.hex_ae.hex_d7.Def_OAI_Analysis_Cotype_UniformL1
import Definitions.hex_62.hex_f4.Def_OAI_Analysis_Cotype_BConvexity
import Definitions.hex_88.hex_06.Def_OAI_Analysis_Cotype_ProjectionAverages
import Definitions.hex_aa.hex_cc.Def_OAI_Analysis_Cotype_ProjectionSemigroup
import Definitions.hex_19.hex_f5.Def_OAI_Analysis_Cotype_ProjectionSemigroupBasics
import Definitions.hex_fb.hex_73.Def_OAI_Analysis_Cotype_ProjectionSpectrum

open OAI OAI.Cotype
open scoped BigOperators
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
theorem h50c_deriv {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] : ∀ (m : ℕ) (P : Fin m → Y →L[ℝ] Y),
    (∀ i j, Commute (P i) (P j)) →
    HasDerivAt (projectionSemigroup P) (projectionLinearCoefficient P) 0 := by
  intro m
  induction m with
  | zero =>
    intro P _
    have : projectionSemigroup P = fun _ => 1 := by funext r; rfl
    rw [this]
    have h0 : projectionLinearCoefficient P = 0 := by simp [projectionLinearCoefficient]
    rw [h0]; exact hasDerivAt_const _ _
  | succ m ih =>
    intro P hc
    have hfun : projectionSemigroup P =
        (fun r : ℝ => P 0 + r • (1 - P 0)) * projectionSemigroup (fun i => P i.succ) := by
      funext r; rfl
    have hA : HasDerivAt (fun r : ℝ => P 0 + r • (1 - P 0)) (1 - P 0) 0 := by
      have := ((hasDerivAt_id (0:ℝ)).smul_const (1 - P 0)).const_add (P 0)
      simpa using this
    have ht := ih (fun i => P i.succ) (fun i j => hc i.succ j.succ)
    rw [hfun]
    refine (hA.mul ht).congr_deriv ?_
    symm
    simp only [zero_smul, add_zero]
    rw [projectionSemigroup_zero]
    have e0 : (1 - P 0) * projectionSubset P (fun j => decide (j ≠ 0)) =
        (1 - P 0) * projectionProduct (fun i => P i.succ) := by
      simp [projectionSubset, projectionProduct]
    have e1 : ∀ k : Fin m, (1 - P k.succ) * projectionSubset P (fun j => decide (j ≠ k.succ)) =
        P 0 * ((1 - P k.succ) * projectionSubset (fun i => P i.succ) (fun j => decide (j ≠ k))) := by
      intro k
      have hcomm : Commute (P 0) (1 - P k.succ) := (Commute.one_right _).sub_right (hc 0 k.succ)
      rw [← mul_assoc, hcomm.eq, mul_assoc]
      congr 1
      simp [projectionSubset, projectionProduct, (Fin.succ_ne_zero k).symm]
    rw [projectionLinearCoefficient, Fin.sum_univ_succ, e0]
    simp only [e1, projectionLinearCoefficient, Finset.mul_sum]

theorem solution {m : ℕ} (P : Fin m → Y →L[ℝ] Y)
    (hc : ∀ i j, Commute (P i) (P j)) :
    HasDerivAt (projectionSemigroup P) (projectionLinearCoefficient P) 0 := by
  exact h50c_deriv m P hc

