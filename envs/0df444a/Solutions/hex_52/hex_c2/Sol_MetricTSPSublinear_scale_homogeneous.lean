-- Prove2me | solution 1 for MetricTSPSublinear.scale_homogeneous
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:06:51.523536+00:00
-- url     : https://prove2.me/submissions/a7840c26-3d11-4b63-ac57-5c21380abef9

import Definitions.hex_fa.hex_29.Def_MetricTSP_model
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP
import Mathlib.Data.Real.Pointwise

open MetricTSPSublinear in
theorem solution {n : ℕ} (d : Fin n → Fin n → ℝ) (lam : ℝ) (hlam : 0 ≤ lam)
    (S : Finset (Fin n)) :
    DoublingMST.mstWeight (fun u v => lam * d u v) = lam * DoublingMST.mstWeight d ∧
      cutLP (fun u v => lam * d u v) S = lam * cutLP d S ∧
      MetricTSP.tspOpt (fun u v => lam * d u v) = lam * MetricTSP.tspOpt d := by
  classical
  have hec : ∀ e, DoublingMST.edgeCost (fun u v => lam * d u v) e = lam * DoublingMST.edgeCost d e := by
    intro e
    induction e with
    | _ a b =>
      show min (lam * d a b) (lam * d b a) = lam * min (d a b) (d b a)
      rw [mul_min_of_nonneg _ _ hlam]
  refine ⟨?_, ?_, ?_⟩
  · unfold DoublingMST.mstWeight
    rw [← smul_eq_mul, ← Real.sInf_smul_of_nonneg hlam]
    congr 1
    ext w
    simp only [Set.mem_setOf_eq, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨T, hT, rfl⟩
      refine ⟨_, ⟨T, hT, rfl⟩, ?_⟩
      unfold DoublingMST.treeWeight
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun e _ => (hec e).symm)
    · rintro ⟨_, ⟨T, hT, rfl⟩, rfl⟩
      refine ⟨T, hT, ?_⟩
      unfold DoublingMST.treeWeight
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun e _ => hec e)
  · unfold cutLP
    rw [← smul_eq_mul, ← Real.sInf_smul_of_nonneg hlam]
    congr 1
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨_, ⟨x, hx, rfl⟩, ?_⟩
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun e _ => by rw [hec]; ring)
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨x, hx, ?_⟩
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun e _ => by rw [hec]; ring)
  · unfold MetricTSP.tspOpt
    rw [← smul_eq_mul, ← Real.sInf_smul_of_nonneg hlam]
    congr 1
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨π, rfl⟩
      refine ⟨_, ⟨π, rfl⟩, ?_⟩
      unfold MetricTSP.tourCost
      rw [Finset.mul_sum]
    · rintro ⟨_, ⟨π, rfl⟩, rfl⟩
      refine ⟨π, ?_⟩
      unfold MetricTSP.tourCost
      rw [Finset.mul_sum]
