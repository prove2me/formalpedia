-- Prove2me | solution 1 for BSUMM.Det.lemma_2_5_part_1
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:47:45.769644+00:00
-- url     : https://prove2.me/submissions/68c85300-c661-4dea-ab9b-34c3a2d66eb7

import Mathlib
import Definitions.hex_bb.hex_60.Def_BSUMM_Det_Setting

open BSUMM.Det
open scoped InnerProductSpace

theorem solution {K : ℕ} {n : Fin K → ℕ} {m p : ℕ} (D : Data K n m p)
    (hA : D.AssumptionA) (u : (k : Fin K) → EuclideanSpace ℝ (Fin (n k)) → Xsp K n → ℝ)
    (α : ℕ → ℝ) (x : ℕ → Xsp K n) (y : ℕ → EuclideanSpace ℝ (Fin m)) (hrun : D.IsRun u α x y) :
    ∀ r, 1 ≤ r → ∀ xbar ∈ D.Xopt (y (r + 1)),
      D.dualGap (y (r + 1)) - D.dualGap (y r) ≤
        -(α r * ⟪D.Emul (x r) - D.q, D.Emul xbar - D.q⟫_ℝ) := by
  intro r hr xbar hx
  let changeL := fun z => α r * ⟪D.Emul (x r) - D.q, D.Emul z - D.q⟫_ℝ
  have step (z : Xsp K n) : D.Lag z (y (r + 1)) = D.Lag z (y r) + changeL z := by
    unfold Data.Lag changeL
    rw [hrun.2.1 r hr, inner_add_left, real_inner_smul_left,
      ← neg_sub (D.Emul (x r)) D.q, ← neg_sub (D.Emul z) D.q, inner_neg_neg]
    abel
  -- The change in the Lagrangian is bounded above on the compact product.
  have hX : IsCompact D.Xset :=
    (PiLp.homeomorph 2 (fun k => EuclideanSpace ℝ (Fin (n k)))).isCompact_preimage.2
      (isCompact_pi_infinite hA.Xk_compact)
  have hE : Continuous D.Emul :=
    continuous_finsetSum _ fun k _ => (D.E k).continuous.comp (PiLp.continuous_apply 2 _ k)
  have hc : Continuous changeL :=
    continuous_const.mul (continuous_const.inner (hE.sub continuous_const))
  obtain ⟨M, hM⟩ := hX.bddAbove_image hc.continuousOn
  have hb : BddBelow (Set.range fun z : D.Xset => D.Lag z (y r)) := by
    refine ⟨D.Lag xbar (y (r + 1)) - M, ?_⟩
    rintro _ ⟨z, rfl⟩
    apply sub_le_iff_le_add.mpr
    exact (hx.2 z z.property).trans ((step z).le.trans
      (add_le_add le_rfl (hM ⟨z, z.property, rfl⟩)))
  have hold : D.d (y r) ≤ D.Lag xbar (y r) := ciInf_le hb ⟨xbar, hx.1⟩
  let _ : Nonempty D.Xset := ⟨⟨xbar, hx.1⟩⟩
  have hnew : D.Lag xbar (y (r + 1)) ≤ D.d (y (r + 1)) :=
    le_ciInf fun z : D.Xset => hx.2 z z.property
  unfold Data.dualGap
  rw [sub_sub_sub_cancel_left]
  refine (sub_le_sub hold hnew).trans_eq ?_
  rw [step, sub_add_eq_sub_sub, sub_self, zero_sub]
