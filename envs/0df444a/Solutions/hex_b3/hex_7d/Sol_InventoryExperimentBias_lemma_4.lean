-- Prove2me | solution 1 for InventoryExperimentBias.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:55:28.980405+00:00
-- url     : https://prove2.me/submissions/e0fd1ee8-045e-4fde-8dd1-f7b70513252b

import Definitions.hex_a3.hex_28.Def_InventoryExperimentBias_ScenarioTwoAffine

open InventoryExperimentBias MeasureTheory Filter Topology

universe u

private lemma total_pos {N T : ℕ} (M : System N T) (n : Fin N) : 0 < M.totalMargin n :=
  add_pos_of_pos_of_nonneg (sub_pos.mpr (M.price_gt_cost n)) (M.holdingCost_nonneg n)

private lemma support_ae {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {m a : ℝ} (h : HasUniformLaw P X m a) : ∀ᵐ ω ∂P, m - a ≤ X ω := by
  apply ae_of_ae_map h.1.aemeasurable (p := fun x => m - a ≤ x)
  rw [h.2, uniformMeasure, ae_iff, Measure.smul_apply]
  have hs : ∀ᵐ x ∂volume.restrict (Set.Icc (m - a) (m + a)), m - a ≤ x :=
    (ae_restrict_mem measurableSet_Icc).mono fun _ hx => hx.1
  rw [ae_iff] at hs
  rw [hs, smul_zero]

private lemma envelope_capacity {T : ℕ} {Ω : Type u} [MeasurableSpace Ω]
    {D : MeanFieldPrimitives T Ω} {η : ℝ} (N : ℕ) (hN : 0 < N) (t : Fin T) :
    (∑ n : Fin N, (D.trueMean n.val t + η + D.range n.val t *
      (2 * ((finiteSystem D N).criticalRatio n - (finiteSystem D N).inverseTotalMargin n *
        envelopeMultiplier D N t η) - 1))) ≤ D.capacity N := by
  let M := finiteSystem D N
  letI : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  have hp : (0:ℝ) < N := by exact_mod_cast hN
  have ha : 0 < envelopeA D N t := by
    apply mul_pos (div_pos (by norm_num) hp)
    exact Finset.sum_pos (fun n _ => mul_pos (D.range_pos _ _)
      (inv_pos.mpr (total_pos M n))) Finset.univ_nonempty
  have h := (div_le_iff₀ ha).mp (show (envelopeC D N t + η) / envelopeA D N t ≤
    envelopeMultiplier D N t η from le_max_left _ _)
  unfold envelopeC envelopeA at h
  let b := envelopeMultiplier D N t η
  have he : (∑ n : Fin N, (D.trueMean n.val t + η + D.range n.val t *
      (2 * (M.criticalRatio n - M.inverseTotalMargin n * b) - 1))) =
      (∑ n : Fin N, (D.trueMean n.val t + D.range n.val t * (2 * M.criticalRatio n - 1))) +
      N * η - b * 2 * (∑ n : Fin N, D.range n.val t * M.inverseTotalMargin n) := by
    rw [show (N:ℝ) * η = ∑ _ : Fin N, η by simp, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [he]
  field_simp at h
  dsimp [M, b]
  linarith only [h]

theorem solution {T : ℕ} (hT : 0 < T) {Omega : Type u} [MeasurableSpace Omega]
    {D : MeanFieldPrimitives T Omega} (S : ScenarioTwoData D) (eta : ℝ)
    (henv : EnvelopeConditions D eta) :
    (∀ (N : ℕ), 0 < N → ∀ (W : Assignment N T), ∀ᵐ omega ∂D.P,
      (∀ (k : Fin N) (s : Fin T) (w : Bool), |S.error w k.val s omega| ≤ eta) →
      ∀ t : Fin T,
      0 ≤ S.predictiveMultiplier N W t omega ∧
      S.predictiveMultiplier N W t omega ≤ envelopeMultiplier D N t eta ∧
      (∀ n : Fin N, envelopeMultiplier D N t eta < (finiteSystem D N).margin n)) ∧
    (∀ (N : ℕ), 0 < N → ∀ (W : Assignment N T) (n : Fin N) (t : Fin T) omega,
      (∀ (k : Fin N) (s : Fin T) (w : Bool), |S.error w k.val s omega| ≤ eta) →
      0 ≤ D.trueMean n.val t + S.error (W n t) n.val t omega - D.range n.val t) ∧
    (∀ (N : ℕ), 0 < N → ∀ (W : Assignment N T), ∀ᵐ omega ∂D.P,
      (∀ (k : Fin N) (s : Fin T) (w : Bool), |S.error w k.val s omega| ≤ eta) →
      ∀ (n : Fin N) (t : Fin T) (hnext : t.val + 1 < T),
      S.predictiveStock N W n t omega -
        S.predictiveStock N W n ⟨t.val + 1, hnext⟩ omega ≤
          D.trueMean n.val t - D.range n.val t) ∧
    ∀ (N : ℕ), 0 < N → ∀ (W : Assignment N T), ∀ᵐ omega ∂D.P,
      (∀ (k : Fin N) (s : Fin T) (w : Bool), |S.error w k.val s omega| ≤ eta) →
      ∀ (n : Fin N) (t : Fin T),
      S.predictiveStock N W n t omega =
        D.trueMean n.val t + S.error (W n t) n.val t omega + D.range n.val t *
          (2 * ((finiteSystem D N).criticalRatio n -
            (finiteSystem D N).inverseTotalMargin n * S.predictiveMultiplier N W t omega) - 1) := by
  have hs (N : ℕ) (W : Assignment N T) (n : Fin N) (t : Fin T) (ω : Omega)
      (herr : ∀ (k : Fin N) (s : Fin T) (w : Bool), |S.error w k.val s ω| ≤ eta) :
      0 ≤ D.trueMean n.val t + S.error (W n t) n.val t ω - D.range n.val t := by
    linarith only [henv.2.2.2 n.val t, (abs_le.mp (herr n t (W n t))).1]
  have main (N : ℕ) (hN : 0 < N) (W : Assignment N T) : ∀ᵐ ω ∂D.P,
      (∀ (k : Fin N) (s : Fin T) (w : Bool), |S.error w k.val s ω| ≤ eta) →
      ∀ t, S.predictiveMultiplier N W t ω ≤ envelopeMultiplier D N t eta ∧
        ∀ n : Fin N, lowerTargetEnvelope D N n.val t eta ≤ S.predictiveStock N W n t ω ∧
          S.predictiveStock N W n t ω ≤ upperTargetEnvelope D n.val t eta ∧
          S.predictiveStock N W n t ω = D.trueMean n.val t + S.error (W n t) n.val t ω +
            D.range n.val t * (2 * ((finiteSystem D N).criticalRatio n -
              (finiteSystem D N).inverseTotalMargin n * S.predictiveMultiplier N W t ω) - 1) := by
    have hd : ∀ᵐ ω ∂D.P, ∀ (n : Fin N) (t : Fin T),
        D.trueMean n.val t - D.range n.val t ≤ D.demand n.val t ω :=
      ae_all_iff.mpr fun n => ae_all_iff.mpr fun t => support_ae (D.demandLaw n.val t)
    filter_upwards [hd] with ω hω herr
    letI : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
    let M := finiteSystem D N
    let f (t : Fin T) (n : Fin N) (x l : ℝ) := D.trueMean n.val t + x +
      D.range n.val t * (2 * (M.criticalRatio n - M.inverseTotalMargin n * l) - 1)
    have hi (n : Fin N) : 0 < M.inverseTotalMargin n := inv_pos.mpr (total_pos M n)
    have mono (t : Fin T) (n : Fin N) {x y a b : ℝ} (hx : x ≤ y) (ha : a ≤ b) :
        f t n x b ≤ f t n y a := by
      apply add_le_add (by linarith only [hx])
      apply mul_le_mul_of_nonneg_left _ (D.range_pos _ _).le
      linarith only [mul_le_mul_of_nonneg_left ha (hi n).le]
    have lo (n : Fin N) (t : Fin T) : lowerTargetEnvelope D N n.val t eta =
        f t n (-eta) (envelopeMultiplier D N t eta) := by
      dsimp [lowerTargetEnvelope, f, M, System.criticalRatio, System.margin,
        System.inverseTotalMargin, System.totalMargin, finiteSystem]
      ring
    have lop (n : Fin N) (t : Fin T) : 0 ≤ lowerTargetEnvelope D N n.val t eta := by
      rw [lo]
      have hm : envelopeMultiplier D N t eta < M.margin n := henv.2.1 N hN t n
      have hq : 0 < M.criticalRatio n - M.inverseTotalMargin n * envelopeMultiplier D N t eta := by
        unfold System.criticalRatio System.inverseTotalMargin
        rw [div_eq_mul_inv]
        linarith only [mul_lt_mul_of_pos_right hm (inv_pos.mpr (total_pos M n))]
      dsimp [f]
      linarith only [mul_pos (D.range_pos n.val t) hq, henv.2.2.2 n.val t]
    have up (t : Fin T) (n : Fin N) : f t n (S.error (W n t) n.val t ω)
        (S.predictiveMultiplier N W t ω) ≤ upperTargetEnvelope D n.val t eta := by
      have he : upperTargetEnvelope D n.val t eta = f t n eta 0 := by
        dsimp [upperTargetEnvelope, f, M, System.criticalRatio, System.margin,
          System.inverseTotalMargin, System.totalMargin, finiteSystem]
        ring
      rw [he]
      exact mono t n (abs_le.mp (herr n t _)).2 (S.multiplier_nonneg _ _ _ _)
    have hlow (n : Fin N) (t : Fin T) : lowerTargetEnvelope D N n.val t eta ≤
        upperTargetEnvelope D n.val t eta := by
      rw [lo]
      have he : upperTargetEnvelope D n.val t eta = f t n eta 0 := by
        dsimp [upperTargetEnvelope, f, M, System.criticalRatio, System.margin,
          System.inverseTotalMargin, System.totalMargin, finiteSystem]
        ring
      rw [he]
      exact mono t n (by linarith only [henv.1]) (le_max_right _ _)
    have inv (n : Fin N) (t : Fin T) : (S.run N).inventory W n t.val ω ≤
        lowerTargetEnvelope D N n.val t eta := by
      obtain ⟨k, hk⟩ := t
      induction k with
      | zero =>
        rw [(S.run_valid N).initial_zero]
        exact lop n _
      | succ k ih =>
        let s : Fin T := ⟨k, by omega⟩
        change (S.run N).inventory W n (s.val + 1) ω ≤ _
        rw [(S.run_valid N).lost_sales_transition, S.run_demand, ← S.stock_is_run, S.stock_policy]
        have hub := max_le ((ih s.isLt).trans (hlow n s)) (up s n)
        exact max_le (by linarith only [hub, hω n s, henv.2.2.1 N hN n s hk]) (lop n _)
    intro t
    have hl : S.predictiveMultiplier N W t ω ≤ envelopeMultiplier D N t eta := by
      by_contra! h
      have hp : 0 < S.predictiveMultiplier N W t ω := lt_of_le_of_lt (le_max_right _ _) h
      have ht : (∑ n, S.predictiveStock N W n t ω) <
          ∑ n, f t n eta (envelopeMultiplier D N t eta) := by
        apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        intro n _
        rw [S.stock_policy]
        apply max_lt
        · apply lt_of_le_of_lt (inv n t)
          rw [lo]
          dsimp only [f]
          linarith only [henv.1]
        · apply lt_of_le_of_lt (mono t n (abs_le.mp (herr n t (W n t))).2
            (le_refl (S.predictiveMultiplier N W t ω)))
          dsimp only [f]
          apply add_lt_add_right
          apply mul_lt_mul_of_pos_left _ (D.range_pos _ _)
          linarith only [mul_lt_mul_of_pos_left h (hi n)]
      have hcap := ht.trans_le (envelope_capacity (D := D) (η := eta) N hN t)
      exact (mul_pos hp (sub_pos.mpr hcap)).ne' (S.complementary_slackness N W t ω)
    refine ⟨hl, fun n => ?_⟩
    have hle : lowerTargetEnvelope D N n.val t eta ≤ f t n (S.error (W n t) n.val t ω)
        (S.predictiveMultiplier N W t ω) := by
      rw [lo]
      exact mono t n (abs_le.mp (herr n t _)).1 hl
    rw [S.stock_policy, max_eq_right ((inv n t).trans hle)]
    exact ⟨hle, up t n, rfl⟩
  refine ⟨?_, fun N _ W n t ω => hs N W n t ω, ?_, ?_⟩
  · intro N hN W
    filter_upwards [main N hN W] with ω h herr t
    exact ⟨S.multiplier_nonneg _ _ _ _, (h herr t).1, henv.2.1 N hN t⟩
  · intro N hN W
    filter_upwards [main N hN W] with ω h herr n t ht
    exact (sub_le_sub ((h herr t).2 n).2.1 ((h herr ⟨t.val+1,ht⟩).2 n).1).trans
      (henv.2.2.1 N hN n t ht)
  · intro N hN W
    filter_upwards [main N hN W] with ω h herr n t
    exact ((h herr t).2 n).2.2
