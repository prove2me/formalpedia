-- Prove2me | solution 1 for DivQuotient.ec1_e
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-03T02:37:36.506641+00:00
-- url     : https://prove2.me/submissions/3e6c98e3-f370-4169-b220-15176a9a97a0

import Mathlib
import Definitions.hex_fe.hex_ad.Def_DivQuotient_ProofObjects

open MeasureTheory Filter Topology DivQuotient

private theorem const_mono' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a b : ℝ} (h : a ≤ b) : Lp.const ⊤ P a ≤ Lp.const ⊤ P b := by
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [Lp.coeFn_const (p := ⊤) (μ := P) (c := a),
    Lp.coeFn_const (p := ⊤) (μ := P) (c := b)] with x ha hb
  simpa only [ha, hb, Function.const_apply] using h

private theorem gap_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B : Lp ℝ ⊤ P} {c : ℝ} (hc : 0 ≤ c)
    (h : A - Lp.const ⊤ P c ≤ B) : ‖Lp.posPart (A - B)‖ ≤ c := by
  have hle : A - B ≤ Lp.const ⊤ P c := by
    rw [sub_le_iff_le_add] at h ⊢
    rwa [add_comm]
  have bound : ∀ᵐ x ∂P, ‖Lp.posPart (A - B) x‖ ≤ c := by
    filter_upwards [(Lp.coeFn_le _ _).mpr hle, Lp.coeFn_const (p := ⊤) (μ := P) (c := c),
      Lp.coeFn_posPart (A - B)] with x hx hcx hp
    rw [hp, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    apply max_le _ hc
    simpa only [hcx, Function.const_apply] using hx
  simpa using Lp.norm_le_of_ae_bound hc bound

theorem solution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (φ : Lp ℝ ⊤ P → ℝ) (hφ : IsMCP φ) (D : (Fin n → Lp ℝ ⊤ P) → EReal)
    (hNonneg : AxNonneg D) (hLI : AxLI D) (hSI : AxSI D) (hR : AxR φ D) (hN : AxN φ D)
    (hC : AxCLsc φ D) (X : Fin n → Lp ℝ ⊤ P) :
    Tendsto (fun c : ℝ => Rmap φ D (S (phiCenter φ X) - Lp.const ⊤ P c)) (𝓝[>] 0)
      (𝓝 (Rmap φ D (S (phiCenter φ X)))) := by
  classical
  let A := S (phiCenter φ X)
  have monoR : Monotone (Rmap φ D) := fun _ _ h =>
    le_iInf₂ (fun W hW => iInf₂_le W (h.trans hW))
  have hDX (W : Fin n → Lp ℝ ⊤ P) : D (phiCenter φ W) = D W := by
    unfold phiCenter
    simpa only [sub_eq_add_neg, map_neg] using hLI W (fun i => -φ (W i))
  have hc (Z : Lp ℝ ⊤ P) : φ (Z - Lp.const ⊤ P (φ Z)) = 0 := by
    simpa [sub_eq_add_neg] using hφ.2.1 Z (-φ Z)
  have hA : Rmap φ D A ≤ D X := by unfold Rmap; apply iInf₂_le X; exact le_rfl
  apply tendsto_order.mpr
  constructor
  · intro d hd
    obtain ⟨b, hdb, hb⟩ := exists_between hd
    let u (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
    have hu (k : ℕ) : 0 < u k := by dsimp [u]; positivity
    have step : ∃ k, d < Rmap φ D (A - Lp.const ⊤ P (u k)) := by
      by_contra! hn
      have witnesses (k : ℕ) : ∃ W, A - Lp.const ⊤ P (u k) ≤ S (phiCenter φ W) ∧ D W < b := by
        have h := (hn k).trans_lt hdb
        unfold Rmap at h
        obtain ⟨W, hw⟩ := iInf_lt_iff.mp h
        obtain ⟨hW, hbW⟩ := iInf_lt_iff.mp hw
        exact ⟨W, hW, hbW⟩
      choose W hW hw using witnesses
      have hlim : Tendsto (fun k => ‖Lp.posPart (A - S (phiCenter φ (W k)))‖)
          atTop (𝓝 0) :=
        squeeze_zero (fun _ => norm_nonneg _) (fun k => gap_bound (hu k).le (hW k))
          tendsto_one_div_add_atTop_nhds_zero_nat
      have he := hC (fun k => phiCenter φ (W k)) (phiCenter φ X)
        (fun k i => (hc _).trans (hc _).symm) hlim b (by rw [hDX]; exact hb.trans_le hA)
      obtain ⟨k, hk⟩ := he.exists
      exact (hw k).not_ge (hk.le.trans_eq (hDX _))
    obtain ⟨k, hk⟩ := step
    filter_upwards [(gt_mem_nhds (hu k)).filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)] with c hc'
    exact hk.trans_le (monoR (sub_le_sub_left (const_mono' (le_of_lt (show c < u k from hc'))) A))
  · intro d hd
    filter_upwards [self_mem_nhdsWithin] with c hc'
    have hz : 0 ≤ Lp.const ⊤ P c := by
      simpa using (const_mono' (P := P) (le_of_lt (show 0 < c from hc')))
    exact (monoR (sub_le_self A hz)).trans_lt hd
