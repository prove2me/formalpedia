-- Prove2me | solution 1 for DivQuotient.remark_EC_1
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-03T03:17:16.655968+00:00
-- url     : https://prove2.me/submissions/0e255a97-3a39-4c5e-90b1-0aeea2d54392

import Mathlib
import Definitions.hex_fe.hex_ad.Def_DivQuotient_ProofObjects

open MeasureTheory Filter Topology
open DivQuotient

theorem solution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (φ : Lp ℝ ⊤ P → ℝ) (hφ : IsMCP φ) (D : (Fin n → Lp ℝ ⊤ P) → EReal)
    (hNonneg : AxNonneg D) (hLI : AxLI D) (hSI : AxSI D) (hR : AxR φ D) (hN : AxN φ D)
    (hC : AxCLsc φ D) (X : Lp ℝ ⊤ P) (β : ℝ) (hβ : 0 < β) :
    Tendsto (fun γ : ℝ => rhoBeta φ D γ X) (𝓝[>] β) (𝓝 (rhoBeta φ D β X)) := by
  have monoR : Monotone (Rmap φ D) := fun _ _ h =>
    le_iInf₂ fun W hW => iInf₂_le W (h.trans hW)
  have cm {a b : ℝ} (hab : a ≤ b) : Lp.const ⊤ P a ≤ Lp.const ⊤ P b := by
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [Lp.coeFn_const (p := ⊤) (μ := P) (c := a),
      Lp.coeFn_const (p := ⊤) (μ := P) (c := b)] with x ha hb
    simpa only [ha, hb, Function.const_apply] using hab
  apply tendsto_order.mpr
  constructor
  · intro d hd
    obtain ⟨m, hdm, hm⟩ := EReal.exists_between_coe_real hd
    have hfail : (β : EReal) < Rmap φ D (X - Lp.const ⊤ P m) := by
      apply lt_of_not_ge
      intro h
      exact hm.not_ge (by unfold rhoBeta; apply iInf₂_le m; exact h)
    obtain ⟨γ, hβγ, hγ⟩ := EReal.exists_between_coe_real hfail
    filter_upwards [(gt_mem_nhds (EReal.coe_lt_coe_iff.mp hβγ)).filter_mono
      (nhdsWithin_le_nhds : 𝓝[>] β ≤ 𝓝 β)] with t ht
    apply hdm.trans_le
    apply le_iInf₂
    intro a ha
    apply EReal.coe_le_coe_iff.mpr
    by_contra! ham
    have h := monoR (sub_le_sub_left (cm ham.le) X)
    exact hγ.not_ge (((h.trans (show Rmap φ D _ ≤ (t : EReal) from ha)).trans
      (EReal.coe_le_coe_iff.mpr (le_of_lt (show t < γ from ht)))))
  · intro d hd
    filter_upwards [self_mem_nhdsWithin] with t ht
    apply lt_of_le_of_lt _ hd
    apply le_iInf₂
    intro a ha
    unfold rhoBeta
    apply iInf₂_le a
    exact (show Rmap φ D _ ≤ (β : EReal) from ha).trans
      (EReal.coe_le_coe_iff.mpr (le_of_lt (show β < t from ht)))
