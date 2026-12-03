-- Prove2me | solution 1 for DivQuotient.sublevel_convex
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-03T03:17:22.551717+00:00
-- url     : https://prove2.me/submissions/e7865d67-0efe-4f31-aa6d-484cd7fb08d9

import Mathlib
import Definitions.hex_cb.hex_0e.Def_DivQuotient_DQ
import Definitions.hex_fe.hex_ad.Def_DivQuotient_ProofObjects

open MeasureTheory Filter Topology
open DivQuotient

theorem solution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (abar : EReal) (ρ : ℝ → Lp ℝ ⊤ P → ℝ) (α : ℝ) (hα : α ∈ IndexSet abar)
    (hdec : IsDecreasingClass abar (fun β X => (ρ β X : EReal)))
    (hrc : ∀ X : Lp ℝ ⊤ P, ∀ β ∈ IndexSet abar,
      ContinuousWithinAt (fun γ => ρ γ X) (Set.Ioi β) β)
    (hPC : AxPC (DQ (n := n) abar (fun β X => (ρ β X : EReal)) α))
    (X : Fin n → Lp ℝ ⊤ P) (β : ℝ) (hβ : β ∈ IndexSet abar) :
    Convex ℝ {w : Fin n → ℝ | w ∈ stdSimplex ℝ (Fin n) ∧ rFun ρ α β X w ≤ 0} := by
  classical
  have ha : 0 < (α : EReal) := EReal.coe_pos.mpr hα.1
  obtain ⟨u, hβu, hua⟩ := EReal.exists_between_coe_real hβ.2
  have hcut (Y : Fin n → Lp ℝ ⊤ P) :
      DQ abar (fun b Z => (ρ b Z : EReal)) α Y ≤ (β : EReal) / α ↔
        ρ β (S Y) ≤ ∑ i, ρ α (Y i) := by
    let T := ∑ i, ρ α (Y i)
    have ht : (∑ i, (ρ α (Y i) : EReal)) = (T : EReal) := by
      let f : ℝ →+ EReal := ⟨⟨(↑), EReal.coe_zero⟩, EReal.coe_add⟩
      exact (map_sum f _ _).symm
    simp only [DQ, (EReal.strictMono_div_right_of_pos ha (EReal.coe_ne_top α)).le_iff_le,
      alphaStar, ht, EReal.coe_le_coe_iff]
    constructor
    · intro h
      apply le_of_tendsto (hrc (S Y) β hβ)
      filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds (EReal.coe_lt_coe_iff.mp hβu)).filter_mono
        (nhdsWithin_le_nhds : 𝓝[>] β ≤ 𝓝 β)] with γ hg hgu
      have hγ : β < γ := hg
      have hγi : γ ∈ IndexSet abar := ⟨hβ.1.trans hγ, (EReal.coe_lt_coe_iff.mpr (show γ < u from hgu)).trans hua⟩
      have hinf := (min_le_iff.mp h).resolve_left hβ.2.not_ge
      obtain ⟨b, hb⟩ := iInf_lt_iff.mp (hinf.trans_lt (EReal.coe_lt_coe_iff.mpr hγ))
      obtain ⟨hbmem, hbg⟩ := iInf_lt_iff.mp hb
      obtain ⟨hbi, hbok⟩ := hbmem
      exact (EReal.coe_le_coe_iff.mp (hdec b hbi γ hγi (EReal.coe_lt_coe_iff.mp hbg).le _)).trans hbok
    · intro h
      apply (min_le_right _ _).trans
      apply iInf₂_le β
      exact ⟨hβ, h⟩
  convert hPC X ((β : EReal)/α) using 1
  ext w
  simp only [Set.mem_setOf_eq, rFun, sub_nonpos, hcut, S]
