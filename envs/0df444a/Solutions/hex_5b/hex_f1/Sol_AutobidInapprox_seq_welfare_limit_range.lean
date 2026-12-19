-- Prove2me | solution 1 for AutobidInapprox.seq_welfare_limit_range
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:38:04.432038+00:00
-- url     : https://prove2.me/submissions/cc2e91a9-5e45-445a-915e-8a975750d802

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_13.hex_4d.Thm_AutobidInapprox_seq_opt_limit
import Theorems.hex_39.hex_fa.Thm_AutobidInapprox_seq_min_limit
import Theorems.hex_ea.hex_9e.Thm_AutobidInapprox_seq_optima_attained
import Theorems.hex_4a.hex_2a.Thm_AutobidInapprox_seq_opt_ge_equilibrium
import Theorems.hex_0f.hex_ad.Thm_AutobidInapprox_seq_min_le_equilibrium
import Theorems.hex_4c.hex_e4.Thm_AutobidInapprox_seq_poa_two

noncomputable section
open Classical Filter Topology
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (hNR : I.NoReserve) (β : ℝ) (hβ : 0 ≤ β) :
    ∃ Lmin Lmax : ℝ,
      Tendsto (fun T : ℕ => sInf {w | ∃ m x, I.IsSecondPriceSeq T β m x ∧ w = I.seqWelfare T x})
        atTop (𝓝 Lmin) ∧
      Tendsto (fun T : ℕ => sSup {w | ∃ m x, I.IsSecondPriceSeq T β m x ∧ w = I.seqWelfare T x})
        atTop (𝓝 Lmax) ∧
      Lmin ≤ Lmax ∧ I.optAllocWelfare ≤ 2 * Lmin + Fintype.card N * β ∧
      ∀ m x, I.IsEquilibrium m x → Lmin ≤ I.welfare x ∧ I.welfare x ≤ Lmax := by
  obtain ⟨Lm, -, hLm⟩ := (seq_min_limit I hV hNR β hβ).2
  obtain ⟨Lp, -, hLp⟩ := (seq_opt_limit I hV hNR β hβ).2
  set W : ℕ → Set ℝ := fun T => {w | ∃ m x, I.IsSecondPriceSeq T β m x ∧ w = I.seqWelfare T x}
    with hW
  -- for each T ≥ 1, the min and max are attained
  have key : ∀ T : ℕ, 1 ≤ T →
      sInf (W T) ≤ sSup (W T) ∧ I.optAllocWelfare ≤ 2 * sInf (W T) + Fintype.card N * β := by
    intro T hT
    obtain ⟨-, -, ⟨m₁, x₁, h₁, hmax⟩, ⟨m₀, x₀, h₀, hmin⟩⟩ :=
      seq_optima_attained I hV hNR T hT β hβ
    have hsup : sSup (W T) = I.seqWelfare T x₁ :=
      IsGreatest.csSup_eq ⟨⟨m₁, x₁, h₁, rfl⟩, by
        rintro w ⟨m', x', h', rfl⟩; exact hmax m' x' h'⟩
    have hinf : sInf (W T) = I.seqWelfare T x₀ :=
      IsLeast.csInf_eq ⟨⟨m₀, x₀, h₀, rfl⟩, by
        rintro w ⟨m', x', h', rfl⟩; exact hmin m' x' h'⟩
    refine ⟨?_, ?_⟩
    · rw [hsup, hinf]; exact hmax m₀ x₀ h₀
    · rw [hinf]; exact seq_poa_two I hV.1 T β m₀ x₀ h₀
  have ev : ∀ᶠ T : ℕ in atTop, 1 ≤ T := eventually_ge_atTop 1
  refine ⟨Lm, Lp, hLm, hLp, ?_, ?_, ?_⟩
  · exact le_of_tendsto_of_tendsto hLm hLp (ev.mono fun T hT => (key T hT).1)
  · have hlim : Tendsto (fun T => 2 * sInf (W T) + Fintype.card N * β) atTop
        (𝓝 (2 * Lm + Fintype.card N * β)) :=
      (hLm.const_mul 2).add_const _
    exact ge_of_tendsto hlim (ev.mono fun T hT => (key T hT).2)
  · intro m x heq
    constructor
    · exact le_of_tendsto hLm (ev.mono fun T hT =>
        (seq_min_le_equilibrium I hV hNR T hT β hβ m x heq).2)
    · exact ge_of_tendsto hLp (ev.mono fun T hT =>
        (seq_opt_ge_equilibrium I hV hNR T hT β hβ m x heq).2)
