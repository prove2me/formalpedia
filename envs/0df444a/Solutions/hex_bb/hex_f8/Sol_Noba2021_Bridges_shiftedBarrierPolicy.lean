-- Prove2me | solution 1 for Noba2021.Bridges.shiftedBarrierPolicy
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:06:13.313616+00:00
-- url     : https://prove2.me/submissions/7c2a01d2-2e3b-472e-bc90-2d9e036ea6c2

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_63.hex_ec.Thm_Noba2021_Bridges_initialAtomPolicyShift
import Theorems.hex_f2.hex_38.Thm_Noba2021_Bridges_addInitialAtomSingular
import Theorems.hex_d2.hex_51.Thm_Noba2021_Bridges_barrierTimeZeroClip
import Theorems.hex_3a.hex_40.Thm_Noba2021_Bridges_initialRegulatorAtom
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (a x z l r : ℝ)
    (hz : z ∈ Icc 0 a) (hl : 0 ≤ l) (hr : 0 ≤ r) (hx : x-z=l-r)
    (hU : 0 < l → z=a) (hD : 0 < r → z=0) (h0 : l=0 ∨ r=0)
    (π : Policy Ω) (hπ : IsBarrier M a z π) :
    IsBarrier M a x ⟨fun t ω => π.L t ω+l, fun t ω => π.R t ω+r⟩ := by
  let ρ : Policy Ω := ⟨fun t ω => π.L t ω+l, fun t ω => π.R t ω+r⟩
  have he (t : ℝ≥0) (ω : Ω) : reserve M x ρ t ω = reserve M z π t ω := by
    change x + M.X t ω - (π.L t ω+l) + (π.R t ω+r) =
      z + M.X t ω - π.L t ω + π.R t ω
    linarith
  have hP : IsPolicy (P:=P) (F:=F) ρ := by
    refine ⟨fun t => (hπ.1.1 t).add_const l,fun t => (hπ.1.2.1 t).add_const r,?_⟩
    filter_upwards [hπ.1.2.2] with ω hw
    obtain ⟨hml,hmr,hl0,hr0,hlc,hrc⟩ := hw
    exact ⟨fun _ _ h => add_le_add (hml h) le_rfl,fun _ _ h => add_le_add (hmr h) le_rfl,
      add_nonneg hl0 hl,add_nonneg hr0 hr,fun t => (hlc t).add continuousWithinAt_const,
      fun t => (hrc t).add continuousWithinAt_const⟩
  refine ⟨hP,?_⟩
  filter_upwards [hπ.1.2.2,hπ.2,Noba2021.Bridges.barrierTimeZeroClip M a z π hπ] with ω hp hb hclip
  have hstartL : π.L 0 ω = 0 := hclip.1.trans (max_eq_left (sub_nonpos.mpr hz.2))
  have hstartR : π.R 0 ω = 0 := hclip.2.trans (max_eq_left (neg_nonpos.mpr hz.1))
  have hs : reserve M z π 0 ω = z := by simp [reserve,hstartL,hstartR,M.levy.start_zero]
  let μ := pathMeasure (fun t => π.L t ω)
  let ν := pathMeasure (fun t => π.R t ω)
  have heL : pathMeasure (fun t => ρ.L t ω) = μ + ENNReal.ofReal l • Measure.dirac (0:ℝ) :=
    Noba2021.Bridges.initialAtomPolicyShift _ hp.1 hp.2.2.1 hp.2.2.2.2.1 l hl
  have heR : pathMeasure (fun t => ρ.R t ω) = ν + ENNReal.ofReal r • Measure.dirac (0:ℝ) :=
    Noba2021.Bridges.initialAtomPolicyShift _ hp.2.1 hp.2.2.2.1 hp.2.2.2.2.2 r hr
  have hL0 : μ {0} = 0 := by
    change pathMeasure (fun t => π.L t ω) {0} = 0
    rw [Noba2021.Bridges.initialRegulatorAtom _ hp.1 hp.2.2.1 hp.2.2.2.2.1,hstartL,ENNReal.ofReal_zero]
  have hR0 : ν {0} = 0 := by
    change pathMeasure (fun t => π.R t ω) {0} = 0
    rw [Noba2021.Bridges.initialRegulatorAtom _ hp.2.1 hp.2.2.2.1 hp.2.2.2.2.2,hstartR,ENNReal.ofReal_zero]
  have hnull (k : ℝ) (hk : 0 ≤ k) (s : Set ℝ)
      (hm : 0 < k → (0:ℝ) ∉ s) :
      (ENNReal.ofReal k • Measure.dirac (0:ℝ)) s = 0 := by
    by_cases h : k = 0
    · simp [h]
    · have hnot := hm (lt_of_le_of_ne hk (fun he => h he.symm))
      rw [Measure.smul_apply,Measure.dirac_apply]
      simp [hnot]
  refine ⟨fun t => he t ω ▸ hb.1 t,?_,?_,?_⟩
  · change pathMeasure (fun t => ρ.L t ω)
      {t : ℝ | 0 ≤ t ∧ reserve M x ρ t.toNNReal ω = a}ᶜ = 0
    rw [heL]
    simp_rw [he]
    have hn := hnull l hl {t : ℝ | 0 ≤ t ∧ reserve M z π t.toNNReal ω = a}ᶜ
      (fun h hn => hn ⟨le_rfl,by simpa [hs] using hU h⟩)
    rw [Measure.add_apply,hb.2.1,hn,zero_add]
  · change pathMeasure (fun t => ρ.R t ω)
      {t : ℝ | 0 ≤ t ∧ reserve M x ρ t.toNNReal ω = 0}ᶜ = 0
    rw [heR]
    simp_rw [he]
    have hn := hnull r hr {t : ℝ | 0 ≤ t ∧ reserve M z π t.toNNReal ω = 0}ᶜ
      (fun h hn => hn ⟨le_rfl,by simpa [hs] using hD h⟩)
    rw [Measure.add_apply,hb.2.2.1,hn,zero_add]
  · rw [heL,heR]
    rcases h0 with h|h
    · simpa [h] using
        (Noba2021.Bridges.addInitialAtomSingular ν μ (ENNReal.ofReal r) hb.2.2.2.symm hL0).symm
    · simpa [h] using
        Noba2021.Bridges.addInitialAtomSingular μ ν (ENNReal.ofReal l) hb.2.2.2 hR0
