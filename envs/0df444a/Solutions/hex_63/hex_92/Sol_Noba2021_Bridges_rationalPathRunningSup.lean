-- Prove2me | solution 1 for Noba2021.Bridges.rationalPathRunningSup
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:31:16.71136+00:00
-- url     : https://prove2.me/submissions/74f739f5-74fe-4a48-bce5-92dfec77c269

import Definitions.hex_80.hex_e4.Def_LevyExtrema_SBA_runSup
import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (Y : ℝ≥0 → ℝ) (T : ℝ≥0)
    (hrω : ∀ t, ContinuousWithinAt Y (Ici t) t)
    (hbω : BddAbove ((fun s => |Y s|) '' Icc 0 T)) :
    ((⨆ q : ℚ, ENNReal.ofReal (|Y (min T (Real.toNNReal (q : ℝ)))|))).toReal =
      LevyExtrema.SBA.runSup (fun s => |Y s|) T := by
  let Q (q : ℚ) : ℝ≥0 := min T (Real.toNNReal (q : ℝ))
  let G : ℝ≥0∞ := ⨆ q : ℚ, ENNReal.ofReal (|Y (Q q)|)
  change G.toReal = _
  let S := (fun s => |Y s|) '' Icc 0 T
  let d := sSup S
  have hQ (q : ℚ) : Q q ∈ Icc 0 T := ⟨bot_le,min_le_left _ _⟩
  have hd : 0 ≤ d := (abs_nonneg _).trans (le_csSup hbω ⟨0,⟨bot_le,bot_le⟩,rfl⟩)
  have hle : G ≤ ENNReal.ofReal d := by
    exact iSup_le (fun q => ENNReal.ofReal_le_ofReal (le_csSup hbω ⟨Q q,hQ q,rfl⟩))
  have hf : G ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hqle (q : ℚ) : |Y (Q q)| ≤ (G).toReal := by
    simpa [abs_nonneg] using ENNReal.toReal_mono hf
      (le_iSup (fun q : ℚ => ENNReal.ofReal (|Y (Q q)|)) q)
  have hdle : d ≤ (G).toReal := by
    refine csSup_le ⟨_,⟨0,⟨bot_le,bot_le⟩,rfl⟩⟩ ?_
    rintro z ⟨s,hs,rfl⟩
    by_cases hst : s = T
    · obtain ⟨n,hn⟩ := exists_nat_ge (T : ℝ)
      have hqt : Q (n : ℚ) = T := by
        apply min_eq_left
        apply NNReal.coe_le_coe.mp
        simpa [Real.coe_toNNReal _ (show (0:ℝ) ≤ (n:ℚ) by positivity)] using hn
      simpa only [hqt,hst] using hqle (n : ℚ)
    · have hlt : s < T := hs.2.lt_of_ne hst
      by_contra! h
      have hh : ∀ᶠ u in 𝓝[Ici s] s, (G).toReal < |Y u| :=
        (hrω s).abs.tendsto.eventually (lt_mem_nhds h)
      obtain ⟨e,he,hball⟩ := Metric.mem_nhdsWithin_iff.mp hh
      have hltr : (s : ℝ) < min (s+e) (T : ℝ) :=
        lt_min (lt_add_of_pos_right _ he) (by exact_mod_cast hlt)
      obtain ⟨q,hlo,hhi⟩ := exists_rat_btwn hltr
      have hq0 : 0 ≤ (q : ℝ) := s.coe_nonneg.trans hlo.le
      have hqt : (Q q : ℝ) = (q : ℝ) := by
        rw [show Q q = Real.toNNReal (q : ℝ) from min_eq_right (by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq0]
          exact hhi.le.trans (min_le_right _ _))]
        exact Real.coe_toNNReal _ hq0
      have hqs : s ≤ Q q := by rw [← NNReal.coe_le_coe,hqt]; exact hlo.le
      have hdist : dist (Q q) s < e := by
        rw [NNReal.dist_eq,hqt,abs_of_nonneg (sub_nonneg.mpr hlo.le)]
        have hm := hhi.trans_le (min_le_left _ _)
        linarith
      exact (not_lt_of_ge (hqle q)) (hball ⟨hdist,hqs⟩)
  have hu : (G).toReal ≤ d := by
    simpa [hd] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  exact le_antisymm hu hdle
