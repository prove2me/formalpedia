-- Prove2me | solution 1 for Kyprianou.Ch02.bvLevyBVCadlagPositiveJumpsSummableV1
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-13T01:10:54.227859+00:00
-- url     : https://prove2.me/submissions/c81557d9-6f5e-48d7-ac32-e9c3f2174d01

import Mathlib
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    (X : ℝ≥0 → ℝ)
    (hBV : LocallyBoundedVariationOn X Set.univ)
    (hCad : ProbabilityTheory.IsCadlag X)
    (t : ℝ≥0) :
    Summable fun s : Set.Ioc (0 : ℝ≥0) t =>
      max (X s.1 - Filter.limUnder (nhdsWithin s.1 (Set.Iio s.1)) X) 0 := by
  obtain ⟨p, q, hp, hq, hpq⟩ := hBV.exists_monotoneOn_sub_monotoneOn
  rw [monotoneOn_univ] at hp hq
  set F := hp.stieltjesFunction with hF
  have hsum : Summable fun s : Set.Ioc (0 : ℝ≥0) t => (F.measure {s.1}).toReal := by
    apply ENNReal.summable_toReal
    refine ne_of_lt (lt_of_le_of_lt ?_ (measure_Ioc_lt_top (μ := F.measure) (a := 0) (b := t)))
    refine (tsum_meas_le_meas_iUnion_of_disjoint F.measure
      (fun u => measurableSet_singleton _) ?_).trans (measure_mono ?_)
    · intro a b hab
      simp only [Function.onFun, disjoint_singleton]
      exact fun h => hab (Subtype.ext h)
    · intro x hx
      simp only [mem_iUnion, mem_singleton_iff] at hx
      obtain ⟨u, rfl⟩ := hx
      exact u.2
  refine Summable.of_nonneg_of_le (fun s => le_max_right _ _) ?_ hsum
  rintro ⟨s, hs0, hst⟩
  have hne : (𝓝[<] s).NeBot := by
    obtain ⟨u, -, hu, hlim⟩ := exists_seq_strictMono_tendsto' hs0
    have : Tendsto u atTop (𝓝[<] s) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall fun n => (hu n).2⟩
    exact this.neBot
  obtain ⟨-, l, hl⟩ := hCad s
  have hlim : Filter.limUnder (nhdsWithin s (Set.Iio s)) X = l := hl.limUnder_eq
  have hpl := hp.tendsto_leftLim s
  have hql := hq.tendsto_leftLim s
  have hl' : l = Function.leftLim p s - Function.leftLim q s := by
    have : Tendsto X (𝓝[<] s) (𝓝 (Function.leftLim p s - Function.leftLim q s)) := by
      rw [hpq]; exact hpl.sub hql
    exact tendsto_nhds_unique hl this
  have hFl : Function.leftLim F s = Function.leftLim p s := leftLim_rightLim hpl
  have hms : F.measure {s} = ENNReal.ofReal (Function.rightLim p s - Function.leftLim p s) := by
    rw [StieltjesFunction.measure_singleton, hFl]; rfl
  have h1 : p s ≤ Function.rightLim p s := hp.le_rightLim le_rfl
  have h2 : Function.leftLim q s ≤ q s := hq.leftLim_le le_rfl
  have h3 : Function.leftLim p s ≤ p s := hp.leftLim_le le_rfl
  show max (X s - Filter.limUnder (nhdsWithin s (Set.Iio s)) X) 0 ≤ (F.measure {s}).toReal
  rw [hms, ENNReal.toReal_ofReal (by linarith), hlim, hl', hpq]
  simp only [Pi.sub_apply]
  exact max_le (by linarith) (by linarith)
