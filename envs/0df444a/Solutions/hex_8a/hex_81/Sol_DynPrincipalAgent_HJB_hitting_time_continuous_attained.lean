-- Prove2me | solution 1 for DynPrincipalAgent.HJB.hitting_time_continuous_attained
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T20:19:31.860861+00:00
-- url     : https://prove2.me/submissions/acf759b0-bd7e-4117-aa06-a022089c7bf5

import Mathlib

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace DynPrincipalAgent.HJB
namespace HitA

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- A path continuous on `[t, T']` lies in `(-∞, 0]` at its first entrance time into `(-∞, 0]`,
provided that time is before `T'`. -/
lemma hit_attained_le {Y : ℝ≥0 → Ω → ℝ} {t T' : ℝ≥0} (htT : t ≤ T') {ω : Ω}
    (hc : ContinuousOn (fun s => Y s ω) (Icc t T')) (hlt : hittingBtwn Y (Iic 0) t T' ω < T') :
    Y (hittingBtwn Y (Iic 0) t T' ω) ω ≤ 0 := by
  set h := hittingBtwn Y (Iic 0) t T' ω with hh
  have hth : t ≤ h := le_hittingBtwn htT ω
  by_contra hpos
  push_neg at hpos
  have hcw := hc h ⟨hth, hlt.le⟩
  have hpre : (fun s => Y s ω) ⁻¹' Ioi 0 ∈ 𝓝[Icc t T'] h := hcw (Ioi_mem_nhds hpos)
  obtain ⟨U, hUo, hhU, hUsub⟩ := mem_nhdsWithin.1 hpre
  obtain ⟨u, hu, hUu⟩ := mem_nhdsGE_iff_exists_Ico_subset.1
    (mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hhU) : U ∈ 𝓝[≥] h)
  have hc' : h < min u T' := lt_min hu hlt
  obtain ⟨j, hj, hjs⟩ := (hittingBtwn_lt_iff (min u T') (min_le_right _ _)).1 hc'
  have hjT : j ≤ T' := hj.2.le.trans (min_le_right _ _)
  have hhj : h ≤ j := hittingBtwn_le_of_mem hj.1 hjT hjs
  have hjU : j ∈ U := hUu ⟨hhj, hj.2.trans_le (min_le_left _ _)⟩
  have := hUsub ⟨hjU, hj.1, hjT⟩
  exact absurd (mem_Iic.1 hjs) (not_le.2 this)

end HitA
end DynPrincipalAgent.HJB

open DynPrincipalAgent.HJB in
theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {Y : ℝ≥0 → Ω → ℝ} {t T' : ℝ≥0} (htT : t ≤ T') {ω : Ω}
    (hc : ContinuousOn (fun s => Y s ω) (Icc t T')) (hlt : hittingBtwn Y (Iic 0) t T' ω < T') :
    Y (hittingBtwn Y (Iic 0) t T' ω) ω ≤ 0 :=
  DynPrincipalAgent.HJB.HitA.hit_attained_le htT hc hlt
