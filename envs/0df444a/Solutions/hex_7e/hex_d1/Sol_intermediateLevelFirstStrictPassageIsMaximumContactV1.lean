-- Prove2me | solution 1 for intermediateLevelFirstStrictPassageIsMaximumContactV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T21:32:14.893155+00:00
-- url     : https://prove2.me/submissions/f01130ca-de64-4559-bb9a-39efea7913b2

import Mathlib.Topology.Instances.NNReal.Lemmas
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
open Set Filter Kyprianou.Ch06
open scoped NNReal Topology
set_option autoImplicit false

/-- For a level strictly between two running-max values, its first
strict-passage time is after the earlier endpoint, before the later
endpoint, and a genuine maximum contact. The path itself may only
equal the chosen level at the first-passage time. -/
theorem solution
    {Ω : Type} (X : NNReal → Ω → ℝ) (w : Ω)
    (hR : ∀ t : NNReal, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (hB : ∀ t : NNReal, BddAbove ((fun u => X u w) '' Icc 0 t))
    (a b : NNReal) (c : ℝ)
    (hac : runningMaximum X a w < c) (hcb : c < runningMaximum X b w) :
    let t := sInf {u : NNReal | c < X u w}
    a < t ∧ t ≤ b ∧ c ≤ X t w ∧ X t w = runningMaximum X t w := by
  dsimp only
  let E : Set NNReal := {u | c < X u w}
  let t := sInf E
  have hNb : ((fun u => X u w) '' Icc 0 b).Nonempty :=
    ⟨X 0 w,0,⟨le_rfl,zero_le⟩,rfl⟩
  obtain ⟨_,⟨v,hv,rfl⟩,hcv⟩ := exists_lt_of_lt_csSup hNb hcb
  have he : E.Nonempty := ⟨v,hcv⟩
  have hd : BddBelow E := ⟨0,fun _ _ => zero_le⟩
  have htB : t ≤ b := (csInf_le hd (show v ∈ E from hcv)).trans hv.2
  have hPrior (u : NNReal) (hu : u < t) : X u w ≤ c := by
    apply le_of_not_gt
    intro hn
    exact (not_lt_of_ge (csInf_le hd (show u ∈ E from hn))) hu
  have hAt : c ≤ X t w := by
    by_contra! hlt
    have hE : {u | X u w < c} ∈ 𝓝[≥] t := (hR t) (Iio_mem_nhds hlt)
    obtain ⟨d,htd,hdd⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hE
    obtain ⟨s,hs,hsd⟩ := exists_lt_of_csInf_lt he htd
    have hsmall : X s w < c := hdd ⟨csInf_le hd hs,hsd⟩
    change c < X s w at hs
    exact (not_lt_of_ge hsmall.le) hs
  have htA : a < t := by
    by_contra! ht
    have hx := le_csSup (hB a)
      (show X t w ∈ (fun u => X u w) '' Icc 0 a from ⟨t,⟨zero_le,ht⟩,rfl⟩)
    exact (not_lt_of_ge (hAt.trans hx)) hac
  refine ⟨htA,htB,hAt,le_antisymm ?_ ?_⟩
  · exact le_csSup (hB t) ⟨t,⟨zero_le,le_rfl⟩,rfl⟩
  · apply csSup_le (show ((fun u => X u w) '' Icc 0 t).Nonempty from
      ⟨X t w,t,⟨zero_le,le_rfl⟩,rfl⟩)
    rintro _ ⟨u,hu,rfl⟩
    rcases hu.2.lt_or_eq with hh|hh
    · exact (hPrior u hh).trans hAt
    · rw [hh]
