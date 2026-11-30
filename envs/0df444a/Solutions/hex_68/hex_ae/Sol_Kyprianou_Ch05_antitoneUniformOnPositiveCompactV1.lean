-- Prove2me | solution 1 for Kyprianou.Ch05.antitoneUniformOnPositiveCompactV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:51:11.288794+00:00
-- url     : https://prove2.me/submissions/6c536d8b-223f-42da-bbfe-538aa7f8ad0e

import Theorems.hex_d1.hex_06.Thm_Kyprianou_Ch05_positiveContinuityBracketV1
import Theorems.hex_1c.hex_89.Thm_Kyprianou_Ch05_antitoneBracketErrorV1
import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Pointwise convergence of antitone functions to a continuous limit is uniform on positive compact sets. -/
theorem solution {I : Type} (l : Filter I) (F : I → Real → Real) (g : Real → Real)
    (K : Set Real) (hK : IsCompact K) (hKp : K ⊆ Ioi 0)
    (hg : ContinuousOn g (Ioi 0))
    (hm : ∀ᶠ i in l, AntitoneOn (F i) (Ioi 0))
    (ht : ∀ x : Real, 0 < x → Tendsto (fun i => F i x) l (nhds (g x))) :
    ∀ e : Real, 0 < e → ∀ᶠ i in l, ∀ x ∈ K, |F i x-g x| < e := by
  intro e he
  let J := {p : Real × Real // 0 < p.1 ∧ 0 < p.2 ∧
    ∀ y ∈ Ioo p.1 p.2, |g p.1-g y| < e/2 ∧ |g p.2-g y| < e/2}
  let V : J → Set Real := fun j => Ioo j.1.1 j.1.2
  have hcover : K ⊆ ⋃ j : J, V j := by
    intro x hx
    obtain ⟨a,b,ha,hb,hax,hxb,hosc⟩ :=
      Kyprianou.Ch05.positiveContinuityBracketV1 g hg x (e/2) (hKp hx) (by positivity)
    exact mem_iUnion.mpr ⟨⟨(a,b),ha,hb,hosc⟩,hax,hxb⟩
  obtain ⟨S,hS⟩ := hK.elim_finite_subcover V (fun _ => isOpen_Ioo) hcover
  have hev : ∀ᶠ i in l, ∀ j ∈ S,
      |F i j.1.1-g j.1.1| < e/2 ∧ |F i j.1.2-g j.1.2| < e/2 := by
    apply (eventually_all_finset S).2
    intro j hj
    have h1 := Metric.tendsto_nhds.mp (ht _ j.2.1) (e/2) (by positivity)
    have h2 := Metric.tendsto_nhds.mp (ht _ j.2.2.1) (e/2) (by positivity)
    exact (h1.and h2).mono fun i hi => by simpa only [Real.dist_eq] using hi
  filter_upwards [hm,hev] with i hmi hi
  intro x hx
  obtain ⟨j,hj,hxj⟩ := (show ∃ j ∈ S, x ∈ V j by
    simpa only [mem_iUnion,exists_prop] using hS hx)
  have hmj : AntitoneOn (F i) (Icc j.1.1 j.1.2) :=
    hmi.mono (fun _ h => j.2.1.trans_le h.1)
  have hh := Kyprianou.Ch05.antitoneBracketErrorV1 (F i) g j.1.1 x j.1.2 (e/2)
    hxj.1.le hxj.2.le hmj (j.2.2.2 x hxj).1 (j.2.2.2 x hxj).2 (hi j hj).1 (hi j hj).2
  linarith
