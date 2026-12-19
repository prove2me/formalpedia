-- Prove2me | solution 1 for P08_LongRingInvariant
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T21:37:58.11118+00:00
-- url     : https://prove2.me/submissions/d54d51ef-3796-4cf3-a8bb-44a184c83387

import Definitions.hex_14.hex_f8.Def_P08_LongRingInvariantModel

namespace LongRing

theorem preserve {n r t : Nat} (hn : 3*r+2*t+1 ≤ n)
    {a b : State} (step : Step n r t a b) (ha : inv r t a) : inv r t b := by
  obtain ⟨cap, low⟩ := ha
  cases step with
  | unit same guard =>
    constructor
    · intro x hx
      by_cases he : x = 0
      · omega
      · exact cap x ((same x he).mpr hx)
    · rintro ⟨x,hx⟩
      by_cases he : x = 0
      · exact ⟨x,hx,by omega⟩
      · have hc := cap x ((same x he).mpr hx)
        have hg := guard x he hx
        unfold near at hg
        exact ⟨x,hx,by omega⟩
  | arc u v tail forward same guard =>
    have hu := cap u tail
    have huv : u < v ∧ v ≤ u+t := by omega
    constructor
    · intro x hx
      by_cases he : x = v
      · subst x
        obtain ⟨g,hg,hgr⟩ := low ⟨u,tail⟩
        apply Classical.byContradiction
        intro hv
        have hg_ne : g ≠ v := by omega
        have hh := guard g hg_ne hg
        unfold near at hh
        omega
      · exact cap x ((same x he).mpr hx)
    · intro _
      obtain ⟨g,hg,hgr⟩ := low ⟨u,tail⟩
      by_cases he : g = v
      · exact ⟨u,(same u (by omega)).mp tail,by omega⟩
      · exact ⟨g,(same g he).mp hg,hgr⟩

theorem reachable {n r t : Nat} (hn : 3*r+2*t+1 ≤ n)
    {s : State} (hr : Reach n r t s) : inv r t s := by
  induction hr with
  | start => exact ⟨by simp,by simp⟩
  | step _ h ih => exact preserve hn h ih

theorem cannotGround {n r t D : Nat} (hn : 3*r+2*t+1 ≤ n)
    (hD : 2*r < D) {s : State} (hr : Reach n r t s)
    (hmem : s D) (hg : ∀ x, x ≠ D → s x → near n r D x) : False := by
  obtain ⟨cap,low⟩ := reachable hn hr
  have hc := cap D hmem
  obtain ⟨g,hgmem,hgr⟩ := low ⟨D,hmem⟩
  have hh := hg g (by omega) hgmem
  unfold near at hh
  omega

end LongRing

theorem solution : LongRing.Statement := by
  intro n r t hn
  refine ⟨?_, ?_, ?_⟩
  · intro a b step ha
    exact LongRing.preserve hn step ha
  · intro s hr
    exact LongRing.reachable hn hr
  · intro D hD s hr hmem hg
    exact LongRing.cannotGround hn hD hr hmem hg
