-- Prove2me | solution 1 for MindUpload.SevereAgreement.exactSevereDisagreement
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T23:30:24.90493+00:00
-- url     : https://prove2.me/submissions/18cf1ce1-a384-41ba-8565-fad6ddb145c2

import Mathlib.Tactic.Ring
set_option autoImplicit false

namespace MindUpload.SevereAgreement

theorem main
    (n r0 r1 r2 c0 c1 c2 T L : ℤ)
    (hr : r0+r1+r2=n) (hc : c0+c1+c2=n) :
    let M := n-T
    let lo (r c : ℤ) := max 0 ((r+c-M+1)/2)
    (∃ d0 d1 d2 x01 x02 x10 x12 x20 x21 : ℤ,
      0 ≤ d0 ∧ 0 ≤ d1 ∧ 0 ≤ d2 ∧
      0 ≤ x01 ∧ 0 ≤ x02 ∧ 0 ≤ x10 ∧ 0 ≤ x12 ∧ 0 ≤ x20 ∧ 0 ≤ x21 ∧
      d0+x01+x02=r0 ∧ d1+x10+x12=r1 ∧ d2+x20+x21=r2 ∧
      d0+x10+x20=c0 ∧ d1+x01+x21=c1 ∧ d2+x02+x12=c2 ∧
      d0+d1+d2=T ∧ x02+x20=L) ↔
    (∃ d : ℤ, L=M-r1-c1+2*d ∧ lo r1 c1 ≤ d ∧ d ≤ min r1 c1 ∧
      lo r0 c0 ≤ min r0 c0 ∧ lo r2 c2 ≤ min r2 c2 ∧
      lo r0 c0+lo r2 c2 ≤ T-d ∧ T-d ≤ min r0 c0+min r2 c2) := by
  intro M lo
  simp only [M, lo]
  constructor
  · rintro ⟨d0, d1, d2, x01, x02, x10, x12, x20, x21, h1, h2, h3, h4, h5, h6, h7, h8, h9, e1, e2, e3, e4, e5, e6, e7, e8⟩
    exact ⟨d1, by omega⟩
  · rintro ⟨d, hd⟩
    obtain ⟨hL, h1, h2, h3, h4, h5, h6⟩ := hd
    -- unfold max/min/div into linear facts
    have f1 : 0 ≤ d := by omega
    have f2 : r1 + c1 - (n-T) ≤ 2*d := by omega
    have f3 : d ≤ r1 := by omega
    have f4 : d ≤ c1 := by omega
    obtain ⟨d0, g1, g2, g3, g4, g5, g6⟩ : ∃ d0 : ℤ, 0 ≤ d0 ∧ r0 + c0 - (n-T) ≤ 2*d0 ∧ d0 ≤ r0 ∧ d0 ≤ c0 ∧
        r2 + c2 - (n-T) ≤ 2*(T-d-d0) ∧ T-d-d0 ≤ min r2 c2 ∧ 0 ≤ T-d-d0 := by
      refine ⟨max (max 0 ((r0+c0-(n-T)+1)/2)) (T-d-min r2 c2), ?_⟩
      omega
    have g7 : T-d-d0 ≤ r2 := by omega
    have g8 : T-d-d0 ≤ c2 := by omega
    generalize hd2 : T-d-d0 = d2 at *
    obtain ⟨t, k1, k2, k3, k4, k5, k6⟩ : ∃ t : ℤ, 0 ≤ t ∧ t ≤ r0-d0 ∧ 0 ≤ c1-d-(r0-d0-t) ∧
        0 ≤ r2-d2-(c1-d)+(r0-d0)-t ∧
        0 ≤ c0-d0-(r2-d2-(c1-d)+(r0-d0)-t) ∧
        0 ≤ (r1-d)-(c0-d0-(r2-d2-(c1-d)+(r0-d0)-t)) := by
      refine ⟨max (max 0 (r0-d0-(c1-d))) (r2-d2-(c1-d)+(r0-d0)-(c0-d0)), ?_⟩
      omega
    refine ⟨d0, d, d2, r0-d0-t, t, c0-d0-(r2-d2-(c1-d)+(r0-d0)-t), (r1-d)-(c0-d0-(r2-d2-(c1-d)+(r0-d0)-t)), r2-d2-(c1-d)+(r0-d0)-t, c1-d-(r0-d0-t), ?_⟩
    omega

end MindUpload.SevereAgreement

theorem solution
    (n r0 r1 r2 c0 c1 c2 T L : ℤ)
    (hr : r0+r1+r2=n) (hc : c0+c1+c2=n) :
    let M := n-T
    let lo (r c : ℤ) := max 0 ((r+c-M+1)/2)
    (∃ d0 d1 d2 x01 x02 x10 x12 x20 x21 : ℤ,
      0 ≤ d0 ∧ 0 ≤ d1 ∧ 0 ≤ d2 ∧
      0 ≤ x01 ∧ 0 ≤ x02 ∧ 0 ≤ x10 ∧ 0 ≤ x12 ∧ 0 ≤ x20 ∧ 0 ≤ x21 ∧
      d0+x01+x02=r0 ∧ d1+x10+x12=r1 ∧ d2+x20+x21=r2 ∧
      d0+x10+x20=c0 ∧ d1+x01+x21=c1 ∧ d2+x02+x12=c2 ∧
      d0+d1+d2=T ∧ x02+x20=L) ↔
    (∃ d : ℤ, L=M-r1-c1+2*d ∧ lo r1 c1 ≤ d ∧ d ≤ min r1 c1 ∧
      lo r0 c0 ≤ min r0 c0 ∧ lo r2 c2 ≤ min r2 c2 ∧
      lo r0 c0+lo r2 c2 ≤ T-d ∧ T-d ≤ min r0 c0+min r2 c2) :=
  MindUpload.SevereAgreement.main n r0 r1 r2 c0 c1 c2 T L hr hc
