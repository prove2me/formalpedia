-- Prove2me | solution 1 for ApollonianDescartesCaseyGeometry.all_d_lie_sphere_oriented_contact_null_cone
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:14:44.716888+00:00
-- url     : https://prove2.me/submissions/12fa76b2-0357-4558-a622-b85c5805a306

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD
import Theorems.hex_9b.hex_17.Thm_ApollonianDescartesCaseyGeometry_all_d_darboux_polyspherical_inversive_distance

open ApollonianDescartesCaseyGeometry

theorem solution
    (c1 c2 : Nat → Int) (r1 r2 : Int) (d : Nat) :
    let n1 := sum1 (fun i => c1 i ^ 2) d;
    let n2 := sum1 (fun i => c2 i ^ 2) d;
    let dot12 := sum1 (fun i => c1 i * c2 i) d;
    let dist2 := sum1 (fun i => (c1 i - c2 i) ^ 2) d;
    let t01 := 1 - n1 + r1 ^ 2;
    let t11 := 1 + n1 - r1 ^ 2;
    let t02 := 1 - n2 + r2 ^ 2;
    let t12 := 1 + n2 - r2 ^ 2;
    let BLie := t01 * t02 + 4 * dot12 - t11 * t12 - (2 * r1) * (2 * r2);
    t01 ^ 2 + 4 * n1 - t11 ^ 2 - (2 * r1) ^ 2 = 0 ∧
    BLie = 2 * ((r1 - r2) ^ 2 - dist2) ∧
    (BLie = 0 ↔ dist2 = (r1 - r2) ^ 2) := by
  dsimp only
  have h7 := all_d_darboux_polyspherical_inversive_distance c1 c2 r1 r2 d
  have hBLie : (1 - sum1 (fun i => c1 i ^ 2) d + r1 ^ 2) * (1 - sum1 (fun i => c2 i ^ 2) d + r2 ^ 2)
        + 4 * sum1 (fun i => c1 i * c2 i) d
        - (1 + sum1 (fun i => c1 i ^ 2) d - r1 ^ 2) * (1 + sum1 (fun i => c2 i ^ 2) d - r2 ^ 2)
        - 2 * r1 * (2 * r2)
      = 2 * ((r1 - r2) ^ 2 - sum1 (fun i => (c1 i - c2 i) ^ 2) d) := by
    have h := h7.2.1; grind
  refine ⟨by have h := h7.1; grind, hBLie, ?_⟩
  rw [hBLie]; constructor <;> intro h <;> omega
