-- Prove2me | solution 1 for ApollonianDescartesCaseyGeometry.all_d_darboux_polyspherical_inversive_distance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:14:28.00063+00:00
-- url     : https://prove2.me/submissions/d1c57f19-6c11-4f3d-999c-99bbf8b78c37

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD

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
    let L1 := t01 ^ 2 + 4 * n1 - t11 ^ 2;
    let BL := t01 * t02 + 4 * dot12 - t11 * t12;
    L1 = 4 * r1 ^ 2 ∧
    BL = 2 * (r1 ^ 2 + r2 ^ 2 - dist2) ∧
    (BL = -4 * r1 * r2 ↔ dist2 = (r1 + r2) ^ 2) ∧
    (BL = 4 * r1 * r2 ↔ dist2 = (r1 - r2) ^ 2) ∧
    (BL = 0 ↔ dist2 = r1 ^ 2 + r2 ^ 2) := by
  dsimp only
  have hdist : ∀ m : Nat,
      sum1 (fun i => (c1 i - c2 i) ^ 2) m
        = sum1 (fun i => c1 i ^ 2) m - 2 * sum1 (fun i => c1 i * c2 i) m + sum1 (fun i => c2 i ^ 2) m := by
    intro m
    induction m with
    | zero => simp [sum1]
    | succ r ihr => rw [sum1, sum1, sum1, sum1, ihr]; grind
  have hd := hdist d
  have hBL : (1 - sum1 (fun i => c1 i ^ 2) d + r1 ^ 2) * (1 - sum1 (fun i => c2 i ^ 2) d + r2 ^ 2)
        + 4 * sum1 (fun i => c1 i * c2 i) d
        - (1 + sum1 (fun i => c1 i ^ 2) d - r1 ^ 2) * (1 + sum1 (fun i => c2 i ^ 2) d - r2 ^ 2)
      = 2 * (r1 ^ 2 + r2 ^ 2 - sum1 (fun i => (c1 i - c2 i) ^ 2) d) := by
    rw [hd]; grind
  refine ⟨by grind, hBL, ?_, ?_, ?_⟩
  · rw [hBL]; constructor <;> intro h <;> grind
  · rw [hBL]; constructor <;> intro h <;> grind
  · rw [hBL]; constructor <;> intro h <;> omega
