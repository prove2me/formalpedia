-- Prove2me | solution 1 for ApollonianDescartesCaseyGeometry.miquel_four_circle_cross_ratio_product_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:16:58.534728+00:00
-- url     : https://prove2.me/submissions/e0e71ecd-ef25-4905-a7c6-ec32b030566f

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD

open ApollonianDescartesCaseyGeometry

theorem solution
    (A1 A2 A3 A4 B1 B2 B3 B4 : Int × Int) :
    let e1 := csub A1 B1; let e2 := csub B2 A2; let e3 := csub A3 B3; let e4 := csub B4 A4;
    let f1 := csub A2 B2; let f2 := csub B3 A3; let f3 := csub A4 B4; let f4 := csub B1 A1;
    let N1 := cmul e1 e2; let D1 := cmul (csub A1 A2) (csub B2 B1);
    let N2 := cmul f1 f2; let D2 := cmul (csub A2 A3) (csub B3 B2);
    let N3 := cmul e3 e4; let D3 := cmul (csub A3 A4) (csub B4 B3);
    let N4 := cmul f3 f4; let D4 := cmul (csub A4 A1) (csub B1 B4);
    let crAn := cmul (csub A1 A4) (csub A2 A3); let crAd := cmul (csub A1 A2) (csub A3 A4);
    let crBn := cmul (csub B1 B4) (csub B2 B3); let crBd := cmul (csub B1 B2) (csub B3 B4);
    cmul (cmul e1 e2) (cmul e3 e4) = cmul (cmul f1 f2) (cmul f3 f4) ∧
    cmul (cmul (cmul N1 N3) (cmul D2 D4)) (cmul crAd crBd)
      = cmul (cmul (cmul D1 D3) (cmul N2 N4)) (cmul crAn crBn) := by
  have hmul_comm : ∀ x y : Int × Int, cmul x y = cmul y x := by
    rintro ⟨x1, x2⟩ ⟨y1, y2⟩; dsimp only [cmul]; exact Prod.ext (by grind) (by grind)
  have hmul_assoc : ∀ x y z : Int × Int, cmul (cmul x y) z = cmul x (cmul y z) := by
    rintro ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨z1, z2⟩; dsimp only [cmul]; exact Prod.ext (by grind) (by grind)
  have hmul_lcomm : ∀ x y z : Int × Int, cmul x (cmul y z) = cmul y (cmul x z) := by
    intro x y z; rw [← hmul_assoc, hmul_comm x y, hmul_assoc]
  have hflip2 : ∀ x y u v : Int × Int, cmul (csub x y) (csub u v) = cmul (csub y x) (csub v u) := by
    rintro ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨u1, u2⟩ ⟨v1, v2⟩; dsimp only [cmul, csub]; exact Prod.ext (by grind) (by grind)
  dsimp only
  have hcore : cmul (cmul (csub A1 B1) (csub B2 A2)) (cmul (csub A3 B3) (csub B4 A4))
      = cmul (cmul (csub A2 B2) (csub B3 A3)) (cmul (csub A4 B4) (csub B1 A1)) := by
    have h12 : cmul (csub A1 B1) (csub B2 A2) = cmul (csub B1 A1) (csub A2 B2) := hflip2 A1 B1 B2 A2
    have h34 : cmul (csub A3 B3) (csub B4 A4) = cmul (csub B3 A3) (csub A4 B4) := hflip2 A3 B3 B4 A4
    rw [h12, h34]
    have hrearr : ∀ p q r s : Int × Int, cmul (cmul p q) (cmul r s) = cmul (cmul q r) (cmul s p) := by
      intro p q r s
      rw [hmul_assoc, hmul_comm p (cmul q (cmul r s)), hmul_assoc, hmul_assoc, hmul_comm s p, ← hmul_assoc, hmul_comm p s]
    exact hrearr (csub B1 A1) (csub A2 B2) (csub B3 A3) (csub A4 B4)
  refine ⟨hcore, ?_⟩
  have h4pack : ∀ x1 x2 x3 x4 x5 x6 x7 x8 : Int × Int,
      cmul (cmul (cmul x1 x2) (cmul x3 x4)) (cmul (cmul x5 x6) (cmul x7 x8))
        = cmul (cmul x2 x7) (cmul (cmul x3 x8) (cmul (cmul x5 x1) (cmul x6 x4))) := by
    intro x1 x2 x3 x4 x5 x6 x7 x8
    -- Flatten both sides to right-associated chains and sort via hmul_lcomm / hmul_comm
    have hL : cmul (cmul (cmul x1 x2) (cmul x3 x4)) (cmul (cmul x5 x6) (cmul x7 x8))
        = cmul x1 (cmul x2 (cmul x3 (cmul x4 (cmul x5 (cmul x6 (cmul x7 x8)))))) := by
      simp only [hmul_assoc]
    have hR : cmul (cmul x2 x7) (cmul (cmul x3 x8) (cmul (cmul x5 x1) (cmul x6 x4)))
        = cmul x2 (cmul x7 (cmul x3 (cmul x8 (cmul x5 (cmul x1 (cmul x6 x4)))))) := by
      simp only [hmul_assoc]
    rw [hL, hR]
    -- Move x1 to front on RHS:
    rw [hmul_lcomm x5 x1, hmul_lcomm x8 x1, hmul_lcomm x3 x1, hmul_lcomm x7 x1, hmul_lcomm x2 x1]
    -- x1 matches; now match x2 (already at front!), then move x3 to front of remaining:
    rw [hmul_lcomm x7 x3]
    -- now match x4:
    rw [hmul_comm x6 x4, hmul_lcomm x5 x4, hmul_lcomm x8 x4, hmul_lcomm x7 x4]
    -- now match x5:
    rw [hmul_lcomm x8 x5, hmul_lcomm x7 x5]
    -- now match x6:
    rw [hmul_comm x8 x6, hmul_lcomm x7 x6]
  have h4packR : ∀ x1 x2 x3 x4 x5 x6 x7 x8 : Int × Int,
      cmul (cmul (cmul x1 x2) (cmul x3 x4)) (cmul (cmul x5 x6) (cmul x7 x8))
        = cmul (cmul x8 x2) (cmul (cmul x5 x4) (cmul (cmul x1 x6) (cmul x3 x7))) := by
    intro x1 x2 x3 x4 x5 x6 x7 x8
    have hL : cmul (cmul (cmul x1 x2) (cmul x3 x4)) (cmul (cmul x5 x6) (cmul x7 x8))
        = cmul x1 (cmul x2 (cmul x3 (cmul x4 (cmul x5 (cmul x6 (cmul x7 x8)))))) := by
      simp only [hmul_assoc]
    have hR : cmul (cmul x8 x2) (cmul (cmul x5 x4) (cmul (cmul x1 x6) (cmul x3 x7)))
        = cmul x8 (cmul x2 (cmul x5 (cmul x4 (cmul x1 (cmul x6 (cmul x3 x7)))))) := by
      simp only [hmul_assoc]
    rw [hL, hR]
    rw [hmul_lcomm x4 x1, hmul_lcomm x5 x1, hmul_lcomm x2 x1, hmul_lcomm x8 x1]
    rw [hmul_lcomm x8 x2]
    rw [hmul_lcomm x6 x3, hmul_lcomm x4 x3, hmul_lcomm x5 x3, hmul_lcomm x8 x3]
    rw [hmul_lcomm x5 x4, hmul_lcomm x8 x4]
    rw [hmul_lcomm x8 x5]
    rw [hmul_lcomm x8 x6]
    rw [hmul_comm x8 x7]
  have hD : cmul (cmul (cmul (csub A2 A3) (csub B3 B2)) (cmul (csub A4 A1) (csub B1 B4)))
                 (cmul (cmul (csub A1 A2) (csub A3 A4)) (cmul (csub B1 B2) (csub B3 B4)))
      = cmul (cmul (cmul (csub A1 A2) (csub B2 B1)) (cmul (csub A3 A4) (csub B4 B3)))
             (cmul (cmul (csub A1 A4) (csub A2 A3)) (cmul (csub B1 B4) (csub B2 B3))) := by
    rw [h4pack, h4packR]
    rw [hflip2 B3 B2 B1 B2, hflip2 A4 A1 B3 B4]
  rw [hmul_assoc (cmul (cmul (csub A1 B1) (csub B2 A2)) (cmul (csub A3 B3) (csub B4 A4))),
      hmul_comm (cmul (cmul (csub A1 A2) (csub B2 B1)) (cmul (csub A3 A4) (csub B4 B3)))
                (cmul (cmul (csub A2 B2) (csub B3 A3)) (cmul (csub A4 B4) (csub B1 A1))),
      hmul_assoc (cmul (cmul (csub A2 B2) (csub B3 A3)) (cmul (csub A4 B4) (csub B1 A1))),
      hcore, hD]
