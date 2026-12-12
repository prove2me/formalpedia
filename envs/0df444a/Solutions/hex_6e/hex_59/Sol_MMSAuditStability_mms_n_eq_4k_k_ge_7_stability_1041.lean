-- Prove2me | solution 1 for MMSAuditStability.mms_n_eq_4k_k_ge_7_stability_1041
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:35:42.863076+00:00
-- url     : https://prove2.me/submissions/13c9575c-9965-4eed-b9dd-f2997636e35f

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE
import Theorems.hex_64.hex_2e.Thm_MMSAuditStability_evalBHom_pos_of_allColsPosRect
import Theorems.hex_40.hex_9d.Thm_MMSAuditStability_evalB_const
import Theorems.hex_78.hex_45.Thm_MMSAuditStability_evalB_cube
import Theorems.hex_a3.hex_5e.Thm_MMSAuditStability_evalB_mul
import Theorems.hex_73.hex_85.Thm_MMSAuditStability_evalB_scale
import Theorems.hex_53.hex_ef.Thm_MMSAuditStability_evalB_sq
import Theorems.hex_23.hex_ee.Thm_MMSAuditStability_evalB_sub
import Theorems.hex_5d.hex_1b.Thm_MMSAuditStability_evalHomSubst_pos_of_allPos
import Theorems.hex_74.hex_49.Thm_MMSAuditStability_int_rhs_ratio_4k
import Theorems.hex_41.hex_5d.Thm_MMSAuditStability_rbpEq_sound

open MMSAuditStability

theorem solution
    (u w x y z t : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 0 < x + y)
    (hz : 0 ≤ z) (ht : 0 ≤ t) (hzt : 0 < z + t) :
    -- (1) bhat_4 > 14/5
    14 * 18235 < 5 * 51417
    -- (2) Symbolic identity for n4kUpperPoly:
    ∧ (let oneMinusV : RatBPoly := ⟨[[7, -1]], [[7]]⟩
       let aR : RatBPoly := ⟨Na_4k, [[42]]⟩
       let Q4R : RatBPoly := ⟨[[21]], [[28, -1]]⟩
       let X4R : RatBPoly := ⟨[[10920]], bScale 521 [[28, -1]]⟩
       let P4R : RatBPoly := rbpAdd (rbpConst 521 2080) ⟨[[0, 14]], bMul [[28, -1]] Na_4k⟩
       let XmQa_clean : RatBPoly := ⟨Ac_4k, bScale 1042 [[28, -1]]⟩
       let P_clean : RatBPoly := ⟨Bc_4k, bScale 2080 (bMul [[28, -1]] Na_4k)⟩
       let d0_clean : RatBPoly := ⟨bScale 1040 Dc_4k, bScale 521 Bc_4k⟩
       let L_clean : RatBPoly := ⟨Lc_4k, bScale 21882 (bMul [[28, -1]] Bc_4k)⟩
       let omk_clean : RatBPoly := ⟨bMul [[1, 2]] [[1], [-1]], [[15]]⟩
       let Rc4k : BPoly :=
         bScale (2704 * 10584 * 521)
           (bMul [[7, -1]]
             (bMul (bCube [[28, -1]])
               (bMul Bc_4k (bMul (bSq Dc_4k) (bMul (bSq [[1, 2]]) (bSq [[1], [-1]]))))))
       let Den_4k : BPoly := bCube (bScale 21882 (bMul [[28, -1]] Bc_4k))
       let R_raw : RatBPoly :=
         rbpMul (rbpConst 9 16) (rbpMul oneMinusV (rbpMul (rbpSq d0_clean) (rbpSq omk_clean)))
       let R_scaled : RatBPoly := ⟨Rc4k, Den_4k⟩
       (evalB u w (rbpSub X4R (rbpMul Q4R aR)).num * evalB u w XmQa_clean.den
        = evalB u w XmQa_clean.num * evalB u w (rbpSub X4R (rbpMul Q4R aR)).den)
       ∧ (evalB u w P4R.num * evalB u w P_clean.den = evalB u w P_clean.num * evalB u w P4R.den)
       ∧ (evalB u w (rbpDiv XmQa_clean P_clean).num * evalB u w d0_clean.den
          = evalB u w d0_clean.num * evalB u w (rbpDiv XmQa_clean P_clean).den)
       ∧ (evalB u w (rbpSub (rbpMul oneMinusV (rbpSub d0_clean X4R)) aR).num * evalB u w L_clean.den
          = evalB u w L_clean.num * evalB u w (rbpSub (rbpMul oneMinusV (rbpSub d0_clean X4R)) aR).den)
       ∧ (evalB u w (rbpSub (rbpConst 1 1) (rbpMul (rbpConst 14 5) aR)).num * evalB u w omk_clean.den
          = evalB u w omk_clean.num * evalB u w (rbpSub (rbpConst 1 1) (rbpMul (rbpConst 14 5) aR)).den)
       ∧ (evalB u w R_raw.num * evalB u w R_scaled.den
          = evalB u w R_scaled.num * evalB u w R_raw.den)
       ∧ (evalB u w n4kUpperPoly = evalB u w (bCube Lc_4k) - evalB u w Rc4k))
    -- (3) 1-rectangle 2D Bernstein positivity of n4kUpperPoly on [0, 1]^2:
    ∧ 0 < evalBHom (1 * x + 0 * y) (1 * x + 1 * y) 12 (1 * z + 0 * t) (1 * z + 1 * t) 7 n4kUpperPoly
    -- (4) All k >= 8 exact-e H0 exclusion (u = 8v in [0, 1]):
    ∧ (let wN : List Int := polyScale 6 (polyAdd (polyScale 521 (polyMul [32, -1] [8, -1])) [0, 16640])
       let wD : List Int := polyMul [32, -1] (polyMul [8, -1] [8312, 521])
       let wDiff : List Int := polySub wD wN
       let p_w_half : List Int := polySub wD (polyScale 2 wN)
       let p_h0_4k : List Int :=
         polySub (polyScale 2080 (polyMul wDiff (polySub (polyMul [32, -2] wDiff) (polyMul [8, -1] wD))))
                 (polyScale 521 (polyMul [64, -2] (polyMul wN wD)))
       0 < evalHomSubst x (x + y) 3 p_w_half ∧ 0 < evalHomSubst x (x + y) 7 p_h0_4k)
    -- (5) k = 7, n = 28 lower range [520/4689, 29/250] and [29/250, 2/7]:
    ∧ (let dN : Int := 48634560; let dD : Int := 25779601 -- d0_7 = dN / dD
       let xN : Int := 3640; let xD : Int := 4689         -- X7 = xN / xD
       -- (5a) Holder K_sp < 543/1000: 141/13000 < (7/65) * (d0_7 - 27*(29/250)^2)^3 / (d0_7^2 * (783/250)^2)
       -- d0_7 - 27*841/62500 = (62500*dN - 22707*dD) / (62500*dD)
       let gapN : Int := 62500 * dN - 22707 * dD
       -- 141 * 65 * (62500*dD)^3 * dN^2 * 783^2 < 7 * 13000 * gapN^3 * dD^2 * 250^2 * 62500^2 (simplifying 62500^2):
       -- Direct: (141/13000) < (7/65) * (gapN^3 / (62500^3 * dD^3)) / ((dN^2 / dD^2) * (783^2 / 62500))
       --       = (7/65) * gapN^3 / (62500^2 * dD * dN^2 * 783^2)
       let okHolder : Prop := 141 * 65 * 62500 * 62500 * dD * dN * dN * 783 * 783 < 7 * 13000 * gapN * gapN * gapN
       -- (5b) Cubic monotonicity 543/1000 * d0_7^2 > 3 * X7^3:
       let okMono : Prop := 3 * 1000 * xN * xN * xN * dD * dD < 543 * dN * dN * xD * xD * xD
       -- (5c) Degree-3 Bernstein on [520/4689, 29/250] (K = 543/1000) and [29/250, 2/7] (K = 36/65):
       -- Build exact cleared cubics directly from rational parameters!
       -- Common denominator for L_lo(s) = (6/7)*(d0_7 - X7) - a0 - (a1 - a0)*s:
       -- (6/7)*(d0_7 - X7) = 515200400 / 541371621, a_min7 = 520/4689, a_sp = 29/250, H0_7 = 2/7
       -- Note 541371621 = 7 * 3 * 25779601 = 21 * 25779601, wait 4689 = 9 * 521, 541371621 = 9 * 60152402.33? No:
       -- 541371621 / 4689 = 115455.66... Let D_L = 541371621 * 4689 * 250 / (9 * 1): use exact D_L = 541371621 * 521 * 250!
       -- Even cleaner: scale by exact denominators directly:
       -- L_base = 515200400 / 541371621; check 541371621 = 21 * 25779601 and 4689 = 9 * 521, gcd(21,9)=3, so lcm(541371621, 4689) = 3 * 541371621 * 521?
       -- Wait: 25779601 / 521 = 49481! YES!! 541371621 = 21 * 521 * 49481! So lcm(541371621, 4689, 250) = 3 * 250 * 541371621 = 406028715750!
       -- Wait: 406028715750 / 541371621 = 750; 406028715750 / 4689 = 86591750; 406028715750 / 250 = 1624114863; 406028715750 / 7 = 58004102250!
       let L_lo : List Int := [515200400 * 750 - 520 * 86591750, -(29 * 1624114863 - 520 * 86591750)]
       let L_hi : List Int := [515200400 * 750 - 29 * 1624114863, -(2 * 58004102250 - 29 * 1624114863)]
       -- 1 - bhat7 * a(s) where bhat7 = 51417/18235 = 3*17139 / (5*3647), a = aN / 406028715750:
       -- R_lin_lo = [18235*406028715750 - 51417*520*86591750, -51417*(29*1624114863 - 520*86591750)] / (18235*406028715750)
       let R_lo : List Int := [18235 * 406028715750 - 51417 * 520 * 86591750, -51417 * (29 * 1624114863 - 520 * 86591750)]
       let R_hi : List Int := [18235 * 406028715750 - 51417 * 29 * 1624114863, -51417 * (2 * 58004102250 - 29 * 1624114863)]
       -- C_R(K_n, K_d) = (6/7) * (K_n * dN^2 * xD^3 - K_d * xN^3 * dD^2) / (K_d * dD^2 * xD^3)
       -- Compare (L/DL)^3 > C_R * (R/(18235*DL))^2  <=>  7 * K_d * dD^2 * xD^3 * 18235^2 * L^3 > 6 * (K_n*dN^2*xD^3 - K_d*xN^3*dD^2) * DL * R^2
       let p_k7_lo : List Int :=
         polySub (polyScale (7 * 1000 * dD * dD * xD * xD * xD * 18235 * 18235) (polyCube L_lo))
                 (polyScale (6 * (543 * dN * dN * xD * xD * xD - 1000 * xN * xN * xN * dD * dD) * 406028715750) (polySq R_lo))
       let p_k7_hi : List Int :=
         polySub (polyScale (7 * 65 * dD * dD * xD * xD * xD * 18235 * 18235) (polyCube L_hi))
                 (polyScale (6 * (36 * dN * dN * xD * xD * xD - 65 * xN * xN * xN * dD * dD) * 406028715750) (polySq R_hi))
       okHolder ∧ okMono
       ∧ 0 < evalHomSubst x (x + y) 3 p_k7_lo
       ∧ 0 < evalHomSubst x (x + y) 3 p_k7_hi) := by
  have h4k_2d : allColsPosRect 1 0 1 1 1 0 1 1 12 7 n4kUpperPoly = true := by decide
  have p4k_2d := evalBHom_pos_of_allColsPosRect 1 0 1 1 1 0 1 1 12 7 n4kUpperPoly h4k_2d x y z t hx hy hxy hz ht hzt
  let wN : List Int := polyScale 6 (polyAdd (polyScale 521 (polyMul [32, -1] [8, -1])) [0, 16640])
  let wD : List Int := polyMul [32, -1] (polyMul [8, -1] [8312, 521])
  let wDiff : List Int := polySub wD wN
  let p_w_half : List Int := polySub wD (polyScale 2 wN)
  let p_h0_4k : List Int :=
    polySub (polyScale 2080 (polyMul wDiff (polySub (polyMul [32, -2] wDiff) (polyMul [8, -1] wD))))
            (polyScale 521 (polyMul [64, -2] (polyMul wN wD)))
  have hwh : allPos (toHomSubst 1 0 1 1 3 p_w_half) = true := by decide
  have hh0 : allPos (toHomSubst 1 0 1 1 7 p_h0_4k) = true := by decide
  have pwh := evalHomSubst_pos_of_allPos 1 0 1 1 3 p_w_half hwh x y hx hy hxy
  have ph0 := evalHomSubst_pos_of_allPos 1 0 1 1 7 p_h0_4k hh0 x y hx hy hxy
  let dN : Int := 48634560; let dD : Int := 25779601
  let xN : Int := 3640; let xD : Int := 4689
  let L_lo : List Int := [515200400 * 750 - 520 * 86591750, -(29 * 1624114863 - 520 * 86591750)]
  let L_hi : List Int := [515200400 * 750 - 29 * 1624114863, -(2 * 58004102250 - 29 * 1624114863)]
  let R_lo : List Int := [18235 * 406028715750 - 51417 * 520 * 86591750, -51417 * (29 * 1624114863 - 520 * 86591750)]
  let R_hi : List Int := [18235 * 406028715750 - 51417 * 29 * 1624114863, -51417 * (2 * 58004102250 - 29 * 1624114863)]
  let p_k7_lo : List Int :=
    polySub (polyScale (7 * 1000 * dD * dD * xD * xD * xD * 18235 * 18235) (polyCube L_lo))
            (polyScale (6 * (543 * dN * dN * xD * xD * xD - 1000 * xN * xN * xN * dD * dD) * 406028715750) (polySq R_lo))
  let p_k7_hi : List Int :=
    polySub (polyScale (7 * 65 * dD * dD * xD * xD * xD * 18235 * 18235) (polyCube L_hi))
            (polyScale (6 * (36 * dN * dN * xD * xD * xD - 65 * xN * xN * xN * dD * dD) * 406028715750) (polySq R_hi))
  have hk7l : allPos (toHomSubst 1 0 1 1 3 p_k7_lo) = true := by decide
  have hk7h : allPos (toHomSubst 1 0 1 1 3 p_k7_hi) = true := by decide
  have pk7l := evalHomSubst_pos_of_allPos 1 0 1 1 3 p_k7_lo hk7l x y hx hy hxy
  have pk7h := evalHomSubst_pos_of_allPos 1 0 1 1 3 p_k7_hi hk7h x y hx hy hxy
  have e1 : 1 * x + 0 * y = x := by rw [Int.one_mul, Int.zero_mul]; omega
  have e2 : 1 * x + 1 * y = x + y := by rw [Int.one_mul, Int.one_mul]
  rw [e1, e2] at pwh ph0 pk7l pk7h
  exact ⟨by decide,
    ⟨rbpEq_sound _ _ (by decide) u w,
     rbpEq_sound _ _ (by decide) u w,
     rbpEq_sound _ _ (by decide) u w,
     rbpEq_sound _ _ (by decide) u w,
     rbpEq_sound _ _ (by decide) u w,
     by
       dsimp only [rbpConst, rbpMul, rbpSq]
       simp only [evalB_scale, evalB_mul, evalB_sq, evalB_cube, evalB_const]
       exact int_rhs_ratio_4k 9 1040 21882 (2704 * 10584 * 521) 16 7 521 15 _ _ _ _ _ _ (by decide),
     by unfold n4kUpperPoly; exact evalB_sub u w _ _⟩,
    p4k_2d,
    ⟨pwh, ph0⟩,
    ⟨by decide, by decide, pk7l, pk7h⟩⟩
