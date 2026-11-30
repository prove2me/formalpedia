-- Prove2me | solution 1 for Formalism.L2.Indef.Tree.size_arith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:23:16.993147+00:00
-- url     : https://prove2.me/submissions/1b0602d0-c14c-4dd7-9b08-ac85bc3d6876

import Definitions.hex_a4.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefSide
import Definitions.hex_ae.hex_67.Def_Formalism_LocalToGlobal_ExponentGrids_ExponentGridsProofs_GridSquaresIndexEstimate
import Definitions.hex_70.hex_67.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocGlobIncl
import Definitions.hex_e9.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalGlobalInclusion_SmulMemIdealSmul
import Definitions.hex_77.hex_1c.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SlopeIneqMean
import Definitions.hex_d1.hex_fb.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_TwistFinrankEq
import Definitions.hex_e5.hex_cf.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_PDescentCutA
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Finset
open Formalism.DivisionValues (vw lw meanLog matLat)
open Formalism.PairingDivisionLocalBalance (Pl wt HtLe meanInf)
open Formalism.HN (muMaxDef htMap)
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Indef Formalism.L2.Indef.Tree
variable {K : Type} [Field K] [NumberField K] [StarRing K]
set_option maxHeartbeats 4000000
namespace Formalism.L2.Indef.Tree
theorem _root_.solution (f k m N L PPF Bw C b lx Sg cs np Rp lg l1 l2 l3 EM hI FP Arch Del T : ℝ)
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hfk : f ≤ k) (hrN : k + m - 1 ≤ N) (hb : 1 ≤ b) (hL : 1 ≤ L) (hC : 1 ≤ C)
    (hSg0 : 0 ≤ Sg) (hSg : Sg ≤ 2 * PPF) (hcs0 : 0 ≤ cs) (hcs : cs ≤ 45 * f * L) (hlx : lx ≤ 2 * L)
    (hnp0 : 0 ≤ np) (hnp : np ≤ 2 * m * (k + m - 1)) (hRp0 : 0 ≤ Rp) (hRp : Rp ≤ C * m * N ^ 3 * b)
    (hlg0 : 0 ≤ lg) (hlg : lg ≤ 4 * L) (hl1 : l1 ≤ 1 + L) (hl2 : l2 ≤ C * L + 1 + L) (hl3 : l3 ≤ 1 + L + C * L)
    (hBw0 : 0 ≤ Bw) (hBw : Bw ≤ C * b)
    (hEM : EM = 4 * f * np * Rp * lg)
    (hIP : hI = C * f * m * N * b * L + C * m ^ 2 * N ^ 2 * Sg + 3 * C * f * m * N ^ 2 * L)
    (hFP : FP = C * f * b * N * m * (m * L + m * Sg) + C * f * m ^ 2 * N ^ 2 * (L + Sg) * b)
    (hDel : Del = C * f * (2 * N) * l1 + C * f * (2 * N) * Bw * L + C * f * (2 * N) ^ 2 * Bw * cs)
    (hArch : Arch = C * f * (2 * N) * Bw * (L + l2) + C * f * N ^ 2 * (L + l3) + C * N ^ 2 * cs)
    (hT : T = C * f * b * (L + lx)) :
    EM + hI + 2 * (m ^ 2 * (2 * (2 + 8 * N) * max (Arch + 6 * Del) T + 10 * N * T + 2 * N + 6 * Del + 4 * m * Sg) +
      FP / 2) ≤ 100000 * C ^ 3 * f * m ^ 2 * N ^ 2 * ((k + m - 1) * N * L + PPF) * b := by
  subst hEM hIP hFP hDel hArch hT
  set R := k + m - 1 with hRd
  have o : ∀ {x y : ℝ}, 1 ≤ x → 1 ≤ y → 1 ≤ x * y := fun hx hy => one_le_mul_of_one_le_of_one_le hx hy
  have hf0 : 0 ≤ f := by linarith
  have hm0 : 0 ≤ m := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hC0 : 0 ≤ C := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 ≤ R := by linarith
  have hfR : f ≤ R := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hmN : m ≤ N := by linarith
  have hPPF : 0 ≤ PPF := by linarith
  have hC2 : 1 ≤ C ^ 2 := by nlinarith
  have hC3 : C ≤ C ^ 3 := by nlinarith [mul_nonneg hC0 (by linarith : (0 : ℝ) ≤ C ^ 2 - 1)]
  have hC23 : C ^ 2 ≤ C ^ 3 := by nlinarith [mul_nonneg (sq_nonneg C) (by linarith : (0 : ℝ) ≤ C - 1)]
  have hC31 : 1 ≤ C ^ 3 := by linarith
  have hC30 : 0 ≤ C ^ 3 := by linarith
  have hN2 : 1 ≤ N ^ 2 := by nlinarith
  have hN3 : 0 ≤ N ^ 3 := pow_nonneg hN0 3
  have hm2 : 0 ≤ m ^ 2 := sq_nonneg m
  have pN2 : 0 ≤ N ^ 2 := sq_nonneg N
  have pCf : 0 ≤ C * f := mul_nonneg hC0 hf0
  have hW : 0 ≤ m ^ 2 * R * N ^ 3 * b * L :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hm2 hR0) hN3) hb0) hL0
  have h2mR : 0 ≤ 2 * m * R := mul_nonneg (mul_nonneg (by norm_num) hm0) hR0
  have hCmNb : 0 ≤ C * m * N ^ 3 * b := mul_nonneg (mul_nonneg (mul_nonneg hC0 hm0) hN3) hb0
  have a1a : np * Rp ≤ (2 * m * R) * (C * m * N ^ 3 * b) := mul_le_mul hnp hRp hRp0 h2mR
  have a1b : np * Rp * lg ≤ (2 * m * R) * (C * m * N ^ 3 * b) * (4 * L) :=
    mul_le_mul a1a hlg hlg0 (mul_nonneg h2mR hCmNb)
  have a1c : C * (m ^ 2 * R * N ^ 3 * b * L) ≤ C ^ 3 * (m ^ 2 * R * N ^ 3 * b * L) :=
    mul_le_mul_of_nonneg_right hC3 hW
  have a1 : 4 * f * (np * Rp * lg) ≤ 4 * f * (8 * (C ^ 3 * (m ^ 2 * R * N ^ 3 * b * L))) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have v2 : 0 ≤ C * f * m * N * b * L :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg pCf hm0) hN0) hb0) hL0
  have a2 := le_mul_of_one_le_right v2 (o (o (o hC2 hm) hR1) hN2)
  have v3 : 0 ≤ C * m ^ 2 * N ^ 2 := mul_nonneg (mul_nonneg hC0 hm2) pN2
  have a3a := mul_le_mul_of_nonneg_left hSg v3
  have a3b := le_mul_of_one_le_right (mul_nonneg v3 hPPF) (o (o hC2 hf) hb)
  have v4 : 0 ≤ C * f * m * N ^ 2 * L := mul_nonneg (mul_nonneg (mul_nonneg pCf hm0) pN2) hL0
  have a4 := le_mul_of_one_le_right v4 (o (o (o (o hC2 hm) hR1) hN1) hb)
  have v5 : 0 ≤ C * f * (2 * N) := mul_nonneg pCf (by linarith)
  have d1a := mul_le_mul_of_nonneg_left hl1 v5
  have d1c := mul_le_mul_of_nonneg_left (by linarith : 1 + L ≤ 2 * L) v5
  have v6 : 0 ≤ C * f * N * L := mul_nonneg (mul_nonneg pCf hN0) hL0
  have d1b := le_mul_of_one_le_right v6 (o (o (o hC hf) hN1) hb)
  have v7 : 0 ≤ C * f * (2 * N) * L := mul_nonneg v5 hL0
  have d2a := mul_le_mul_of_nonneg_left hBw v7
  have v8 : 0 ≤ C ^ 2 * f * N * b * L :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg C) hf0) hN0) hb0) hL0
  have d2b := le_mul_of_one_le_right v8 (o hf hN1)
  have hCb0 : 0 ≤ C * b := mul_nonneg hC0 hb0
  have d3a : Bw * cs ≤ (C * b) * (45 * f * L) := mul_le_mul hBw hcs hcs0 hCb0
  have v9 : 0 ≤ C * f * (2 * N) ^ 2 := mul_nonneg pCf (sq_nonneg _)
  have d3b := mul_le_mul_of_nonneg_left d3a v9
  have hDel' : C * f * (2 * N) * l1 + C * f * (2 * N) * Bw * L + C * f * (2 * N) ^ 2 * Bw * cs ≤
      186 * (C ^ 2 * f ^ 2 * N ^ 2 * b * L) := by linarith
  have hCL : 1 ≤ C * L := o hC hL
  have hLC : 0 ≤ L * (C - 1) := mul_nonneg hL0 (by linarith)
  have e1 : L + l2 ≤ 4 * C * L := by nlinarith
  have e3 : L + l3 ≤ 4 * C * L := by nlinarith
  have h4CL : 0 ≤ 4 * C * L := mul_nonneg (mul_nonneg (by norm_num) hC0) hL0
  have e2 : Bw * (L + l2) ≤ (C * b) * (4 * C * L) := by
    have := mul_le_mul_of_nonneg_left e1 hBw0
    have := mul_le_mul_of_nonneg_right hBw h4CL
    linarith
  have a5a := mul_le_mul_of_nonneg_left e2 v5
  have v10 : 0 ≤ C ^ 3 * f * N * b * L :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC30 hf0) hN0) hb0) hL0
  have a5b := le_mul_of_one_le_right v10 hN1
  have v11 : 0 ≤ C * f * N ^ 2 := mul_nonneg pCf pN2
  have a6a := mul_le_mul_of_nonneg_left e3 v11
  have v12 : 0 ≤ C ^ 2 * f * N ^ 2 * L :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg C) hf0) pN2) hL0
  have a6b := le_mul_of_one_le_right v12 (o hC hb)
  have v13 : 0 ≤ C * N ^ 2 := mul_nonneg hC0 pN2
  have a7a := mul_le_mul_of_nonneg_left hcs v13
  have v14 : 0 ≤ C * f * N ^ 2 * L := mul_nonneg v11 hL0
  have a7b := le_mul_of_one_le_right v14 (o hC2 hb)
  have hArch' : C * f * (2 * N) * Bw * (L + l2) + C * f * N ^ 2 * (L + l3) + C * N ^ 2 * cs ≤
      57 * (C ^ 3 * f * N ^ 2 * b * L) := by linarith
  have v15 : 0 ≤ C * f * b := mul_nonneg pCf hb0
  have hT' : C * f * b * (L + lx) ≤ 3 * (C * f * b * L) := by
    have := mul_le_mul_of_nonneg_left (by linarith : L + lx ≤ 3 * L) v15
    linarith
  have v16 : 0 ≤ C ^ 3 * f * N ^ 2 * b * L :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC30 hf0) pN2) hb0) hL0
  have m1 := le_mul_of_one_le_right v16 hf
  have v17 : 0 ≤ f ^ 2 * N ^ 2 * b * L :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg f) pN2) hb0) hL0
  have m2 := mul_le_mul_of_nonneg_right hC23 v17
  have v18 : 0 ≤ C * f * b * L := mul_nonneg v15 hL0
  have m3 := le_mul_of_one_le_right v18 (o (o hC2 hf) hN2)
  have v19 : 0 ≤ C ^ 3 * f ^ 2 * N ^ 2 * b * L :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC30 (sq_nonneg f)) pN2) hb0) hL0
  have hmax : max (C * f * (2 * N) * Bw * (L + l2) + C * f * N ^ 2 * (L + l3) + C * N ^ 2 * cs +
      6 * (C * f * (2 * N) * l1 + C * f * (2 * N) * Bw * L + C * f * (2 * N) ^ 2 * Bw * cs))
      (C * f * b * (L + lx)) ≤ 1176 * (C ^ 3 * f ^ 2 * N ^ 2 * b * L) := by
    apply max_le <;> linarith
  have a8a := mul_le_mul_of_nonneg_left hmax (by linarith : (0 : ℝ) ≤ 2 * (2 + 8 * N))
  have a8b := mul_le_mul_of_nonneg_right (by linarith : 2 * (2 + 8 * N) ≤ 20 * N)
    (by linarith : (0 : ℝ) ≤ 1176 * (C ^ 3 * f ^ 2 * N ^ 2 * b * L))
  have a8c := mul_le_mul_of_nonneg_left (a8a.trans a8b) hm2
  have v20 : 0 ≤ C ^ 3 * f * m ^ 2 * N ^ 3 * b * L :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC30 hf0) hm2) hN3) hb0) hL0
  have a8d := mul_le_mul_of_nonneg_left hfR v20
  have a9a := mul_le_mul_of_nonneg_left hT' (mul_nonneg hm2 (by linarith : (0 : ℝ) ≤ 10 * N))
  have v21 : 0 ≤ C * f * m ^ 2 * N * b * L :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg pCf hm2) hN0) hb0) hL0
  have a9b := le_mul_of_one_le_right v21 (o (o hC2 hR1) hN2)
  have v22 : 0 ≤ m ^ 2 * N := mul_nonneg hm2 hN0
  have a10 := le_mul_of_one_le_right v22 (o (o (o (o (o hC31 hf) hR1) hN2) hb) hL)
  have a11a := mul_le_mul_of_nonneg_left hDel' (by positivity : (0 : ℝ) ≤ 6 * m ^ 2)
  have v23 : 0 ≤ C ^ 2 * f * m ^ 2 * N ^ 2 * b * L :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg C) hf0) hm2) pN2) hb0) hL0
  have a11b := mul_le_mul_of_nonneg_left hfR v23
  have v24 : 0 ≤ C ^ 2 * f * m ^ 2 * N ^ 2 * b * L * R := mul_nonneg v23 hR0
  have a11c := le_mul_of_one_le_right v24 (o hC hN1)
  have a12a := mul_le_mul_of_nonneg_left hSg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (pow_nonneg hm0 3))
  have g25 : 1 ≤ C ^ 3 * f * N * b := o (o (o hC31 hf) hN1) hb
  have a12b : m ≤ C ^ 3 * f * N ^ 2 * b := by
    have := le_mul_of_one_le_right hN0 g25
    linarith
  have a12c := mul_le_mul_of_nonneg_left a12b (mul_nonneg hm2 hPPF)
  have v27 : 0 ≤ C * f * b * N * m ^ 2 := mul_nonneg (mul_nonneg (mul_nonneg pCf hb0) hN0) hm2
  have a13a := mul_le_mul_of_nonneg_left hSg v27
  have a13b := le_mul_of_one_le_right (mul_nonneg v27 hPPF) (o hC2 hN1)
  have v28 : 0 ≤ C * f * m ^ 2 * N ^ 2 * L * b :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg pCf hm2) pN2) hL0) hb0
  have a14 := le_mul_of_one_le_right v28 (o (o hC2 hR1) hN1)
  have v29 : 0 ≤ C * f * m ^ 2 * N ^ 2 * b := mul_nonneg (mul_nonneg (mul_nonneg pCf hm2) pN2) hb0
  have a15a := mul_le_mul_of_nonneg_left hSg v29
  have a15b := le_mul_of_one_le_right (mul_nonneg v29 hPPF) hC2
  have hX0 : 0 ≤ C ^ 3 * f * m ^ 2 * R * N ^ 3 * b * L :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC30 hf0) hm2) hR0) hN3) hb0) hL0
  have hY0 : 0 ≤ C ^ 3 * f * m ^ 2 * N ^ 2 * PPF * b :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC30 hf0) hm2) pN2) hPPF) hb0
  linarith
end Formalism.L2.Indef.Tree
