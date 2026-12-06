-- Prove2me | solution 1 for ssc_d1_hermite_origin
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:15:39.170588+00:00
-- url     : https://prove2.me/submissions/4fac1003-d255-4da3-a7cd-9654ab367e64

import Definitions.hex_ff.hex_3e.Def_SscHermiteTerm
import Theorems.hex_a4.hex_2f.Thm_ssc_d1_rational_weight
import Theorems.hex_83.hex_ab.Thm_ssc_d1_grid_weight_coordinates
import Theorems.hex_34.hex_5e.Thm_ssc_d1_centered_kernel

open Ssc Ssc.D1

theorem solution : HermiteTerm.AtOrigin := by
  intro a c t u h
  let rep := centeredGridRep c
  have coords := ssc_d1_grid_weight_coordinates rep (fun j=>(ssc_d1_centered_kernel c t j).1) u h t
  rw [RationalHorner.poly,ssc_d1_rational_weight,←coords.2,Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_C,Polynomial.eval_X,HermiteTerm.realPoint]
  have eq : (rep t:ℚ)+(2:ℚ)^(a+1)*(-(rep t:ℚ)/(2:ℚ)^(a+1))=0 := by field_simp <;> ring
  exact (congrArg (gridWeightPoly rep u h t).eval eq).trans coords.1
