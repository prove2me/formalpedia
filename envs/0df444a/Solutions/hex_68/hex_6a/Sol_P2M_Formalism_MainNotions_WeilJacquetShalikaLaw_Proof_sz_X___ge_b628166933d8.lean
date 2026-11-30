-- Prove2me | solution 1 for P2M_Formalism_MainNotions_WeilJacquetShalikaLaw_Proof_sz_X___ge_b628166933d8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:37:08.504393+00:00
-- url     : https://prove2.me/submissions/57ba99bb-a1aa-4599-a4b5-d498b13393b0

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers_FirstTermSizeBound
import Theorems.hex_a7.hex_d3.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_Proof_sz_n_pos
import Theorems.hex_fe.hex_04.Thm_P2M_Formalism_MainNotions_WeilJacquetShalikaLaw_Proof_sz_X___2d6e8ed2e58d
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions Formalism.MainNotions.WeilJacquetShalikaLaw
open Formalism Formalism.MainNotions Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.MainNotions.WeilJacquetShalikaLaw.Proof
namespace Formalism.MainNotions.WeilJacquetShalikaLaw.Proof
theorem _root_.solution (s : Scale) (R : Ranks) : Real.exp 1 ≤ s.X'' R.n := by
  have hn := sz_n_pos R
  rw [sz_X'' s R.n hn]
  have hx := s.one_lt_alt
  have hn1 : (1 : ℝ) ≤ R.n := by exact_mod_cast hn
  have hX : Real.exp 1 ≤ s.X' := by
    unfold Scale.X'
    apply Real.exp_le_exp.mpr
    exact Real.one_le_rpow hx.le (by linarith [s.eps_pos])
  have h1 : 1 ≤ s.x * R.n := by nlinarith
  have hX0 : 0 < s.X' := lt_of_lt_of_le (Real.exp_pos 1) hX
  have h2 := mul_le_mul_of_nonneg_right h1 hX0.le
  linarith
end Formalism.MainNotions.WeilJacquetShalikaLaw.Proof
