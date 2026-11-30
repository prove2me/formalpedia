-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.finiteTestFun_mul_toIdele_mul_cpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:17:46.255993+00:00
-- url     : https://prove2.me/submissions/6e81c8cb-4747-4ede-b700-1e366fe8613d

import Mathlib
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_68.hex_65.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFinite
import Theorems.hex_8f.hex_3b.Thm_GroundTheory_Global_HeckeCharacter_idealOfExponents_ne_bot
import Theorems.hex_a0.hex_5a.Thm_GroundTheory_Global_HeckeCharacter_finiteTestFun_mul_toIdele
import Theorems.hex_b5.hex_6d.Thm_GroundTheory_Global_HeckeCharacter_finiteModule_ofFinite_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Topology Filter
  MeasureTheory WithZero
open scoped NumberField.AdeleRing nonZeroDivisors
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)
namespace GroundTheory.Global.HeckeCharacter
theorem _root_.solution (b : (FiniteAdeleRing (𝓞 K) K)ˣ) (s : ℂ) :
    χ.finiteTestFun b * (χ.toIdele (ofFinite b) : ℂ) * ((finiteModule (ofFinite b) : ℝ) : ℂ) ^ s =
      χ.orderTerm s (ordFinsupp K (ofFinite b)) := by
  rw [χ.finiteTestFun_mul_toIdele, orderTerm]
  by_cases hpos : ∀ v, 0 ≤ ord v (ofFinite b)
  · rw [if_pos hpos, if_pos (show ∀ v, 0 ≤ (ordFinsupp K (ofFinite b)) v from hpos),
      finiteModule_ofFinite_eq hpos]
    have hN : (0 : ℝ) < Ideal.absNorm (idealOfExponents (ordFinsupp K (ofFinite b))) := by
      have := idealOfExponents_ne_bot (K := K) (n := ordFinsupp K (ofFinite b)) hpos
      exact Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h ↦ this (Ideal.absNorm_eq_zero_iff.1 h))
    have harg : ((Ideal.absNorm (idealOfExponents (ordFinsupp K (ofFinite b))) : ℝ) : ℂ).arg ≠ Real.pi := by
      rw [Complex.ofReal_natCast, Complex.natCast_arg]
      exact Real.pi_pos.ne
    congr 1
    rw [Complex.ofReal_inv, Complex.inv_cpow _ _ harg, ← Complex.cpow_neg, Complex.ofReal_natCast]
  · rw [if_neg hpos, if_neg (show ¬ ∀ v, 0 ≤ (ordFinsupp K (ofFinite b)) v from hpos), zero_mul]
end GroundTheory.Global.HeckeCharacter
