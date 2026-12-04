-- Prove2me | solution 1 for Formalism.L2.Col.HeckeExHost.li_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:16:27.806759+00:00
-- url     : https://prove2.me/submissions/5c189eac-17a2-48eb-bdb4-14bc8de21617

import Mathlib
import Definitions.hex_be.hex_c8.Def_Formalism_LocalToGlobal_Columns_HeckeEx
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_a3.hex_81.Def_Formalism_LocalToGlobal_Columns_HeckeExHost
import Theorems.hex_fd.hex_7c.Thm_Formalism_L2_Col_HeckeExHost_algebraMap_ne_imaginary
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.Col.HeckeExHost
open Formalism.L2.Host Formalism.L2.Host.CharEx Formalism.L2.Col.HeckeEx Formalism.L2.DIV
open scoped Pointwise
variable {X : Fields}
namespace Formalism.L2.Col.HeckeExHost
theorem _root_.solution (hX : X.Ok) {s0 : X.E} (hne : s0 ≠ 0) (hc : star s0 = -s0) : LinearIndependent X.F ![(1 : X.E), s0] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have ht : t = 0 := by
    by_contra ht
    apply algebraMap_ne_imaginary hX hne hc (-s / t)
    rw [Algebra.smul_def, Algebra.smul_def, mul_one] at hst
    have htE : algebraMap X.F X.E t ≠ 0 := (map_ne_zero _).mpr ht
    rw [map_div₀, map_neg, div_eq_iff htE]
    linear_combination -hst
  subst ht
  refine ⟨?_, rfl⟩
  rw [zero_smul, add_zero, Algebra.smul_def, mul_one] at hst
  exact (map_eq_zero (algebraMap X.F X.E)).mp hst
end Formalism.L2.Col.HeckeExHost
