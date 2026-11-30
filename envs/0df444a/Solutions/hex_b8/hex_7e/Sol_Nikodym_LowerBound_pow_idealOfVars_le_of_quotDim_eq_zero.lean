-- Prove2me | solution 1 for Nikodym.LowerBound.pow_idealOfVars_le_of_quotDim_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:34:57.829253+00:00
-- url     : https://prove2.me/submissions/cdd78dda-eb77-4a4f-9da8-eff492ef7e2a

import Definitions.hex_a1.hex_d5.Def_Nikodym_LowerBound_Algebra_DimensionExtra
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Theorems.hex_7b.hex_94.Thm_Nikodym_LowerBound_IsHomogeneous_minimalPrimes_isHomogeneous
import Theorems.hex_d7.hex_3d.Thm_Nikodym_LowerBound_le_idealOfVars_of_isHomogeneous_of_ne_top
import Theorems.hex_15.hex_b2.Thm_Nikodym_LowerBound_eq_idealOfVars_of_quotDim_eq_zero
import Theorems.hex_dc.hex_b8.Thm_Nikodym_LowerBound_quotDim_anti


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Ideal
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {J : Ideal (MvPolynomial (Fin n) K)}
    (hJh : J.IsHomogeneous (homogeneousSubmodule (Fin n) K)) (h0 : quotDim J = 0) :
    ∃ N : ℕ, idealOfVars (Fin n) K ^ N ≤ J := by
  refine Ideal.exists_pow_le_of_le_radical_of_fg ?_ (idealOfVars_fg _ _)
  rw [← Ideal.sInf_minimalPrimes, le_sInf_iff]
  intro p hp
  haveI := hp.1.1
  have hph := IsHomogeneous.minimalPrimes_isHomogeneous _ hJh hp
  have hpm : p ≤ idealOfVars (Fin n) K :=
    le_idealOfVars_of_isHomogeneous_of_ne_top hp.1.1.ne_top hph
  have hp0 : quotDim p = 0 :=
    Nat.eq_zero_of_le_zero (h0 ▸ quotDim_anti hp.1.2 hp.1.1.ne_top)
  exact (eq_idealOfVars_of_quotDim_eq_zero hpm hp0).ge
end Nikodym.LowerBound
