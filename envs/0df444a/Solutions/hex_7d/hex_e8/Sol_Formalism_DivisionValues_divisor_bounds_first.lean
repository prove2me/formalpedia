-- Prove2me | solution 1 for Formalism.DivisionValues.divisor_bounds_first
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-24T08:56:21.834486+00:00
-- url     : https://prove2.me/submissions/370f333e-73db-4fb8-b54f-7ae9a6b9eb4f

import Mathlib
import Definitions.hex_ab.hex_28.Def_Formalism_QuotientMetricDivisors_ClassSumDualLe
import Definitions.hex_a1.hex_4f.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_RatHerm
import Definitions.hex_a8.hex_2b.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_IdxChange
import Definitions.hex_47.hex_f2.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_LocBasis
import Definitions.hex_8c.hex_29.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ReductionLemmaFirst
import Definitions.hex_b9.hex_0e.Def_Lemmata_HermitianVanishing_KeyZero
import Definitions.hex_1d.hex_01.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_AuxStatement14
import Theorems.hex_75.hex_6f.Thm_Formalism_DivisionValues_exponent_index_lattice_E_inj
import Theorems.hex_5e.hex_89.Thm_Formalism_DivisionValues_sectioned_dual_lattice
import Theorems.hex_9e.hex_c8.Thm_Formalism_DivisionValues_exponent_index_lattice_mem_cutLat
import Theorems.hex_26.hex_20.Thm_Formalism_DivisionValues_exponent_index_lattice_mem_matLat
import Theorems.hex_80.hex_db.Thm_Formalism_DivisionValues_exponent_index_lattice_mulVec_osmul
import Theorems.hex_53.hex_6f.Thm_Formalism_DivisionValues_exponent_index_lattice_cut_isLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.DivisionValues
open exponent_index_lattice RationalHermitianForm
namespace Formalism.DivisionValues
theorem _root_.solution : BoundsI := by
  intro K _ _ _ n' n H' hH hdet E Pr hO A B hA s hs G hG
  refine ⟨cut_isLattice E (E_inj hO) A hA, ?_⟩
  intro x hx
  rw [sectioned_dual_lattice K n' n H' hH hdet E Pr hO A hA] at hx
  obtain ⟨y, hy, rfl⟩ := (mem_matLat Pr _ x).mp hx
  rw [mem_cutLat]
  have h1 := hG _ (hs y hy)
  convert h1 using 1
  rw [mulVec_osmul, mulVec_osmul, Matrix.mulVec_mulVec, Nat.cast_mul, smul_smul]
end Formalism.DivisionValues
