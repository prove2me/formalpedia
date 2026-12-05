-- Prove2me | solution 1 for GlobalTheory.WildAdditive.exists_pow_nsmul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:15:10.599043+00:00
-- url     : https://prove2.me/submissions/ac41a587-78eb-4cbb-9716-0d2f1e0e0769

import Mathlib
import Definitions.hex_6e.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GlobalCore
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_b1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FixedOfPowFixed
import Definitions.hex_57.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WildInertiaKilledByAdditiveLocallyConstant
import Theorems.hex_58.hex_80.Thm_GlobalTheory_WildAdditive_not_isUnit_natCast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
open GlobalTheory GlobalTheory.WildAdditive
theorem solution (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] (x : KOG O 1) :
    ∃ n : ℕ, l ^ n • x = 0 := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := O) (y 0)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O

  have hl : (l : O) ∈ IsLocalRing.maximalIdeal O :=
    (IsLocalRing.mem_maximalIdeal _).mpr (not_isUnit_natCast l O)
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ, Ideal.mem_span_singleton] at hl

  obtain ⟨k, hk⟩ :=
    IsDiscreteValuationRing.associated_pow_irreducible (nonZeroDivisors.ne_zero hb) hϖ
  obtain ⟨c, hc⟩ := hk.dvd.trans (pow_dvd_pow_of_dvd hl k)
  refine ⟨k, ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  unfold stdG
  rw [LinearMap.mem_range]
  refine ⟨fun _ => c * a, ?_⟩
  funext j
  have hj : j = 0 := Subsingleton.elim j 0
  subst hj
  have hb' : algebraMap O (FractionRing O) b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have hlk : ((l ^ k : ℕ) : FractionRing O) =
      algebraMap O (FractionRing O) b * algebraMap O (FractionRing O) c := by
    rw [← map_mul, ← hc, map_pow, map_natCast, Nat.cast_pow]
  simp only [LinearMap.compLeft_apply, Function.comp_apply, Algebra.linearMap_apply, Pi.smul_apply,
    nsmul_eq_mul, ← hab]
  rw [hlk, map_mul]
  field_simp
