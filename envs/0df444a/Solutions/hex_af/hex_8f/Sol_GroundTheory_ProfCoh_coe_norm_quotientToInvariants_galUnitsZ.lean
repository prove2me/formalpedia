-- Prove2me | solution 1 for GroundTheory.ProfCoh.coe_norm_quotientToInvariants_galUnitsZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T17:08:50.860807+00:00
-- url     : https://prove2.me/submissions/553e4cfa-73e2-4b17-9694-22de51bafcfb

import Mathlib
import Definitions.hex_23.hex_0b.Def_GroundTheory_ProfiniteCohomology_CyclicCupProf
import Definitions.hex_77.hex_ec.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_BrauerInflation
import Definitions.hex_b9.hex_68.Def_GroundTheory_ProfiniteCohomology_InflationRestriction
import Definitions.hex_e0.hex_da.Def_GroundTheory_ProfiniteCohomology_CyclicCupBrauer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory groupCohomology GroundTheory.GroupCoh IntermediateField
variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L]
namespace GroundTheory.ProfCoh
theorem _root_.solution (U : OpenNormalSubgroup Gal(L/K))
    [Fintype (Gal(L/K) ⧸ (U : Subgroup Gal(L/K)))]
    (m : Representation.invariants ((galUnitsZ K L).ρ.comp (U : Subgroup Gal(L/K)).subtype)) :
    ((Additive.toMul
        ((((galUnitsZ K L).quotientToInvariants (U : Subgroup Gal(L/K))).ρ.norm m :
          Representation.invariants ((galUnitsZ K L).ρ.comp (U : Subgroup Gal(L/K)).subtype)) :
            Additive Lˣ) : Lˣ) : L) =
      algebraMap K L (Algebra.norm K (⟨((Additive.toMul m.1 : Lˣ) : L),
        mem_fixedField_of_mem_invariants_galUnits (U : Subgroup Gal(L/K)) (v := m.1) m.2⟩ :
          fixedField (U : Subgroup Gal(L/K)))) := by
  have : FiniteDimensional K (fixedField (U : Subgroup Gal(L/K))) :=
    inferInstanceAs (FiniteDimensional K (fixedFiniteGalois U).toIntermediateField)
  have : IsGalois K (fixedField (U : Subgroup Gal(L/K))) :=
    inferInstanceAs (IsGalois K (fixedFiniteGalois U).toIntermediateField)
  set y : fixedField (U : Subgroup Gal(L/K)) := ⟨((Additive.toMul m.1 : Lˣ) : L),
    mem_fixedField_of_mem_invariants_galUnits (U : Subgroup Gal(L/K)) (v := m.1) m.2⟩ with hy
  have hq : ∀ q : Gal(L/K) ⧸ (U : Subgroup Gal(L/K)),
      ((Additive.toMul ((((galUnitsZ K L).quotientToInvariants (U : Subgroup Gal(L/K))).ρ q m :
        Representation.invariants ((galUnitsZ K L).ρ.comp (U : Subgroup Gal(L/K)).subtype)) :
          Additive Lˣ) : Lˣ) : L) = ((quotientEquivGal U q y : fixedField (U : Subgroup Gal(L/K))) : L) := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H σ =>
      rw [quotientEquivGal_mk_apply]
      exact coe_galUnitsHom_apply K L σ _
  rw [Representation.norm, LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum, toMul_sum,
    Units.coe_prod]
  simp_rw [hq]
  rw [Fintype.prod_equiv (quotientEquivGal U).toEquiv
      (fun q => ((quotientEquivGal U q y : fixedField (U : Subgroup Gal(L/K))) : L))
      (fun τ => ((τ y : fixedField (U : Subgroup Gal(L/K))) : L)) (fun _ => rfl),
    ← IntermediateField.coe_prod, ← Algebra.norm_eq_prod_automorphisms]
  rfl
end GroundTheory.ProfCoh
