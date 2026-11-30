-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.C0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:46:07.981661+00:00
-- url     : https://prove2.me/submissions/00b291e2-bd98-4ee5-b094-d2d1d0caa93e

import Definitions.hex_06.hex_63.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_QuotientDistinguishedTorsionFree
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.Filtration
import Definitions.hex_ee.hex_af.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_MemPairOfMemSingle
import Theorems.hex_97.hex_be.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_Cont_enat_le_of_forall
import Theorems.hex_97.hex_05.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_Cont_mem_iff_le
import Theorems.hex_05.hex_a9.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_Cont_smul_mk
import Theorems.hex_5a.hex_aa.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_WeierD_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {ϖ : O} (hϖ : Irreducible ϖ)
include hϖ
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
theorem _root_.solution {g : O⟦X⟧} (hg : IsDist g) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι O (O⟦X⟧ ⧸ Ideal.span {g})) (f : O⟦X⟧) :
    cont ϖ g f = ⨅ i, IsDiscreteValuationRing.addVal O (b.repr (Ideal.Quotient.mk _ f) i) := by
  have key : ∀ k : ℕ, f ∈ Ideal.span {C ϖ ^ k, g} ↔
      ∀ i, ϖ ^ k ∣ b.repr (Ideal.Quotient.mk (Ideal.span {g}) f) i := by
    intro k
    constructor
    · intro h
      obtain ⟨a, d, had⟩ := Ideal.mem_span_pair.mp h
      have hq : Ideal.Quotient.mk (Ideal.span {g}) f = ϖ ^ k • Ideal.Quotient.mk (Ideal.span {g}) a := by
        rw [Cont.smul_mk, Ideal.Quotient.eq, Ideal.mem_span_singleton']
        exact ⟨d, by rw [map_pow]; linear_combination had⟩
      intro i
      rw [hq, map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact dvd_mul_right _ _
    · intro h
      choose c hc using h
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (b.equivFun.symm c)
      have hx : Ideal.Quotient.mk (Ideal.span {g}) f = ϖ ^ k • Ideal.Quotient.mk (Ideal.span {g}) a := by
        apply b.repr.injective
        ext i
        have e1 := congrFun (b.equivFun.apply_symm_apply c) i
        rw [Module.Basis.equivFun_apply] at e1
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, hc i, ha, e1]
      rw [Cont.smul_mk, Ideal.Quotient.eq, Ideal.mem_span_singleton'] at hx
      obtain ⟨d, hd⟩ := hx
      rw [map_pow] at hd
      exact Ideal.mem_span_pair.mpr ⟨a, d, by linear_combination hd⟩
  have key2 : ∀ k : ℕ, (k : ℕ∞) ≤ cont ϖ g f ↔
      (k : ℕ∞) ≤ ⨅ i, IsDiscreteValuationRing.addVal O (b.repr (Ideal.Quotient.mk _ f) i) := by
    intro k
    rw [← Cont.mem_iff_le ϖ g f k, key k, le_iInf_iff]
    apply forall_congr'
    intro i
    rw [← IsDiscreteValuationRing.addVal_le_iff_dvd, IsDiscreteValuationRing.addVal_pow,
      IsDiscreteValuationRing.addVal_uniformizer hϖ, nsmul_one]
  exact le_antisymm (Cont.enat_le_of_forall fun k hk => (key2 k).mp hk)
    (Cont.enat_le_of_forall fun k hk => (key2 k).mpr hk)
end Formalism.MainNotions.N.FrobeniusPowerSeries
