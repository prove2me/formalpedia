-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.span_productBasis_eq_multihomogeneous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:18:19.915527+00:00
-- url     : https://prove2.me/submissions/28149b7a-185e-4429-a45a-6acdfa8cb5a6

import Definitions.hex_20.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_GlOperatorsFormRepresentation
import Definitions.hex_d0.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LiePolarizationDerEqZeroOfDisjoint
import Definitions.hex_bb.hex_d7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_StandardPathBasisAnyRing
import Definitions.hex_59.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_RenameMulRenameMemSpanProductBasis
import Theorems.hex_04.hex_a6.Thm_Formalism_MainNotions_G_ColumnFamilies_multideg_mapDomain_headVar
import Theorems.hex_ff.hex_d4.Thm_Formalism_MainNotions_G_ColumnFamilies_multideg_mapDomain_tailVar
import Theorems.hex_74.hex_fa.Thm_Formalism_MainNotions_G_ColumnFamilies_multideg_add_apply
import Theorems.hex_bb.hex_c2.Thm_Formalism_MainNotions_G_ColumnFamilies_productBasis_mem_multihomogeneous
import Theorems.hex_06.hex_54.Thm_Formalism_MainNotions_G_ColumnFamilies_rename_mul_rename_mem_span_productBasis
import Theorems.hex_6d.hex_f8.Thm_Formalism_MainNotions_G_ColumnFamilies_finsupp_eq_head_add_tail
import Theorems.hex_7d.hex_57.Thm_Formalism_MainNotions_G_ColumnFamilies_monomial_mem_multihomogeneous_multideg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints Formalism.MainNotions.LemmaBAlt
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution (R : Type) [CommRing R] (N r K : ℕ) (LL : Letters (Fin N)) (B : Fin N → ℕ) :
    Submodule.span R (Set.range (pvec R r K LL B)) = Pol R (r + K) B := by
  classical
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact productBasis_mem_multihomogeneous R N r K LL B x
  · intro G hG
    rw [Pol, MvPolynomial.mem_restrictSupport_iff] at hG
    rw [G.as_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hB := hG (Finset.mem_coe.2 hm)
    set m1 := m.comapDomain plVar (headVar_injective N r K).injOn with hm1
    set m2 := m.comapDomain tanVar (tailVar_injective N r K).injOn with hm2
    have hs : m = m1.mapDomain plVar + m2.mapDomain tanVar := finsupp_eq_head_add_tail m
    have hmon : monomial m (coeff m G) = coeff m G •
        (rename (plVar (K := K)) (monomial m1 (1 : R)) * rename (tanVar (r := r)) (monomial m2 (1 : R))) := by
      rw [rename_monomial, rename_monomial, monomial_mul, ← hs, smul_monomial, one_mul, smul_eq_mul, mul_one]
    rw [hmon]
    refine Submodule.smul_mem _ _ (rename_mul_rename_mem_span_productBasis R N r K LL B (b' := fun i => multideg m1 i)
      (b'' := fun i => multideg m2 i) ?_ (monomial_mem_multihomogeneous_multideg R m1) (monomial_mem_multihomogeneous_multideg R m2))
    intro i
    have := hB i
    rw [hs, multideg_add_apply, multideg_mapDomain_headVar, multideg_mapDomain_tailVar] at this
    exact this
end Formalism.MainNotions.G.ColumnFamilies
