-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HodgeChar0.mem_iSup_of_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:15:03.796331+00:00
-- url     : https://prove2.me/submissions/6424459f-48fa-4572-87d6-90cc966f8f3a

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_8d.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGenericStatement
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_04.hex_dc.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RegularUnitPoints
import Definitions.hex_5e.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptAwayFromPrimes
import Theorems.hex_4e.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_add
import Theorems.hex_92.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_smul
import Theorems.hex_05.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_add
import Theorems.hex_84.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeChar0
variable {Ω E : Type} [Field Ω] [AddCommGroup E] [Module Ω E] {R : Subring Ω}
namespace GlobalTheory.CompanionTheory.Ar.HodgeChar0
theorem _root_.solution {I : Type} [Fintype I] [DecidableEq I] (V : I → Submodule Ω E) (hind : iSupIndep V)
    (htop : ⨆ s, V s = ⊤) (r : I → ℕ) (b : ∀ s, Fin (r s) → E) (hli : ∀ s, LinearIndependent Ω (b s))
    (hsp : ∀ s, Submodule.span Ω (Set.range (b s)) = V s) (P : I → Submodule R E)
    (hP : ∀ s, P s = Submodule.span R (Set.range (b s))) (x : E)
    (hx : ∀ w : Module.Dual Ω E, (∀ s, ∀ e ∈ P s, w e ∈ R) → w x ∈ R) : x ∈ ⨆ s, P s := by
  have hint : DirectSum.IsInternal V := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop
  let B : ∀ s, Module.Basis (Fin (r s)) Ω (V s) := fun s =>
    (Module.Basis.span (hli s)).map (LinearEquiv.ofEq _ _ (hsp s))
  let C := hint.collectedBasis B
  have hC : ∀ s i, C ⟨s, i⟩ = b s i := fun s i => by
    simp [C, B, DirectSum.IsInternal.collectedBasis_coe, Module.Basis.span_apply]
  have hcoord : ∀ j, C.repr x j ∈ R := by
    intro j
    refine hx (C.coord j) fun s e he => ?_
    rw [hP s] at he
    induction he using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      rw [← hC, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    | zero => simpa using zero_mem R
    | add y z _ _ hy hz => simpa using add_mem hy hz
    | smul c y _ hy =>
      have : C.coord j (c • y) = (c : Ω) * C.coord j y := by
        show C.coord j ((c : Ω) • y) = _
        rw [map_smul, smul_eq_mul]
      rw [this]
      exact mul_mem c.2 hy
  rw [← C.sum_repr x]
  refine Submodule.sum_mem _ fun j _ => ?_
  have hm : C j ∈ P j.1 := by
    obtain ⟨s, i⟩ := j
    rw [hC, hP s]
    exact Submodule.subset_span ⟨i, rfl⟩
  exact (⨆ s, P s).smul_mem (⟨_, hcoord j⟩ : R) (Submodule.mem_iSup_of_mem _ hm)
end GlobalTheory.CompanionTheory.Ar.HodgeChar0
