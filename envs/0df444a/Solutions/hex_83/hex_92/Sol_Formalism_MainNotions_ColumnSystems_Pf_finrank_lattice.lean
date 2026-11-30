-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.finrank_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:44:52.015912+00:00
-- url     : https://prove2.me/submissions/1e372cf2-99e9-4294-ae7a-aab85a867dcd

import Definitions.hex_8e.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ExtendedStatementOfParts
import Definitions.hex_d0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptFin
import Definitions.hex_45.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TotalDegreeEplus
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {O E : Type} [CommRing O] [IsDomain O] [AddCommGroup E] [Module O E] [Module (KK O) E]
    [IsScalarTower O (KK O) E] (V : Submodule (KK O) E) (L : Submodule O E) (hLV : ∀ x ∈ L, x ∈ V)
    (habs : ∀ v ∈ V, ∃ s : O, s ≠ 0 ∧ s • v ∈ L) : Module.finrank O L = Module.finrank (KK O) V := by
  let f : L →ₗ[O] V :=
    { toFun := fun x => ⟨x.1, hLV x.1 x.2⟩
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl }
  have : IsLocalizedModule (nonZeroDivisors O) f :=
    { map_units := by
        intro x
        rw [Module.End.isUnit_iff]
        have hx : algebraMap O (KK O) (x : O) ≠ 0 := by
          intro h
          exact nonZeroDivisors.coe_ne_zero x ((map_eq_zero_iff _ (IsFractionRing.injective O (KK O))).1 h)
        constructor
        · intro v v' hv
          have hv' : (x : O) • v = (x : O) • v' := hv
          rw [← algebraMap_smul (KK O) (x : O) v, ← algebraMap_smul (KK O) (x : O) v'] at hv'
          exact smul_right_injective V hx hv'
        · intro v
          refine ⟨(algebraMap O (KK O) (x : O))⁻¹ • v, ?_⟩
          show (x : O) • ((algebraMap O (KK O) (x : O))⁻¹ • v) = v
          rw [← algebraMap_smul (KK O) (x : O), smul_smul, mul_inv_cancel₀ hx, one_smul]
      surj := by
        intro y
        obtain ⟨s, hs, hm⟩ := habs y.1 y.2
        exact ⟨(⟨s • y.1, hm⟩, ⟨s, mem_nonZeroDivisors_of_ne_zero hs⟩), rfl⟩
      exists_of_eq := by
        intro x₁ x₂ h
        refine ⟨1, ?_⟩
        have : x₁ = x₂ := Subtype.ext (congrArg (fun z : V => z.1) h)
        rw [this] }
  rw [← IsLocalizedModule.finrank_eq (nonZeroDivisors O) f le_rfl]
  exact (IsFractionRing.finrank_right_eq O (KK O) V).symm
end Formalism.MainNotions.ColumnSystems.Pf
