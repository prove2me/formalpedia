-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.fg_of_integral_on_spanning_duals
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:05:03.098892+00:00
-- url     : https://prove2.me/submissions/cf24bbef-209b-4118-9e23-7696d056c89f

import Definitions.hex_7f.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_NablaDualLatticeOfIrreducibleLowestGenerated
import Definitions.hex_78.hex_aa.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_ContragredientLatticeFGOfIrreducible
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9e.hex_cf.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_add
import Theorems.hex_1f.hex_9b.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {V : Type*} [AddCommGroup V] [Module (KK O) V] [Module O V] [IsScalarTower O (KK O) V]
    [FiniteDimensional (KK O) V] (M : Submodule O V) (S : Set (Module.Dual (KK O) V))
    (hS : Submodule.span (KK O) S = ⊤) (hint : ∀ φ ∈ S, ∀ x ∈ M, Oval O (φ x)) : M.FG := by
  classical
  obtain ⟨b, hbS, hbspan, hbli⟩ := exists_linearIndependent (KK O) S
  have hfin : Finite b := hbli.finite

  let Φ : V →ₗ[KK O] (b → KK O) := LinearMap.pi fun φ => (φ : Module.Dual (KK O) V)
  have hΦ : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    rw [← Module.forall_dual_apply_eq_zero_iff (KK O) x]
    intro φ
    have hφ : φ ∈ Submodule.span (KK O) b := by rw [hbspan, hS]; exact Submodule.mem_top
    induction hφ using Submodule.span_induction with
    | mem ψ hψ => exact congrFun hx ⟨ψ, hψ⟩
    | zero => rfl
    | add a c _ _ ha hc => rw [LinearMap.add_apply, ha, hc, add_zero]
    | smul r a _ ha => rw [LinearMap.smul_apply, ha, smul_zero]
  let ΦO : V →ₗ[O] (b → KK O) := Φ.restrictScalars O
  have hΦO : Function.Injective ΦO := hΦ
  let L : Submodule O (b → KK O) := LinearMap.range ((Algebra.linearMap O (KK O)).compLeft b)
  have hL : L.FG := Submodule.fg_range _
  have hLN : IsNoetherian O L := isNoetherian_of_fg_of_noetherian L hL
  have hle : M.map ΦO ≤ L := by
    rintro _ ⟨x, hx, rfl⟩
    have h1 : ∀ φ : b, ∃ c : O, algebraMap O (KK O) c = (φ : Module.Dual (KK O) V) x :=
      fun φ => hint φ (hbS φ.2) x hx
    choose g hg using h1
    exact ⟨g, funext fun φ => hg φ⟩
  exact Submodule.fg_of_fg_map_injective ΦO hΦO (isNoetherian_submodule.1 hLN _ hle)
end Formalism.MainNotions.G.ColumnFamilies
