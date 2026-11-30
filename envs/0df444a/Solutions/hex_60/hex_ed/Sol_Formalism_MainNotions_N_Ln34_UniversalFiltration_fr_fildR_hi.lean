-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.UniversalFiltration.fr_fildR_hi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T21:55:18.083044+00:00
-- url     : https://prove2.me/submissions/d073aef7-6972-4e7c-a0ca-39d8ed4df0ee

import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_fe.hex_e5.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrMultVOfNotJump
import Theorems.hex_f1.hex_36.Thm_Formalism_MainNotions_N_Ln34_UniversalFiltration_fr_filV_anti
import Theorems.hex_2e.hex_68.Thm_Formalism_MainNotions_N_Ln34_UniversalFiltration_fr_filV_sep
import Theorems.hex_ab.hex_93.Thm_Formalism_MainNotions_N_Ln34_UniversalFiltration_fr_fildR_anti

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.UniversalFiltration
open Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
variable (ρ : Representation LL G V)
namespace Formalism.MainNotions.N.Ln34.UniversalFiltration
theorem _root_.solution (τ : K →ₐ[Qp] LL) [FiniteDimensional LL ↥(DdRE PD ρ τ)] :
    ∃ hi : ℤ, ∀ a, hi ≤ a → FildR PD ρ τ a = ⊥ := by
  classical
  have hfd : ∀ a, FiniteDimensional LL ↥(FildR PD ρ τ a) := fun a =>
    Submodule.finiteDimensional_of_le inf_le_left
  have hex : ∃ n : ℕ, ∃ a : ℤ, finrank LL ↥(FildR PD ρ τ a) = n := ⟨_, 0, rfl⟩
  obtain ⟨a0, ha0⟩ := Nat.find_spec hex
  have hmin : ∀ a, finrank LL ↥(FildR PD ρ τ a0) ≤ finrank LL ↥(FildR PD ρ τ a) := by
    intro a
    rw [ha0]
    exact Nat.find_min' hex ⟨a, rfl⟩
  haveI := hfd a0
  have hstab : ∀ a, a0 ≤ a → FildR PD ρ τ a = FildR PD ρ τ a0 := fun a ha =>
    Submodule.eq_of_le_of_finrank_le (fr_fildR_anti PD ρ τ ha) (hmin a)
  have hbot : FildR PD ρ τ a0 = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    apply fr_filV_sep PD (LL := LL) x
    intro b
    rcases le_total a0 b with h | h
    · rw [← hstab b h] at hx
      exact hx.2
    · exact fr_filV_anti PD h hx.2
  exact ⟨a0, fun a ha => by rw [hstab a ha, hbot]⟩
end Formalism.MainNotions.N.Ln34.UniversalFiltration
