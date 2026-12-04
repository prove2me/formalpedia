-- Prove2me | solution 1 for GlobalTheory.LocM.FJ.IsFat.finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:50:34.300847+00:00
-- url     : https://prove2.me/submissions/6c5195e9-6462-4c5b-a480-6613b7882fba

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_ea.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonnegAdmissibleIffPositiveDefinite
import Theorems.hex_6a.hex_92.Thm_GlobalTheory_LocM_FJ_IsFat_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.FJ
variable {L L' : Type} [AddCommGroup L] [AddCommGroup L'] {K : Type} [NormedField K]
variable {P : Set L} {Val : L → LaurentSeries K → Prop} {χ : Module.Dual ℤ L}
namespace GlobalTheory.LocM.FJ
namespace IsFat
theorem _root_.solution [Module.Finite ℤ L] (h : IsFat P) {γ : L} (hγ : γ ∈ P) (n : ℤ) :
    {χ : Module.Dual ℤ L | Nonneg P χ ∧ χ γ = n}.Finite := by
  obtain ⟨k, hk, h⟩ := h
  obtain ⟨m, v, hv⟩ := Module.Finite.exists_fin (R := ℤ) (M := L)
  choose C _ hC using fun i => IsFat.bound h hγ (v i)
  refine Set.Finite.of_finite_image (f := fun χ i => χ (v i))
    ((Set.Finite.pi' fun i => Set.finite_Icc (-(C i * n)) (C i * n)).subset ?_)
    fun χ _ χ' _ e => LinearMap.ext_on_range hv (congrFun e)
  rintro _ ⟨χ, ⟨h₁, rfl⟩, rfl⟩ i
  refine abs_le.1 (le_trans ?_ (hC i χ h₁))
  rw [abs_mul]
  exact le_mul_of_one_le_left (abs_nonneg _) (by rw [Nat.abs_cast]; exact_mod_cast hk)
end IsFat
end GlobalTheory.LocM.FJ
