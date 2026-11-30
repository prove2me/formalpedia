-- Prove2me | solution 1 for GlobalTheory.Reg.CellChart.exists_fraction_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:44:03.026539+00:00
-- url     : https://prove2.me/submissions/f4fc13e4-6b70-46f1-93ab-7e6674ebf2b1

import Mathlib
import Definitions.hex_25.hex_da.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_RankOfQuasiIdem
import Definitions.hex_c7.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFractionField
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.CellChart
namespace GlobalTheory.Reg.CellChart
theorem _root_.solution (K O A : Type) [Field K] [CommRing O] [Algebra O K] [IsFractionRing O K]
    [CommRing A] [IsDomain A] (α : O →+* A) (hinj : Function.Injective α) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra K F) (i : A →+* F), Function.Injective i ∧
      i.comp α = (algebraMap K F).comp (algebraMap O K) ∧ ∀ x : F, ∃ a b : A, i b ≠ 0 ∧ x * i b = i a := by
  have h := IsFractionRing.injective A (FractionRing A)
  have h' : Function.Injective ((algebraMap A (FractionRing A)).comp α) := h.comp hinj
  obtain ⟨φ, hφ⟩ : ∃ φ : K →+* FractionRing A, ∀ o, φ (algebraMap O K o) = algebraMap A (FractionRing A) (α o) :=
    ⟨IsFractionRing.lift (K := K) h', fun o => IsFractionRing.lift_algebraMap h' o⟩
  refine ⟨FractionRing A, inferInstance, φ.toAlgebra, algebraMap A _, h,
    RingHom.ext fun o => (hφ o).symm, fun x => ?_⟩
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors A) x
  exact ⟨a, b, IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2, hab⟩
end GlobalTheory.Reg.CellChart
