-- Prove2me | solution 1 for GlobalTheory.LocGL.exists_unit_eq_mulShift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:49:05.893662+00:00
-- url     : https://prove2.me/submissions/3dfcad92-5e0d-4870-a834-d52ba8872cf1

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_e3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddCharConductorAndHaarIntegersExist
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Theorems.hex_90.hex_70.Thm_GlobalTheory_LocGL_exists_eq_mulShift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix MeasureTheory
open scoped Topology
open GlobalTheory GlobalTheory.LocGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.LocGL
theorem _root_.solution {ψ ψ' : AddChar k Circle} (hψ : Continuous ψ) (h1 : ψ ≠ 1) (h' : Continuous ψ')
    (h1' : ψ' ≠ 1) : ∃ a : kˣ, ψ' = ψ.mulShift (a : k) := by
  obtain ⟨a, ha⟩ := exists_eq_mulShift hψ h1 h'
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact h1' (by rw [ha, AddChar.mulShift_zero])
  exact ⟨Units.mk0 a ha0, by rw [Units.val_mk0]; exact ha⟩
end GlobalTheory.LocGL
