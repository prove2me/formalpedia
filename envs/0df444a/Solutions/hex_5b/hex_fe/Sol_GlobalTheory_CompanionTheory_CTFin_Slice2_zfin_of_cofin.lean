-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CTFin.Slice2.zfin_of_cofin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:36:54.19068+00:00
-- url     : https://prove2.me/submissions/2234e56c-fec0-42ae-bfe2-abfdbbce176c

import Mathlib
import Definitions.hex_30.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneMemGoodCT
import Definitions.hex_1f.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimCoefficientsFiniteDetermining
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_fb.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CommuteCapOfCommuteEop
import Definitions.hex_f9.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermAuxiliaryStatementB
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTFin GlobalTheory.CompanionTheory.CTFin.Slice2
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {r s : ℕ}
namespace GlobalTheory.CompanionTheory.CTFin.Slice2
theorem _root_.solution {a : ℕ} {J : Set (Module.End ℂ (Sm E a))} (hJ : Cofin J) (φ : Sm E a) (h : ∀ z ∈ J, z φ = 0) :
    FiniteDimensional ℂ (Submodule.span ℂ ((fun z : Module.End ℂ (Sm E a) => z φ) '' Zalg E a)) := by
  obtain ⟨-, V, hV, hz⟩ := hJ
  let ev : Module.End ℂ (Sm E a) →ₗ[ℂ] Sm E a := LinearMap.applyₗ φ
  have hker : Submodule.span ℂ {y | ∃ x ∈ Zalg E a, ∃ j ∈ J, y = x * j} ≤ LinearMap.ker ev := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, -, j, hj, rfl⟩
    change x (j φ) = 0
    rw [h j hj, map_zero]
  refine Submodule.finiteDimensional_of_le (S₂ := V.map ev) (Submodule.span_le.2 ?_)
  rintro _ ⟨z, hzZ, rfl⟩
  obtain ⟨v, hv, y, hy, rfl⟩ := Submodule.mem_sup.1 (hz z hzZ)
  refine ⟨v, hv, ?_⟩
  have : y φ = 0 := hker hy
  change v φ = v φ + y φ
  rw [this, add_zero]
end GlobalTheory.CompanionTheory.CTFin.Slice2
