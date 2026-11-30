-- Prove2me | solution 1 for GlobalTheory.Dict.SumFree.le_sup_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:56:44.050682+00:00
-- url     : https://prove2.me/submissions/c02bf951-8ca7-4038-bc98-46970cb82296

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_be.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariant
import Definitions.hex_6b.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ProjProjOfGood
import Definitions.hex_52.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SumMovedVacuumTranslatesEqFreeRowTestFunction
import Theorems.hex_39.hex_0a.Thm_GlobalTheory_Dict_SumFree_smul_tens_left
import Theorems.hex_90.hex_4a.Thm_GlobalTheory_Dict_SumFree_int_smul_tens

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.Dict
open scoped ComplexConjugate Real Classical
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.SumFree
open GlobalTheory.SW.TensLat GlobalTheory.SW.RecSum
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} {X : Data E r}
namespace GlobalTheory.Dict.SumFree
theorem _root_.solution {M : ℕ} {Λ' Λ'' : Lt E n} {𝔭 : Ideal (𝓞 E)} (hΛ' : Λ' ∈ Vset E n M)
    (hM : ((M : 𝓞 E) * M) ∈ 𝔭) (h2 : 𝔭 • Λ' ≤ Λ'') (S : Lt E r) :
    tens Λ' S ≤ (tens Λ' S ⊓ tens (stdL E n) S) ⊔ (tens Λ' S ⊓ tens Λ'' S) := by
  intro y hy
  obtain ⟨s, -, hs, h1, -⟩ := hΛ'.2.2
  obtain ⟨a, b, hab⟩ : IsCoprime (s : ℤ) ((M : ℤ) * M) :=
    (Nat.isCoprime_iff_coprime.2 hs).mul_right (Nat.isCoprime_iff_coprime.2 hs)
  have e : y = a • (s : E) • y + b • (((M : 𝓞 E) * M : 𝓞 E) : E) • y := by
    rw [← Int.cast_smul_eq_zsmul E, ← Int.cast_smul_eq_zsmul E, smul_smul, smul_smul, ← add_smul]
    have : (a : E) * s + b * (((M : 𝓞 E) * M : 𝓞 E) : E) = 1 := by
      have := congrArg (Int.cast : ℤ → E) hab
      push_cast at this ⊢
      exact this
    rw [this, one_smul]
  rw [e]
  refine AddSubgroup.add_mem_sup (zsmul_mem (AddSubgroup.mem_inf.2 ⟨?_, smul_tens_left h1 hy⟩) _)
    (zsmul_mem (AddSubgroup.mem_inf.2 ⟨int_smul_tens _ hy, smul_tens_left
      (fun v hv => h2 (Submodule.smul_mem_smul hM hv)) hy⟩) _)
  exact int_smul_tens (s : 𝓞 E) hy
end GlobalTheory.Dict.SumFree
