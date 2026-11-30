-- Prove2me | solution 1 for GlobalTheory.Dict.SumFree.heis_heis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:54:34.373192+00:00
-- url     : https://prove2.me/submissions/bef53df2-dcee-45a8-a674-4140ea037f97

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_be.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariant
import Definitions.hex_6b.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ProjProjOfGood
import Definitions.hex_52.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SumMovedVacuumTranslatesEqFreeRowTestFunction
import Theorems.hex_4f.hex_f7.Thm_GlobalTheory_SW_RecSum_half_mem
import Theorems.hex_30.hex_cb.Thm_GlobalTheory_SW_RecSum_tens_mono
import Theorems.hex_05.hex_a6.Thm_GlobalTheory_SW_TensLat_EF_eq_bilin
import Theorems.hex_5e.hex_a7.Thm_GlobalTheory_SW_TensLat_tens_selfDual
import Theorems.hex_c6.hex_c1.Thm_GlobalTheory_SW_TensVac_laws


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
variable {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} (idx : Fin g ≃ X.Ψ × Fin r) (hs : IsSympl X bas)
  (he : Even n)
include idx hs he
namespace GlobalTheory.Dict.SumFree
theorem _root_.solution {M : ℕ} {Λ : Lt E n} (hΛ : Λ ∈ Vset E n M) {L : Lt E r} (hL : SelfD X L)
    {𝔠 : Ideal (𝓞 E)} {y δ : Matrix (Fin n) (Fin r) E}
    (hy : y ∈ tens Λ ((Ideal.span {2} * 𝔠) • L)) (hδ : δ ∈ tens Λ ((Ideal.span {2} * 𝔠) • L))
    {v : TF n g} (hv : IsSB v) : heisG X bas y (heisG X bas δ v) = heisG X bas (y + δ) v := by
  obtain ⟨y', hy', rfl⟩ := half_mem hΛ hy
  obtain ⟨k, hk⟩ := (tens_selfDual hΛ hL y').1 (tens_mono Λ Submodule.smul_le_right hy') _
    (tens_mono Λ Submodule.smul_le_right hδ)
  have h3 : ∑ i, EF X ((2 • y') i) (δ i) = 2 * k := by
    rw [← hk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : (2 • y') i = 2 • y' i := rfl
    rw [e, EF_eq_bilin, EF_eq_bilin, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
  rw [(TensVac.laws idx hs he _ hv).2.2.1, h3,
    show -(π * I * (((2 : ℚ) * k : ℚ) : ℂ)) = ((-k : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I, one_smul]
end GlobalTheory.Dict.SumFree
