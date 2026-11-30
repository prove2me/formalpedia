-- Prove2me | solution 1 for GlobalTheory.KZ.StabHecke.map_U
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:39:42.440113+00:00
-- url     : https://prove2.me/submissions/dff1a0b4-28e3-435f-98ad-3d4c921a857e

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_a7.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionTowerIntegralityStatement
import Definitions.hex_76.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntMatrixActionMemHomogeneousPolyFunctionsStatement
import Definitions.hex_c0.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntMatrixPrimeDetCosetRepresentativesStatement
import Definitions.hex_b9.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiamondMatrixChosenDiamondMatrixGamma1Gamma0Statement
import Definitions.hex_e8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeLetterPreservesBasisSet
import Theorems.hex_89.hex_15.Thm_GlobalTheory_KZ_StabHecke_coset
import Theorems.hex_3f.hex_17.Thm_GlobalTheory_KZ_StabHecke_congruenceCondition_mul
import Theorems.hex_d8.hex_08.Thm_GlobalTheory_KZ_StabHecke_congruenceCondition_of_mem
import Theorems.hex_a2.hex_ff.Thm_GlobalTheory_KZ_StabHecke_mem_Gam_of_PP
import Theorems.hex_41.hex_80.Thm_GlobalTheory_KZ_StabHecke_det_eq_one_of_mul
import Theorems.hex_9c.hex_f6.Thm_GlobalTheory_KZ_StabHecke_PP_A
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.StabHecke
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.KZ.StabHecke
theorem _root_.solution {N l : ℕ} (hl : l.Prime) (γ : SL(2, ℤ)) (hγ : γ ∈ Gam N l) (j : Fin l) :
    ∃ j', ∃ g : SL(2, ℤ), g ∈ Gam N l ∧
      repU l j * (γ : Matrix (Fin 2) (Fin 2) ℤ) = (g : Matrix (Fin 2) (Fin 2) ℤ) * repU l j' := by
  have hm : (repU l j * (γ : Matrix (Fin 2) (Fin 2) ℤ)).det = l := by
    rw [Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe, mul_one]; simp [repU, Matrix.det_fin_two]
  have hPm : PP N l (repU l j * (γ : Matrix (Fin 2) (Fin 2) ℤ)) := congruenceCondition_mul (PP_A N l l j) (congruenceCondition_of_mem hγ)
  rcases coset l hl _ hm with ⟨g, hg⟩ | ⟨k, hk, g, hg⟩
  · exfalso
    have hdvd : (l : ℤ) ∣ (repU l j * (γ : Matrix (Fin 2) (Fin 2) ℤ)) 0 0 :=
      ⟨g 0 0, by rw [← hg]; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring⟩
    have hc := hPm.2.2.2.of_isCoprime_of_dvd_left hdvd
    rw [isCoprime_self, Int.isUnit_iff] at hc
    rcases hc with hc | hc
    · exact hl.one_lt.ne' (by exact_mod_cast hc)
    · have : (0 : ℤ) ≤ l := by positivity
      omega
  · have he : g * repU l ⟨k, hk⟩ = repU l j * (γ : Matrix (Fin 2) (Fin 2) ℤ) := by simpa [repU] using hg
    have hd : g.det = 1 := det_eq_one_of_mul hl.pos g _ _ he (by simp [repU, Matrix.det_fin_two]) hm
    refine ⟨⟨k, hk⟩, ⟨g, hd⟩, ?_, he.symm⟩
    exact mem_Gam_of_PP N l ⟨g, hd⟩ _ _ he (PP_A N l l k) hPm
end GlobalTheory.KZ.StabHecke
