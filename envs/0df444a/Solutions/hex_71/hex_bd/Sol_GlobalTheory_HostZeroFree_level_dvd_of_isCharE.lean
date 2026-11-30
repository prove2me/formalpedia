-- Prove2me | solution 1 for GlobalTheory.HostZeroFree.level_dvd_of_isCharE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:28:28.245135+00:00
-- url     : https://prove2.me/submissions/4c21fa70-2a7b-4428-8277-c976770f778e

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_c6.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfEqOnCoprime
import Definitions.hex_d5.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RiemannZetaNeZeroOfMemIoo
import Definitions.hex_5a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DirichletLZeroSymmetry
import Definitions.hex_d3.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoprimeFourMulTwoPow
import Theorems.hex_3e.hex_94.Thm_GlobalTheory_HostZeroFree_level_dvd
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c5.hex_ba.Thm_GlobalTheory_QuadPrim_changeLevel_nat
import Theorems.hex_f6.hex_f5.Thm_GlobalTheory_QuadPrim_isPrimQuad_jacobi
import Theorems.hex_9c.hex_29.Thm_GlobalTheory_kronSym_neg_eq_jacobiSym_and_two


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.HostZeroFree
namespace GlobalTheory.HostZeroFree
theorem _root_.solution {n q d N : ℕ} [NeZero N] (hn : n ≠ 0) (hq : q.Prime) (hd : d.Prime)
    (hq4 : q % 4 = 3) (hd4 : d % 4 = 3) {χ : DirichletCharacter ℂ N}
    (h : GlobalTheoryTheory.IsCharE n q d χ) : N ∣ 4 * n * q * d := by
  obtain ⟨hp, i, ξ, hξ, hv⟩ := h
  obtain ⟨hK, -⟩ := GlobalTheory.kronSym_neg_eq_jacobiSym_and_two
  have hM : 4 * n * q * d ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hn) hq.ne_zero) hd.ne_zero
  have : NeZero (4 * n * q * d) := ⟨hM⟩
  obtain ⟨⟨α, -, hα⟩, -⟩ := QuadPrim.isPrimQuad_jacobi hd (by omega)
  obtain ⟨⟨β, -, hβ⟩, -⟩ := QuadPrim.isPrimQuad_jacobi hq (by omega)
  have d1 : d ∣ 4 * n * q * d := dvd_mul_left _ _
  have d2 : q ∣ 4 * n * q * d := (dvd_mul_left _ _).mul_right _
  have d3 : 4 * n ∣ 4 * n * q * d := (dvd_mul_right _ _).mul_right _
  have hpos : ∀ a : ℕ, a.Coprime (4 * n * q * d) → 0 < a := by
    intro a ha
    rcases Nat.eq_zero_or_pos a with rfl | h
    · have := Nat.eq_one_of_dvd_one ((Nat.coprime_zero_left _).mp ha ▸ d1)
      omega
    · exact h
  have hch : ∀ a : ℕ, a.Coprime (4 * n * q * d) →
      GlobalTheoryTheory.chDir d a = DirichletCharacter.changeLevel d1 α (a : ZMod (4 * n * q * d)) := by
    intro a ha
    rw [GlobalTheoryTheory.chDir, GlobalTheoryTheory.kron, hK d a hd4 (hpos a ha), QuadPrim.changeLevel_nat _ _ ha, hα]
  have hps : ∀ a : ℕ, a.Coprime (4 * n * q * d) →
      GlobalTheoryTheory.psDir q a = DirichletCharacter.changeLevel d2 β (a : ZMod (4 * n * q * d)) := by
    intro a ha
    rw [GlobalTheoryTheory.psDir, GlobalTheoryTheory.kron, hK q a hq4 (hpos a ha), QuadPrim.changeLevel_nat _ _ ha, hβ]
  have hex : ∃ ψ : DirichletCharacter ℂ (4 * n * q * d), ∀ a : ℕ, a.Coprime (4 * n * q * d) →
      GlobalTheoryTheory.chi0 q d i a = ψ (a : ZMod (4 * n * q * d)) := by
    fin_cases i
    · exact ⟨1, fun a ha => by
        rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr ha)]; rfl⟩
    · exact ⟨_, hch⟩
    · exact ⟨_, hps⟩
    · exact ⟨DirichletCharacter.changeLevel d1 α * DirichletCharacter.changeLevel d2 β,
        fun a ha => by rw [MulChar.mul_apply, ← hch a ha, ← hps a ha]; rfl⟩
  obtain ⟨ψ, hψ⟩ := hex
  refine level_dvd χ (ψ * DirichletCharacter.changeLevel d3 ξ) hp fun a ha => ?_
  rw [hv a ha, MulChar.mul_apply, QuadPrim.changeLevel_nat _ _ ha, hψ a ha]
end GlobalTheory.HostZeroFree
