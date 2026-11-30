-- Prove2me | solution 1 for GlobalTheory.PhiGam.Range.qmult_sh_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:31:53.249562+00:00
-- url     : https://prove2.me/submissions/bfbbb99f-c7cd-4c8f-8723-c0108129111b

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_e2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NabBijectiveWindow
import Definitions.hex_14.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenEigenMultiplicityQuotientAdditiveChainStatement
import Definitions.hex_56.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SenMultiplicityShiftLatticeVariablePowStatement
import Definitions.hex_51.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenEigenMultiplicityLaurentShiftEqSumSen
import Theorems.hex_eb.hex_7d.Thm_GlobalTheory_PhiGam_Range_finite_quot_of_map
import Theorems.hex_83.hex_8c.Thm_GlobalTheory_PhiGam_Range_gmult_self
import Theorems.hex_b0.hex_c6.Thm_GlobalTheory_PhiGam_Range_finite_sh
import Theorems.hex_43.hex_de.Thm_GlobalTheory_PhiGam_Window_nab_mem_sh
import Theorems.hex_35.hex_f3.Thm_GlobalTheory_PhiGam_Window_sh_add_le
import Theorems.hex_89.hex_d1.Thm_GlobalTheory_PhiGam_Window_sh_succ_le
import Theorems.hex_8c.hex_ab.Thm_GlobalTheory_PhiGam_sh_sh_eq
import Theorems.hex_48.hex_33.Thm_GlobalTheory_T_genEigenMultiplicityQuotient_additive_chain
import Theorems.hex_01.hex_bb.Thm_GlobalTheory_T_senMultiplicity_shift_lattice_variablePow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.Range
open GlobalTheory.PhiGam
open scoped LaurentSeries PowerSeries
namespace GlobalTheory.PhiGam.Range
theorem _root_.solution : ∀ {k : Type} [Field k] {l : ℕ} [Fact l.Prime] [CharP k l] (R : RingPG k l) {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V] [IsScalarTower k⟦X⟧ k⸨X⸩ V] [IsScalarTower k k⸨X⸩ V] [IsScalarTower k k⟦X⟧ V] [FiniteDimensional k⸨X⸩ V] (g : V →ₗ[k] V), Semi R.γ g → ∀ N : Submodule k⟦X⟧ V, IsLat N → CondC g N → ∀ (a : ℤ) (m : ℕ) (x : k), qmult g (sh a N) (sh (a + m) N) x = ∑ j ∈ Finset.range m, sen g N (x + (a + j : ℤ)) := by
  intro k _ l _ _ R V _ _ _ _ _ _ _ _ g hg N hN hC a m x
  induction m with
  | zero =>
    rw [Nat.cast_zero, add_zero, Finset.sum_range_zero]
    exact gmult_self _ _ _
  | succ m ih =>
    have hf := finite_quot_of_map (finite_sh hN a (m + 1))
    rw [Finset.sum_range_succ, ← ih, ← GlobalTheory.T.senMultiplicity_shift_lattice_variablePow R g hg N hN hC (a + m) x, sen, sh_sh_eq,
      add_comm (1 : ℤ)]
    rw [Nat.cast_succ, ← add_assoc] at hf ⊢
    exact GlobalTheory.T.genEigenMultiplicityQuotient_additive_chain (nab g) _ _ _ (fun y hy => Window.sh_succ_le _ _ hy)
      (fun y hy => Window.sh_add_le a m N hy) (fun y hy => Window.nab_mem_sh R hg hC _ hy)
      (fun y hy => Window.nab_mem_sh R hg hC _ hy) (fun y hy => Window.nab_mem_sh R hg hC _ hy) hf x
end GlobalTheory.PhiGam.Range
