-- Prove2me | solution 1 for Formalism.L2.KerInert.AlgP.coeff_taylorMv_eq_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:54:35.525983+00:00
-- url     : https://prove2.me/submissions/c31c2fc1-17ee-450d-856a-6e31b3244dcd

import Mathlib
import Definitions.hex_0c.hex_05.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlg
import Definitions.hex_48.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_KerTransAll
import Definitions.hex_d9.hex_de.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_GoodModelLattice
import Definitions.hex_e8.hex_a0.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_BaseChangeCompatible
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_77.hex_e4.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_GeneralIntegrality
import Definitions.hex_58.hex_71.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsIntegralOfMemQbar
import Definitions.hex_74.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdOK
import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_a3.hex_41.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMM
import Definitions.hex_5d.hex_5e.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntStd
import Definitions.hex_83.hex_f9.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FourthTensorThetaEqKernel
import Theorems.hex_50.hex_8b.Thm_Formalism_L2_KerInert_AlgP_perm_of_cnt
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Classical
open Formalism.L2.Th1.H (taylorMv tens4)
open Formalism.L2.KerInert.AlgP
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace Formalism.L2.KerInert.AlgP
theorem _root_.solution (F : (ι → ℂ) → ℂ) (hF : AnalyticOnNhd ℂ F Set.univ) (ν : ι →₀ ℕ)
    (l : Fin ν.degree → ι) (hl : ∀ i, cnt l i = ν i) :
    ∃ r : ℚ, r ≠ 0 ∧ MvPowerSeries.coeff ν (taylorMv F) =
      (r : ℂ) * iteratedFDeriv ℂ ν.degree F 0 (fun j => Pi.single (l j) (1 : ℂ)) := by
  set X := iteratedFDeriv ℂ ν.degree F 0 (fun j => Pi.single (l j) (1 : ℂ))
  set S := Finset.univ.filter fun f : Fin ν.degree → ι => ∀ i, (Finset.univ.filter fun j => f j = i).card = ν i
  have hterm : ∀ f ∈ S, iteratedFDeriv ℂ ν.degree F 0 (fun j => Pi.single (f j) (1 : ℂ)) = X := by
    intro f hf
    have hf' : ∀ i, cnt f i = cnt l i := fun i => ((Finset.mem_filter.1 hf).2 i).trans (hl i).symm
    obtain ⟨σ, rfl⟩ := perm_of_cnt f l hf'
    exact hF.analyticOn.iteratedFDeriv_comp_perm (fun j => Pi.single (l j) (1 : ℂ)) σ
  have hlS : l ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩
  have hcard : 0 < S.card := Finset.card_pos.2 ⟨l, hlS⟩
  refine ⟨(S.card : ℚ) / (ν.degree.factorial : ℚ), ?_, ?_⟩
  · exact div_ne_zero (by exact_mod_cast hcard.ne') (by exact_mod_cast (Nat.factorial_ne_zero _))
  · change ((ν.degree.factorial : ℕ) : ℂ)⁻¹ * ∑ f ∈ S, iteratedFDeriv ℂ ν.degree F 0 (fun j => Pi.single (f j) (1 : ℂ)) = _
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    push_cast
    ring
end Formalism.L2.KerInert.AlgP
