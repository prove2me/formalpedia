-- Prove2me | solution 1 for Formalism.L2.KerInert.JetIntegrality.jets_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:07:43.42165+00:00
-- url     : https://prove2.me/submissions/88ec679c-0f68-4bf4-9d12-f9551c3f874d

import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_5b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ThirdClauseIntegralCombination
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_b7.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_TestVectorMemSchwartzBruhat
import Theorems.hex_03.hex_94.Thm_Formalism_L2_KerInert_JetIntegrality_isPadicIntegral_zero
import Theorems.hex_e1.hex_da.Thm_Formalism_L2_KerInert_JetIntegrality_good_of_closed
import Theorems.hex_64.hex_1c.Thm_Formalism_L2_KerInert_JetIntegrality_good_mul
import Theorems.hex_c9.hex_b5.Thm_Formalism_L2_KerInert_JetIntegrality_good_prod
import Theorems.hex_8c.hex_a8.Thm_Formalism_L2_KerInert_JetIntegrality_good_of_integral
import Theorems.hex_7d.hex_c6.Thm_Formalism_L2_KerInert_JetIntegrality_int_inv
import Theorems.hex_bf.hex_57.Thm_Formalism_L2_KerInert_JetIntegrality_cc_psubstX
import Theorems.hex_07.hex_4f.Thm_Formalism_L2_KerInert_JetIntegrality_dl_mul
import Theorems.hex_54.hex_32.Thm_Formalism_L2_KerInert_JetIntegrality_dl_one
import Theorems.hex_12.hex_dd.Thm_Formalism_L2_KerInert_JetIntegrality_dl_integral
import Theorems.hex_08.hex_b4.Thm_Formalism_L2_KerInert_JetIntegrality_psubstX_zero
import Theorems.hex_82.hex_2a.Thm_Formalism_L2_KerInert_JetIntegrality_dl_psubstX
import Theorems.hex_0f.hex_49.Thm_Formalism_L2_KerInert_JetIntegrality_dX_zero
import Theorems.hex_45.hex_e1.Thm_Formalism_L2_KerInert_JetIntegrality_goodB_of
import Theorems.hex_d6.hex_e1.Thm_Formalism_L2_KerInert_JetIntegrality_jetsInt_of_goodB
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_27.hex_96.Thm_Formalism_FG_InjVAux_good_prod
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open Formalism.L2.KerInert.JetIntegrality
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
namespace Formalism.L2.KerInert.JetIntegrality
theorem _root_.solution {D : D7} {N N' : ℕ} {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (lam : Qbar →+* ℂ_[p])
    (Λ : AddSubgroup ℂ) (C : WeierstrassCurve.VariableChange ℂ_[p]) (wq : PowerSeries ℂ_[p]) {r : ℕ}
    (b : Fin r → Matrix (Fin N') (Fin N) D.host.E) (Y : Submodule (𝓞 D.host.E) (Matrix (Fin N') (Fin N) D.host.E))
    (hb : LocBasis D p Y b) (F : MvPowerSeries (D.what₂.Tau × Fin N' × Fin N) ℂ_[p])
    (hu : IsIntP ((C.u : ℂ_[p]ˣ) : ℂ_[p]))
    (hl1 : PowerSeries.constantCoeff (dX (flog (C • wModel lam Λ) wq)) = 1)
    (hlI : ∀ n, IsIntP (PowerSeries.coeff n (dX (flog (C • wModel lam Λ) wq))))
    (he1 : PowerSeries.constantCoeff (ePhi1 lam Λ C wq) = 1)
    (heJ : ∀ n, IsIntP (PowerSeries.constantCoeff ((dYu C (C • wModel lam Λ) wq)^[n] (ePhi1 lam Λ C wq))))
    (hV : IntegralMv (atLog D lam Λ C wq b F * ePh lam Λ C wq r)) : JetsInt D lam Y F := by
  have hwl : (dX (flog (C • wModel lam Λ) wq))⁻¹ * dX (flog (C • wModel lam Λ) wq) = 1 :=
    PowerSeries.inv_mul_cancel _ (by rw [hl1]; exact one_ne_zero)
  have hwI : ∀ n, IsIntP (PowerSeries.coeff n (dX (flog (C • wModel lam Λ) wq))⁻¹) := int_inv hl1 hlI
  have hmul : ∀ j F G, dl (r := r) ((C.u : ℂ_[p]ˣ) : ℂ_[p]) (dX (flog (C • wModel lam Λ) wq))⁻¹ j (F * G) =
      dl ((C.u : ℂ_[p]ˣ) : ℂ_[p]) (dX (flog (C • wModel lam Λ) wq))⁻¹ j F * G +
        F * dl ((C.u : ℂ_[p]ˣ) : ℂ_[p]) (dX (flog (C • wModel lam Λ) wq))⁻¹ j G :=
    fun j F G => dl_mul _ _ j F G
  have h1 : ∀ j, dl (r := r) ((C.u : ℂ_[p]ˣ) : ℂ_[p]) (dX (flog (C • wModel lam Λ) wq))⁻¹ j 1 = 0 :=
    fun j => dl_one _ _ j
  have hprod : atLog D lam Λ C wq b F = (atLog D lam Λ C wq b F * ePh lam Λ C wq r) *
      ∏ i, PowerSeries.subst (MvPowerSeries.X i : MvPowerSeries (Fin r) ℂ_[p]) (ePhi1 lam Λ C wq) := by
    rw [ePh, if_neg hp2, mul_assoc, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one (fun i _ => MvPowerSeries.inv_mul_cancel _ (by rw [cc_psubstX, he1]; exact one_ne_zero)),
      mul_one]
  have hgV : Good (dl ((C.u : ℂ_[p]ˣ) : ℂ_[p]) (dX (flog (C • wModel lam Λ) wq))⁻¹)
      (atLog D lam Λ C wq b F * ePh lam Λ C wq r) :=
    good_of_integral (fun j G hG => dl_integral _ _ j hu hwI hG) hV
  have hgE : ∀ i : Fin r, Good (dl ((C.u : ℂ_[p]ˣ) : ℂ_[p]) (dX (flog (C • wModel lam Λ) wq))⁻¹)
      (PowerSeries.subst (MvPowerSeries.X i : MvPowerSeries (Fin r) ℂ_[p]) (ePhi1 lam Λ C wq)) := by
    intro i
    set T := dYu C (C • wModel lam Λ) wq with hT
    have hT0 : T 0 = 0 := by rw [hT, dYu, dX_zero, mul_zero]
    refine good_of_closed _ {G | ∃ h : PowerSeries ℂ_[p], (∀ n, IsIntP (PowerSeries.constantCoeff (T^[n] h))) ∧
        G = PowerSeries.subst (MvPowerSeries.X i : MvPowerSeries (Fin r) ℂ_[p]) h} ?_ ?_ _ ⟨_, heJ, rfl⟩
    · rintro G ⟨h, hh, rfl⟩
      rw [cc_psubstX]
      exact hh 0
    · rintro G ⟨h, hh, rfl⟩ j
      rw [dl_psubstX]
      split_ifs with hij
      · exact ⟨T h, fun n => by rw [← Function.iterate_succ_apply]; exact hh (n + 1), rfl⟩
      · refine ⟨0, fun n => ?_, (psubstX_zero i).symm⟩
        rw [Function.iterate_fixed hT0, map_zero]
        exact isPadicIntegral_zero
  have hgP := good_prod hmul h1 Finset.univ _ (fun i _ => hgE i)
  have hgA : Good (dl ((C.u : ℂ_[p]ˣ) : ℂ_[p]) (dX (flog (C • wModel lam Λ) wq))⁻¹) (atLog D lam Λ C wq b F) := by
    rw [hprod]; exact good_mul hmul hgV hgP
  exact jetsInt_of_goodB lam b hb (goodB_of lam Λ C wq b _ hwl F hgA)
end Formalism.L2.KerInert.JetIntegrality
