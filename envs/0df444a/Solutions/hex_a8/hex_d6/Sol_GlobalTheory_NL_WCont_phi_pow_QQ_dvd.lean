-- Prove2me | solution 1 for GlobalTheory.NL.WCont.phi_pow_QQ_dvd
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:44:50.004754+00:00
-- url     : https://prove2.me/submissions/1cda2b58-bc6a-4ec7-8a88-24d3256a3d30

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_98.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicFrobeniusSystemContinuationOpenDisc
import Definitions.hex_22.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasisConvergingOpenDisc
import Definitions.hex_4e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingsCyclotomic
import Definitions.hex_33.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCocycleSolutionConv
import Theorems.hex_e2.hex_4b.Thm_GlobalTheory_Cyc_Cont_bd_tau
import Theorems.hex_2f.hex_de.Thm_GlobalTheory_Cyc_InvBasis_apply_C
import Theorems.hex_62.hex_d2.Thm_GlobalTheory_HWL_InvCont_logS_const
import Theorems.hex_8c.hex_25.Thm_GlobalTheory_HWL_InvCont_logS_deriv
import Theorems.hex_e9.hex_52.Thm_GlobalTheory_HWL_InvCont_map_QQ
import Theorems.hex_7f.hex_84.Thm_GlobalTheory_NL_WCont_Bded_mul
import Theorems.hex_4f.hex_2d.Thm_GlobalTheory_NL_WCont_Bded_phi_pow
import Theorems.hex_75.hex_c5.Thm_GlobalTheory_NL_WCont_bded_C
import Theorems.hex_36.hex_9a.Thm_GlobalTheory_NL_WCont_bded_map
import Theorems.hex_1c.hex_c7.Thm_GlobalTheory_NL_WCont_tau_eq
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Cyc PowerSeries
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.WCont
open GlobalTheory.HWL.InvCont GlobalTheory.Cyc.Cont GlobalTheory.Cyc.InvBasis
variable {l : ℕ} [hl : Fact l.Prime] {LL : FinExt l}
theorem solution (s : ℕ) (hs : 1 ≤ s) (τ : (↥LL.1)⟦X⟧) (hτ : XX l ↥LL.1 s * τ = logS LL) (j : ℕ) :
    ∃ b, Bded b ∧ (phi l ↥LL.1 ^ j) (QQ l ↥LL.1 s) * b = τ := by
  have hQ : Bded (QQ l ↥LL.1 s) := map_QQ (l := l) (O := ↥(OL LL)) (L := ↥LL.1) s ▸ bded_map _
  have hb : Bded τ := bd_tau l LL s _ τ logS_const logS_deriv hτ
  have h1 : ∀ j : ℕ, (phi l ↥LL.1 ^ j) (QQ l ↥LL.1 s) * C ((l : ↥LL.1)⁻¹) * (phi l ↥LL.1 ^ (j + 1)) τ =
      (phi l ↥LL.1 ^ j) τ := fun j => by
    conv_rhs => rw [← tau_eq s hs τ hτ, map_mul, map_mul, apply_C]
    rw [pow_succ, AlgHom.mul_apply]
  have h2 : ∀ j : ℕ, ∃ c, Bded c ∧ c * (phi l ↥LL.1 ^ j) τ = τ := fun j => by
    induction j with
    | zero => exact ⟨C 1, bded_C 1, by simp⟩
    | succ j ih =>
      obtain ⟨c, hc, h⟩ := ih
      exact ⟨_, hc.mul ((hQ.phi_pow j).mul (bded_C _)), by rw [mul_assoc, h1, h]⟩
  obtain ⟨c, hc, h⟩ := h2 j
  exact ⟨_, hc.mul ((bded_C ((l : ↥LL.1)⁻¹)).mul (hb.phi_pow (j + 1))), by linear_combination c * h1 j + h⟩
