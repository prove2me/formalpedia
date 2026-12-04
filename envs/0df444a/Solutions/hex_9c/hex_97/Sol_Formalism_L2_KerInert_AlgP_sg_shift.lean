-- Prove2me | solution 1 for Formalism.L2.KerInert.AlgP.sg_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:13:54.285593+00:00
-- url     : https://prove2.me/submissions/f1af6465-4a91-446b-956a-710236b957f4

import Definitions.hex_e9.hex_79.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKlein
import Definitions.hex_2b.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKleinPf
import Theorems.hex_cc.hex_82.Thm_Formalism_L2_KerInert_AlgP_semiChar_mem
import Theorems.hex_14.hex_5f.Thm_Formalism_L2_KerInert_AlgP_sg_lat
import Theorems.hex_1c.hex_ea.Thm_Formalism_L2_KerInert_AlgP_altE_nat_mul
import Theorems.hex_a7.hex_43.Thm_Formalism_L2_KerInert_AlgP_expAltE_mem
import Theorems.hex_ae.hex_20.Thm_Formalism_L2_Th1_E_OperatorUThetaLemmas_altE_nat_mul
import Theorems.hex_92.hex_63.Thm_Formalism_L2_Th1_F_altEInt
import Theorems.hex_4b.hex_2c.Thm_Formalism_L2_Th1_F_opUMul
import Theorems.hex_a5.hex_a8.Thm_Formalism_L2_Th1_H_opUMul
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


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
open NumberField Formalism.BasicNotions Classical
open scoped ComplexConjugate Topology
open Formalism.L2.KerInert.AlgP
open Formalism.L2.Th1.F
namespace Formalism.L2.KerInert.AlgP
theorem _root_.solution (L : PeriodPair) (u ω : ℂ) (N : ℕ) (hN : 0 < N) (hu : (N : ℂ) * u ∈ L.lattice)
    (hω : ω ∈ L.lattice) :
    ∃ c : ℂ, c ∈ Formalism.MainNotions.TaylorLogMetric.Qbar ∧ c ≠ 0 ∧ ∀ z, opU L (u + ω) (sgStar L) z = c * opU L u (sgStar L) z := by
  obtain ⟨k, hk⟩ := altEInt L _ _ hu hω
  have he := expAltE_mem L u ω N hN ⟨k, by rw [← altE_nat_mul]; exact hk⟩
  have hne := Complex.exp_ne_zero (-(Real.pi : ℂ) * Complex.I * (altE L u ω : ℂ))
  obtain ⟨hψ, hψne⟩ := semiChar_mem L ω
  refine ⟨(Complex.exp (-(Real.pi : ℂ) * Complex.I * (altE L u ω : ℂ)))⁻¹ * (semiChar L ω)⁻¹,
    mul_mem (inv_mem he) (inv_mem hψ), mul_ne_zero (inv_ne_zero hne) (inv_ne_zero hψne), fun z => ?_⟩
  have h := opUMul L u ω (sgStar L) z
  have e : opU L u (opU L ω (sgStar L)) z = (semiChar L ω)⁻¹ * opU L u (sgStar L) z := by
    show opU L ω (sgStar L) (z + u) * _ = (semiChar L ω)⁻¹ * (sgStar L (z + u) * _)
    rw [sg_lat L hω]
    ring
  rw [e] at h
  rw [← inv_mul_cancel_left₀ hne (opU L (u + ω) (sgStar L) z), ← h]
  ring
end Formalism.L2.KerInert.AlgP
