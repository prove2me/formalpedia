-- Prove2me | solution 1 for Formalism.L2.KerInert.PN.integral_phi1_variable_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:46:42.702004+00:00
-- url     : https://prove2.me/submissions/0ca9dd2f-244f-42dc-a8ae-a89f69296506

import Definitions.hex_30.hex_f5.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_EndInt
import Definitions.hex_dc.hex_d0.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsBeW
import Definitions.hex_70.hex_c2.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalC
import Definitions.hex_b4.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_HasCMByStable
import Definitions.hex_b3.hex_02.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_SecondCoeffConsistency
import Definitions.hex_dd.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussSharpTranslateHolds
import Definitions.hex_33.hex_ff.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_PhNorm
import Theorems.hex_c4.hex_2e.Thm_Formalism_DworkPowerSeriesWeights_phi_eq
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_04.hex_3b.Thm_Formalism_L2_KerInert_VC_intPS_phi
import Theorems.hex_60.hex_9a.Thm_Formalism_L2_KerInert_VC_phi_eq
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.PN
open Formalism.L2.KerInert.VC
open Formalism.L2.Th1.C Formalism.L2.Th1.C.Pts
variable {K : Type} [Field K] [CharZero K] {R' : Subring K}
namespace Formalism.L2.KerInert.PN
theorem _root_.solution (W : WeierstrassCurve K) (hW : CoeffIn R' W) (C : WeierstrassCurve.VariableChange K)
    (hu : ((C.u : Kˣ) : K) ∈ R') (hr : C.r ∈ R') (hs : C.s ∈ R') (ht : C.t ∈ R') :
    IntPS R' (PowerSeries.C ((C.u : Kˣ) : K) * (1 - PowerSeries.C C.r * X ^ 2 * Formalism.L2.Th1.A.wU W) * vv W C) := by
  have h := Formalism.L2.KerInert.VC.intPS_phi W hW C hu hr hs ht
  rw [Formalism.L2.KerInert.VC.phi_eq] at h
  intro n
  have h1 := h (n + 1)
  rwa [PowerSeries.coeff_succ_X_mul] at h1
end Formalism.L2.KerInert.PN
