-- Prove2me | solution 1 for GlobalTheory.Core.Mi.PinModel.pinBot_of_matches
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T00:26:06.125295+00:00
-- url     : https://prove2.me/submissions/9d1afade-c75e-4b6c-a68d-39201dadd382

import Mathlib
import Definitions.hex_2d.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsTransportAdelicCorrection
import Definitions.hex_ff.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryGroupAdelicClassesViaFiniteAdelicPart
import Definitions.hex_57.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsTransportAdelicCorrection
import Theorems.hex_92.hex_97.Thm_GlobalTheory_Core_Mi_PinModel_exists_transport_adelic_correction
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_27.hex_fd.Thm_Formalism_FourierDecayAlt_P_Mx3_bot
import Theorems.hex_fb.hex_8c.Thm_Formalism_FourierDecayAlt_P_Mx4_bot
import Theorems.hex_b1.hex_28.Thm_Formalism_FourierDecayAlt_P_NormBallVolumes_one_mem
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_24.hex_c2.Thm_PI_PolynomialProperness_GN_one_mem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.HidaSetting Formalism.L2.SG.RowsJoinPinned GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.Core.Rk GlobalTheory.Core.Mi
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Mi GlobalTheory.Core.Mi.PinModel
variable {D : D7} {u : D.what₂.Word}
variable {F₀ : ∀ u, Formalism.L2.Forms.Forms0 D u} (S : STrue D F₀) (d : GlobalTheory.SeeSaw.Dat D u)
namespace GlobalTheory.Core.Mi.PinModel
theorem _root_.solution (h0 : 0 + 2 * D.R.rS + 2 = D.R.m) (B : SBes S.X S.inst u d.c.ψ (D.sp.X 0))
    (hB : B.lev = d.B 0 D.R.rS h0) (hA : B.Adapted (S.tr u).wt) (t : GA D (D.sp.Y 0))
    (ht : Matches S.X S.inst (d.lev 0) (levChi (D.sp.Y 0) d.bot.β d.bot.L) t)
    (hrd : d.rd 0 = (chart0 (F₀ u)).rd d.c.θ) :
    ∃ t₀ : GA D (D.sp.Y 0), PinBot S { d with t := Function.update d.t 0 t₀ } := by
  obtain ⟨a₀, ha₀⟩ := exists_transport_adelic_correction (S.tr u)
  refine ⟨(embA B.d B.o (a₀ * 1))⁻¹ * (iotaX S.X S.inst).symm (1, S.X.xu u) * t, h0, B, a₀, 1, hB, hA, ha₀, one_mem _, one_mem _,
    ?_, hrd⟩
  have e : ((iotaX S.X S.inst).symm (1, S.X.xu u))⁻¹ * embA B.d B.o (a₀ * 1) *
      ((embA B.d B.o (a₀ * 1))⁻¹ * (iotaX S.X S.inst).symm (1, S.X.xu u) * t) = t := by group
  have ht' := ht
  rw [← e] at ht'
  exact ht'
end GlobalTheory.Core.Mi.PinModel
