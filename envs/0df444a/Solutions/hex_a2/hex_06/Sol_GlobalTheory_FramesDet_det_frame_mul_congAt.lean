-- Prove2me | solution 1 for GlobalTheory.FramesDet.det_frame_mul_congAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T12:44:09.308485+00:00
-- url     : https://prove2.me/submissions/4401867a-fb8d-4a2f-a24b-c5abc5d14064

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_94.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_XiEntryInvariant
import Definitions.hex_b5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartPointRightTranslateByLevelCoupledStep
import Definitions.hex_d4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralAtOfAdelicIntegralAt
import Definitions.hex_b2.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XiAtCongInvariant
import Definitions.hex_4b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntegralGLPrincipalCongruenceOfColsCong
import Definitions.hex_c7.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DetInvMulFrameReadingCongruentOneModNorm
import Theorems.hex_02.hex_04.Thm_GlobalTheory_FramesDet_det_inFrame_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct
open GlobalTheory.TopStep
noncomputable section
namespace GlobalTheory.FramesDet
theorem _root_.solution : ∀ {D : D7} {X : Fields} (s : Seam D X) {i : ℕ} {SB : Finset (HeightOneSpectrum (𝓞 X.E))}
    (fb : SB → GL (Fin (D.R.N i)) D.host.E) (dep : SB → ℕ) (P : SB), 1 ≤ dep P →
    ∀ (κ : GL (Fin (D.R.N i)) (D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F))
      (g C : Sp X.E (D.R.N i) ≃ₗ[X.E] Sp X.E (D.R.N i)), InFrame s fb dep P κ g →
    CongAt (F := D.host.F) (seamP s P.1) (dep P) (ratA D.host.F (seamGL s C)) →
    IntAtA (F := D.host.F) (seamP s P.1) (iA D.host.F D.host.E ((qOf (seamP s P.1) : D.host.E))⁻¹ *
      ((((Matrix.GeneralLinearGroup.det κ)⁻¹ : (AfE D.host.F D.host.E)ˣ) : AfE D.host.F D.host.E) *
        iA D.host.F D.host.E (s.iE ((LinearEquiv.det (g * C) : X.Eˣ) : X.E)) - 1)) := by
  intro D X s i SB fb dep P hd κ g C h hC
  exact GlobalTheory.FramesDet.det_inFrame_mul s fb dep hd κ g C h hC
end GlobalTheory.FramesDet
