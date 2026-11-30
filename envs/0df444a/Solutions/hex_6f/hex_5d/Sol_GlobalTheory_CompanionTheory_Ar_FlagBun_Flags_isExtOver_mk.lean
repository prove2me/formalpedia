-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagBun.Flags.isExtOver_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:49:07.659139+00:00
-- url     : https://prove2.me/submissions/e921b003-2139-4bc7-8f22-416c9a4c676b

import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_cf.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundle
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkSpecializesBijective
import Definitions.hex_de.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagBasisChangeIntegralStatement
import Definitions.hex_ea.hex_89.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MinorRatioRegularOfInvertibleStatement
import Definitions.hex_cd.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameChangeByUnitMatrixStatement
import Definitions.hex_fd.hex_de.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagChartGenericFieldStatement
import Definitions.hex_d0.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameCoeffsRegularInChartStatement
import Definitions.hex_b0.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagFramesGenericModelLeft

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Flags
namespace GlobalTheory.CompanionTheory.Ar.FlagBun.Flags
theorem _root_.solution (Ω K E : Type) [Field Ω] [Field K] [Algebra Ω K] [AddCommGroup E] [Module Ω E] :
    IsExtOver (algebraMap Ω K) (TensorProduct.mk Ω K E 1).toAddMonoidHom := by
  refine ⟨fun a e => ?_, fun n b hb => ?_⟩
  · show (1 : K) ⊗ₜ[Ω] (a • e) = algebraMap Ω K a • ((1 : K) ⊗ₜ[Ω] e)
    rw [TensorProduct.tmul_smul, algebraMap_smul]
  · exact Module.Flat.linearIndependent_one_tmul hb
end GlobalTheory.CompanionTheory.Ar.FlagBun.Flags
