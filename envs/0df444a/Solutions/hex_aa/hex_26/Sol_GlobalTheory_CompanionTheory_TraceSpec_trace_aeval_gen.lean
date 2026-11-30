-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TraceSpec.trace_aeval_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:57:44.233224+00:00
-- url     : https://prove2.me/submissions/b282e6b1-8977-4cfb-8017-62d7de0a95fc

import Mathlib
import Definitions.hex_67.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TracePowerSumModEq
import Definitions.hex_1f.hex_27.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TraceIntegralSubringExtension
import Theorems.hex_05.hex_d9.Thm_GlobalTheory_CompanionTheory_TraceSpec_leftMulMatrix_gen
import Theorems.hex_a6.hex_ad.Thm_GlobalTheory_TraceAeval_powMat_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Module
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TraceSpec
open GlobalTheory.TraceAeval (powMat powMat_map)
namespace GlobalTheory.CompanionTheory.TraceSpec
theorem _root_.solution {F S : Type*} [Field F] [CommRing S] [Algebra F S]
    (pb : PowerBasis F S) (p : F[X]) :
    Algebra.trace F S (aeval pb.gen p)
      = (aeval (powMat pb.dim (minpoly F pb.gen)) p).trace := by
  rw [Algebra.trace_eq_matrix_trace pb.basis, ← leftMulMatrix_gen,
    aeval_algHom_apply (Algebra.leftMulMatrix pb.basis) pb.gen p]
end GlobalTheory.CompanionTheory.TraceSpec
