-- Prove2me | solution 2 for GlobalTheory.LeviNormUnip.matInvMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:18:16.101355+00:00
-- url     : https://prove2.me/submissions/e5a6b23f-e565-4783-953f-34bde4e8c8f0

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_72.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviNormalizesUnipotent
import Theorems.hex_33.hex_8f.Thm_GlobalTheory_LeviNormUnip_matMul
import Theorems.hex_79.hex_c3.Thm_GlobalTheory_LeviNormUnip_matOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.LeviNormUnip
namespace GlobalTheory.LeviNormUnip
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
    {J : Matrix (Fin n) (Fin n) E} (g : UA σ J) : mat g⁻¹ * mat g = 1 := by
  rw [← matMul, inv_mul_cancel, matOne]
end GlobalTheory.LeviNormUnip
