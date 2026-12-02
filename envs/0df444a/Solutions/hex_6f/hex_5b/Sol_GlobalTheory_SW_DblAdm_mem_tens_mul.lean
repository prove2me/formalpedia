-- Prove2me | solution 1 for GlobalTheory.SW.DblAdm.mem_tens_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T12:27:40.397551+00:00
-- url     : https://prove2.me/submissions/9ea47efa-8eed-4427-83a9-0052053b26f6

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_ea.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledThetaTestFunctionSesquilinearHeisenbergStatement
import Definitions.hex_5b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledVacuumEqHermitianCharacterStatement
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_62.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariantStatement
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_3c.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdmissibleDoubledHermitianThetaFamily
import Theorems.hex_76.hex_12.Thm_GlobalTheory_SW_TensLat_pure_mem
import Theorems.hex_51.hex_13.Thm_GlobalTheory_SW_TensLat_tens_le
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.DblAdm
variable {E : Type} [Field E] [NumberField E] {n r : ℕ}
namespace GlobalTheory.SW.DblAdm
theorem _root_.solution {Λ : Lt E n} {K K' : Lt E r} {B : Matrix (Fin r) (Fin r) E} {a : E}
    (H : ∀ u ∈ K, a • (u ᵥ* B) ∈ K') {y : Matrix (Fin n) (Fin r) E} (hy : y ∈ tens Λ K) :
    a • (y * B) ∈ tens Λ K' :=
  TensLat.tens_le (H := (tens Λ K').comap (AddMonoidHom.mk'
    (fun y : Matrix (Fin n) (Fin r) E => (a • (y * B) : Matrix (Fin n) (Fin r) E))
    fun y y' => by rw [Matrix.add_mul, smul_add]))
    (fun v hv u hu => by
      change a • (vecMulVec v u * B) ∈ tens Λ K'
      rw [Matrix.vecMulVec_mul, ← vecMulVec_smul]
      exact TensLat.pure_mem hv (H u hu)) hy
end GlobalTheory.SW.DblAdm
