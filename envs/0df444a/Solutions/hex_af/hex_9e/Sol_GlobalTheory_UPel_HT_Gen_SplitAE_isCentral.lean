-- Prove2me | solution 1 for GlobalTheory.UPel.HT.Gen.SplitAE.isCentral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:43:05.739141+00:00
-- url     : https://prove2.me/submissions/f959df4a-4442-4b5e-9bb9-da767568c393

import Mathlib
import Definitions.hex_d1.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGDatumOneOneOne
import Definitions.hex_33.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSimpleRingOfCentralIdem
import Definitions.hex_2e.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjoinLocalOrderTensorPadicMatrixAlmostAllStatement
import Definitions.hex_31.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AlgebraMapFCoe
import Definitions.hex_d5.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsTensorPadicIntEquivAdjoinOfFreeFiniteStatement
import Definitions.hex_66.hex_76.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRingOfIntegersTensorPadicEquivAdjoinStatement
import Definitions.hex_e1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HarrisTaylorOrderSplitAlmostAllPrimes
import Theorems.hex_0d.hex_b6.Thm_GlobalTheory_UPel_HT_Gen_GDatum_exists_smul_eq_tmul
import Theorems.hex_03.hex_17.Thm_GlobalTheory_UPel_HT_Gen_GDatum_tmul_one_injective
import Theorems.hex_4a.hex_15.Thm_GlobalTheory_UPel_HT_Gen_SplitAE_algebraMap_F_coe


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.UPel.HT.Gen.SplitAE
open NumberField GlobalTheory.LKInvGood
open scoped TensorProduct
namespace GlobalTheory.UPel.HT.Gen.SplitAE
theorem _root_.solution (G : GDatum) : Algebra.IsCentral G.F (ℚ ⊗[ℤ] G.O) := by
  refine ⟨fun z hz => ?_⟩
  rw [Subalgebra.mem_center_iff] at hz
  obtain ⟨N, hN, x, hx⟩ := GDatum.exists_smul_eq_tmul G z
  have hxc : ∀ y : G.O, x * y = y * x := by
    intro y
    apply GDatum.tmul_one_injective G
    have e1 : (1:ℚ) ⊗ₜ[ℤ] (x*y) = N • (z * (1 ⊗ₜ y)) := by
      rw [← smul_mul_assoc, hx, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    have e2 : (1:ℚ) ⊗ₜ[ℤ] (y*x) = N • ((1 ⊗ₜ y) * z) := by
      rw [← mul_smul_comm, hx, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    show (1:ℚ) ⊗ₜ[ℤ] (x*y) = (1:ℚ) ⊗ₜ[ℤ] (y*x)
    rw [e1, e2, hz]
  obtain ⟨c, e, he, hec⟩ := G.central x hxc
  have hM : ((e * N : ℤ) : ℚ) • z = algebraMap G.F (ℚ ⊗[ℤ] G.O) (c : G.F) := by
    rw [algebraMap_F_coe, ← hec, Int.cast_smul_eq_zsmul, mul_smul, hx, TensorProduct.tmul_smul]
  have hq : ((e * N : ℤ) : ℚ) ≠ 0 := by exact_mod_cast mul_ne_zero he hN
  refine ⟨((e * N : ℤ) : ℚ)⁻¹ • (c : G.F), ?_⟩
  show algebraMap G.F (ℚ ⊗[ℤ] G.O) (((e * N : ℤ) : ℚ)⁻¹ • (c : G.F)) = z
  rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def, ← hM, smul_smul, inv_mul_cancel₀ hq, one_smul]
end GlobalTheory.UPel.HT.Gen.SplitAE
