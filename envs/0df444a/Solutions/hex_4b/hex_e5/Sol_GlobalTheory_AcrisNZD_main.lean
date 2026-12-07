-- Prove2me | solution 1 for GlobalTheory.AcrisNZD.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:52:56.04538+00:00
-- url     : https://prove2.me/submissions/132248e6-9558-4435-8174-827148015cf4

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_ca.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AwayOfInjective
import Definitions.hex_48.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyLocalPeriodRingsData
import Definitions.hex_f5.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisToBdRPlusInjective
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalPrimeAinf
import Definitions.hex_f1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusIsDomainBdRIsField
import Definitions.hex_15.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBcrisToBdR
import Definitions.hex_a5.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodRingNoZeroDivisors
import Theorems.hex_e9.hex_df.Thm_GlobalTheory_AcrisNZD_eq_zero_of_inC_mul
import Theorems.hex_95.hex_6a.Thm_GlobalTheory_AcrisNZD_exists_dvd_inA
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_88.hex_38.Thm_GlobalTheory_AcrisK_exists_pow_mul
import Theorems.hex_dc.hex_12.Thm_GlobalTheory_MemLoc_TFil_isUnit_l
import Theorems.hex_b4.hex_b5.Thm_GlobalTheory_RingBasics_isUnit_l
import Theorems.hex_19.hex_3c.Thm_PrimeIsUnit_Bridge_RingBasics_isUnit_l


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.BKReal GlobalTheory.Prism Formalism.BasicNotions.Examples₂.LB GlobalTheory.MemLoc GlobalTheory.AinfK GlobalTheory.AcrisK GlobalTheory.DiscEval GroundTheory.LocalField.FormalGroup
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.AcrisNZD
variable {l : ℕ} [Fact l.Prime] (K : FinExt l)
namespace GlobalTheory.AcrisNZD
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (x : AK K), x ≠ 0 → ∀ y : GlobalTheory.AcrisK.BK K,
    toB K (ofA K x) * y = 0 → y = 0 := by
  intro l _ K x hx y hy
  obtain ⟨N, hN, w, hw⟩ := exists_dvd_inA K hx
  obtain ⟨D, z, hz⟩ := exists_pow_mul y
  have h1 : toB K (ofA K x * z) = 0 := by
    rw [map_mul, ← hz, mul_left_comm, hy, mul_zero]
  have h2 : ofA K x * z = 0 := toB_injective K (h1.trans (map_zero _).symm)
  have h3 : inC K (aC l N) * z = 0 := by
    rw [← ofA_inA, hw, map_mul, mul_right_comm, h2, zero_mul]
  have h4 : z = 0 := eq_zero_of_inC_mul K hN h3
  rw [h4, map_zero] at hz
  exact ((isUnit_l K).pow D).mul_right_eq_zero.1 hz
end GlobalTheory.AcrisNZD
