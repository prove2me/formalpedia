-- Prove2me | solution 1 for GlobalTheory.PMon.Model.no_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:43:32.354531+00:00
-- url     : https://prove2.me/submissions/2ca71de4-9fde-4a5d-ba03-61b006238b42

import Mathlib
import Definitions.hex_25.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmSt
import Definitions.hex_06.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResEqIff
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalPrimeAinf
import Definitions.hex_99.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PotentiallySemistableCyclotomicSum
import Theorems.hex_02.hex_9a.Thm_GlobalTheory_PMon_Model_act_tz
import Theorems.hex_45.hex_cc.Thm_GlobalTheory_PMon_Model_one_not_mem
import Theorems.hex_37.hex_16.Thm_GlobalTheory_PMon_Model_tz_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Model
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
variable {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.PMon.Model
theorem _root_.solution (K : FinExt l) (u : P.R.BdRˣ) (hu : (u : P.R.BdR) ∈ Fil P 0) (d : ℕ)
    (h : ∀ g : ↥(GK K), algebraMap ℚ_[l] P.R.BdR ((P.χQ (g : GQ l) ^ ((d + 1 : ℕ) : ℤ) : ℚ_[l]ˣ) : ℚ_[l]) *
      P.actQdR (g : GQ l) u = u) : False := by
  obtain ⟨c, hc⟩ := (P.PD K).invdR (u * tz P ((d + 1 : ℕ) : ℤ)) fun g => by
    rw [P.PD_actdR, map_mul, act_tz, ← mul_assoc, mul_comm (P.actQdR _ _), h g]
  have hu' : (u : P.R.BdR) ∈ (P.PD K).Fil 0 := by
    have := P.PD_Fil (botExt l) K 0
    rw [Fil, this] at hu
    exact hu
  have h2 := (P.PD K).Fil_mul 0 1 _ _ hu' (tz_mem P K d)
  have hun : IsUnit (u * tz P ((d + 1 : ℕ) : ℤ)) := u.isUnit.mul ((Units.isUnit _).map P.ιB)
  by_cases hc0 : c = 0
  · rw [← hc, hc0, map_zero, isUnit_zero_iff] at hun
    exact one_not_mem P K (hun ▸ zero_mem _)
  · have := Submodule.smul_mem _ c⁻¹ h2
    rw [← hc, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hc0, map_one, zero_add] at this
    exact one_not_mem P K this
end GlobalTheory.PMon.Model
