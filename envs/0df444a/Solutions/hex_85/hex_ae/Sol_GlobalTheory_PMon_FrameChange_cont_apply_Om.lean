-- Prove2me | solution 1 for GlobalTheory.PMon.FrameChange.cont_apply_Om
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:28:59.999856+00:00
-- url     : https://prove2.me/submissions/d1fe5b21-db71-40f8-b92d-0070eac6b2ca

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
import Definitions.hex_17.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicAdmissibleSemistable
import Definitions.hex_3d.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedOfFrobeniusIterateFixedFilZeroStatement
import Definitions.hex_db.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsThetaDeRhamFilZeroSurjectiveStatement
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_4e.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRepOfFrobeniusFixedFrameChange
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
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.FrameChange
open Topology Filter
namespace GlobalTheory.PMon.FrameChange
theorem _root_.solution {l : ℕ} [Fact l.Prime] (d : Om l) : Continuous fun g : GQ l => g d := by
  refine continuous_iff_continuousAt.2 fun g₀ => tendsto_nhds_of_eventually_eq ?_
  let S := MulAction.stabilizer (GQ l) d
  have hS : (S : Set (GQ l)) ∈ 𝓝 (g₀⁻¹ * g₀) := by
    rw [inv_mul_cancel]
    exact (stabilizer_isOpen_of_isIntegral d).mem_nhds S.one_mem
  filter_upwards [(continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds hS] with g hg
  have h : (g₀⁻¹ * g) • d = d := hg
  rw [mul_smul, inv_smul_eq_iff] at h
  exact h
end GlobalTheory.PMon.FrameChange
