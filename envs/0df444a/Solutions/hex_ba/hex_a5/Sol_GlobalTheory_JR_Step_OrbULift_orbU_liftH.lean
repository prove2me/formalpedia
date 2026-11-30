-- Prove2me | solution 1 for GlobalTheory.JR.Step.OrbULift.orbU_liftH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:41:28.555229+00:00
-- url     : https://prove2.me/submissions/eb90f9e6-3272-4c4d-be4f-4625e40cd1d1

import Mathlib
import Definitions.hex_58.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FullToGlIsSelfAdjoint
import Definitions.hex_0c.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralSumIndicatorTranslate
import Definitions.hex_c6.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryGroupPositiveCharacterTrivialAndUnimodulaStatement
import Definitions.hex_6d.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryActHermitianBlockDiagOneLiftLastBasisStatement
import Definitions.hex_77.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitIndicatorHermitianBlockLiftLastBasisOfNormLeStatement
import Definitions.hex_c1.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryActLiftHermitianBlockMemIntegralUnitaryMuStatement
import Definitions.hex_fc.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompactUnitariesIntegralOrbitOfHankelDetNeStatement
import Definitions.hex_50.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsClosedEmbeddingDiagOneUnitaryGroupEmbeddingStatement
import Definitions.hex_9a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryOrbitalIntegralLiftLastBasisReduce
import Theorems.hex_dd.hex_93.Thm_GlobalTheory_JR_Step_OrbULift_actU_uEmb_liftH
import Theorems.hex_26.hex_64.Thm_GlobalTheory_JR_Step_OrbULift_unitU_liftH
import Theorems.hex_eb.hex_a2.Thm_GlobalTheory_JR_Step_OrbULift_support_sub
import Theorems.hex_d1.hex_cc.Thm_GlobalTheory_JR_Step_OrbULift_uEmb_isClosedEmbedding
import Theorems.hex_60.hex_11.Thm_GlobalTheory_JR_Step_OrbULift_uO_mul
import Theorems.hex_11.hex_b5.Thm_GlobalTheory_JR_Step_OrbULift_uO_one
import Theorems.hex_99.hex_d5.Thm_GlobalTheory_JR_Step_OrbULift_uO_inv
import Theorems.hex_de.hex_b8.Thm_GlobalTheory_JR_Step_OrbULift_uO_isOpen
import Theorems.hex_ea.hex_0a.Thm_GlobalTheory_JR_Step_OrbULift_uO_isCompact
import Theorems.hex_da.hex_a7.Thm_GlobalTheory_JR_Step_OrbULift_preimage_uO
import Theorems.hex_4e.hex_e2.Thm_GlobalTheory_JR_Step_OrbULift_unitU_actU_mul
import Theorems.hex_11.hex_d3.Thm_GlobalTheory_JR_Step_OrbULift_compact_support
import Theorems.hex_05.hex_b9.Thm_GlobalTheory_CosetIntegral_integral_eq_of_coset_support
import Theorems.hex_25.hex_68.Thm_GlobalTheory_JR_Step_actU_uEmb_liftH
import Theorems.hex_5c.hex_32.Thm_GlobalTheory_T_unitaryGroup_positiveCharacter_trivial_and_unimodular


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.Step GlobalTheory.JR.Step.OrbULift
namespace GlobalTheory.JR.Step.OrbULift
theorem _root_.solution (F E : Type) [NontriviallyNormedField F] [NontriviallyNormedField E] [NormedAlgebra F E] [StarRing E] [Unram F E] (r : ℕ) (M : Meas (r + 1) F E) (M' : Meas r F E) (X : Hn r F E) (ν : E) (l : F) (hν : ‖ν‖ = 1) (hΔ : Delta (inv (GlobalTheory.JR.Step.liftH X ν l).toGl) ≠ 0) :
  orbU M (unitU (r + 1) F E) (GlobalTheory.JR.Step.liftH X ν l) = (if ‖l‖ ≤ 1 then 1 else 0) * orbU M' (unitU r F E) X := by
  haveI : IsUltrametricDist E := Unram.ultraE (F := F)
  haveI : NormedStarGroup E := ⟨fun x => (Unram.norm_star (F := F) x).le⟩
  haveI : LocallyCompactSpace E := Unram.lcE (F := F)
  haveI : ProperSpace E := ProperSpace.of_locallyCompactSpace E
  haveI : SecondCountableTopology (Matrix (Fin (r+1)) (Fin (r+1)) E) :=
    inferInstanceAs (SecondCountableTopology (Fin (r+1) → Fin (r+1) → E))
  haveI : SecondCountableTopology (Matrix.unitaryGroup (Fin (r+1)) E) := TopologicalSpace.Subtype.secondCountableTopology _
  haveI : LocallyCompactSpace (Matrix.unitaryGroup (Fin (r+1)) E) := by
    exact IsCompact.locallyCompactSpace_of_mem_nhds_of_group (uO_isCompact (n := r + 1))
      (uO_isOpen.mem_nhds uO_one)
  let R₀ : Subgroup (Matrix.unitaryGroup (Fin (r+1)) E) :=
    { carrier := uO (r+1) E, mul_mem' := uO_mul, one_mem' := uO_one, inv_mem' := uO_inv }
  unfold orbU
  letI := M.mU; haveI := M.bU; letI := M'.mU; haveI := M'.bU
  haveI := M.haarU; haveI := M'.haarU
  haveI := (GlobalTheory.T.unitaryGroup_positiveCharacter_trivial_and_unimodular F E (r+1)).2 M
  haveI := (GlobalTheory.T.unitaryGroup_positiveCharacter_trivial_and_unimodular F E r).2 M'
  rw [GlobalTheory.CosetIntegral.integral_eq_of_coset_support _ _ (uEmb r E) (uEmb_isClosedEmbedding r E) M.μU M'.μU R₀
    uO_isOpen uO_isCompact M.volU (by
      show M'.μU (uEmb r E ⁻¹' uO (r + 1) E) = 1
      rw [preimage_uO]; exact M'.volU)
    _ (fun k hk g => unitU_actU_mul k g hk _) (support_sub X ν l hν) (compact_support X ν l hΔ)]
  simp_rw [actU_uEmb_liftH, unitU_liftH _ ν l hν.le]
  rw [integral_const_mul]
end GlobalTheory.JR.Step.OrbULift
