-- Prove2me | solution 1 for MassDataLevelSSteps.unipotent_integral_in_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:09:02.287838+00:00
-- url     : https://prove2.me/submissions/c53fe304-fe2a-42ac-a75b-6df8487653e7

import Mathlib
import Definitions.hex_c5.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LeviFixesAnisotropic
import Definitions.hex_dd.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LeviInt
import Definitions.hex_8d.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_FrameStd
import Definitions.hex_93.hex_33.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_K2uGrpHolds
import Definitions.hex_ca.hex_d6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocIdxLift
import Definitions.hex_59.hex_66.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_NLevelHolds
import Definitions.hex_8f.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_UnipotentIntegralInLevel
import Theorems.hex_fd.hex_52.Thm_MassDataLevelSSteps_vecV_incl
import Theorems.hex_00.hex_79.Thm_MassDataLevelSSteps_mulVec_mem_span
import Theorems.hex_15.hex_9d.Thm_MassDataLevelSSteps_psiV_hA
import Theorems.hex_4f.hex_ec.Thm_MassDataLevelSSteps_FrameW_frameOf_isStd
import Theorems.hex_5c.hex_9b.Thm_MassDataLevelSSteps_finHA_inv
import Theorems.hex_19.hex_b1.Thm_MassDataLevelSSteps_finHA_mul
import Theorems.hex_a0.hex_10.Thm_MassDataLevelSSteps_hermForm_rational_vectors
import Theorems.hex_c9.hex_70.Thm_MassDataMassesW_NLev_nLevel_holds
import Theorems.hex_df.hex_10.Thm_PI_MassDataKppVolLemmas_Bridge_mem_Kf_iff
import Theorems.hex_3c.hex_36.Thm_PI_MassDataKppVolLemmas_Bridge_tf_surjective
import Theorems.hex_17.hex_ee.Thm_PI_MassDataKppVolLemmas_LocIdxLift_piV_ne
import Theorems.hex_cf.hex_d1.Thm_PI_MassDataKppVolLemmas_LocIdxLift_piV_same
import Theorems.hex_84.hex_4f.Thm_PI_MassDataKppVolLemmas_LocIdxLift_psiV_fmat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataLevelSSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
open scoped TensorProduct
open Matrix
namespace MassDataLevelSSteps
theorem _root_.solution : UnipotentIntegralInLevel := by
  intro D X hb hK hT hL w p n hn hnK
  obtain ⟨hn1, hn2⟩ := hn
  obtain ⟨y, hy⟩ := PI.MassDataKppVolLemmas.Bridge_tf_surjective X.B.I hb
    (PI.MassDataKppVolLemmas.liftHA X.B.I p.1 n)
  have hcomp : ∀ v, v ≠ p.1 → PI.MassDataKppVolLemmas.piV X.B.I v (PI.MassDataKppVolLemmas.tf X.B.I hb y) = 1 :=
    fun v h => by rw [hy, PI.MassDataKppVolLemmas.LocIdxLift_piV_ne X.B.I p.1 v h]
  have hsame : PI.MassDataKppVolLemmas.piV X.B.I p.1 (PI.MassDataKppVolLemmas.tf X.B.I hb y) = n := by
    rw [hy, PI.MassDataKppVolLemmas.LocIdxLift_piV_same]

  have hyK : y ∈ X.B.I.Kset := by
    rw [← PI.MassDataKppVolLemmas.Bridge_mem_Kf_iff X.B.I hb, Kf, Subgroup.mem_iInf]
    intro v
    show HA.mat (Fv X.B.I.F v) X.B.I.cm.sig X.B.I.J
      (PI.MassDataKppVolLemmas.piV X.B.I v (PI.MassDataKppVolLemmas.tf X.B.I hb y)) ∈
        Kloc v (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E))
    by_cases h : v = p.1
    · subst h; rw [hsame]; exact hnK
    · rw [hcomp v h]; exact (Kloc v _).one_mem

  have hmat : ∀ v, (X.B.I.fmat y - 1).map (PI.FinKW.psiV X.B.I v) =
      ((HA.mat (Fv X.B.I.F v) X.B.I.cm.sig X.B.I.J
        (PI.MassDataKppVolLemmas.piV X.B.I v (PI.MassDataKppVolLemmas.tf X.B.I hb y)) :
          GL (Fin X.B.I.n) (Fv X.B.I.F v ⊗[X.B.I.F] X.B.I.E)) -
        1 : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (Fv X.B.I.F v ⊗[X.B.I.F] X.B.I.E)) := by
    intro v
    rw [Matrix.map_sub _ (map_sub _), PI.MassDataKppVolLemmas.LocIdxLift_psiV_fmat X.B.I hb,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have hM0 : ∀ v, v ≠ p.1 → (X.B.I.fmat y - 1).map (PI.FinKW.psiV X.B.I v) = 0 := by
    intro v hv
    rw [hmat v, hcomp v hv]
    exact sub_self _
  have hMp : ∀ x : Fin X.B.I.n → Fv X.B.I.F p.1 ⊗[X.B.I.F] X.B.I.E,
      ((X.B.I.fmat y - 1).map (PI.FinKW.psiV X.B.I p.1)) *ᵥ x = lin (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J n x - x := by
    intro x
    rw [hmat p.1, hsame, Matrix.sub_mulVec, Matrix.one_mulVec]
    rfl
  have hstd := FrameW.frameOf_isStd X w

  have hyN : y ∈ X.NfinU w := by
    refine ⟨fun a => ?_, ?_, fun y' hy' => ?_⟩
    · refine mulVec_mem_span X.B.I p.1 _ hM0 X.eR _ _ ?_
      rw [hMp, vecV_incl]
      exact hn1 a
    · rw [← Set.image_univ]
      refine mulVec_mem_span X.B.I p.1 _ hM0 X.eR _ _ ?_
      rw [hMp, vecV_incl]
      refine hn2 _ (fun a => ?_)
      rw [hermForm_rational_vectors]
      have h0 : hE X.B.I.cm.sig X.B.I.J ((frameOf X w).e a) (X.zR w) = 0 := hstd.2.2.2.1 a
      rw [h0, map_zero]
    · rw [← Set.image_univ]
      refine mulVec_mem_span X.B.I p.1 _ hM0 X.eR _ _ ?_
      rw [hMp]
      refine hn2 _ (fun a => ?_)
      show hR (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J (ratV (F := X.B.I.F) (Fv X.B.I.F p.1) (X.eR a))
        (PI.FinKW.vecV X.B.I p.1 y') = 0
      rw [← vecV_incl, ← psiV_hA, hy' a, map_zero]
  have hN := MassDataMassesW.NLev.nLevel_holds X w y hyN hyK
  refine ⟨finHA X hb y, ⟨finHA X hb ((X.xu w)⁻¹ * y * X.xu w), ⟨_, hN, rfl⟩, ?_⟩, hsame⟩
  show finHA X hb (X.xu w) * finHA X hb ((X.xu w)⁻¹ * y * X.xu w) * (finHA X hb (X.xu w))⁻¹ = finHA X hb y
  rw [finHA_mul, finHA_mul, finHA_inv]
  group
end MassDataLevelSSteps
