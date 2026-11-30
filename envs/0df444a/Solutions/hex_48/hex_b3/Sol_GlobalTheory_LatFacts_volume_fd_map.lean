-- Prove2me | solution 1 for GlobalTheory.LatFacts.volume_fd_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T14:10:24.027223+00:00
-- url     : https://prove2.me/submissions/ca6cd807-2fa6-400a-842a-0ede32374a59

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_84.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TranslatedLatticeAtInfinityFullCovolumeDual
import Theorems.hex_07.hex_95.Thm_GlobalTheory_LatFacts_volume_cube
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase Module
noncomputable section
open GlobalTheory GlobalTheory.LatFacts
variable (E : Type) [Field E] [NumberField E] (j : ℕ)
open Classical
namespace GlobalTheory.LatFacts
theorem _root_.solution [IsTotallyComplex E] {ι : Type} [Fintype ι] (b : Basis ι ℝ (mixedEmbedding.mixedSpace E)) :
    volume.real (ZSpan.fundamentalDomain ((Pi.basis fun _ : Fin j => b).map (mix E j))) =
      volume.real (ZSpan.fundamentalDomain b) ^ j := by
  haveI : (volume : Measure (Fin j → mixedEmbedding.mixedSpace E)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  haveI : @BorelSpace (Fin j → mixedEmbedding.mixedSpace E) _ MeasureSpace.toMeasurableSpace := Pi.borelSpace
  have hpi : ∀ {κ : Type} [Fintype κ] (c : Basis κ ℝ (mixedEmbedding.mixedSpace E)),
      volume.real (ZSpan.fundamentalDomain (Pi.basis fun _ : Fin j => c)) =
        volume.real (ZSpan.fundamentalDomain c) ^ j := by
    intro κ _ c
    have : ZSpan.fundamentalDomain (Pi.basis fun _ : Fin j => c) =
        Set.pi Set.univ fun _ => ZSpan.fundamentalDomain c := by
      ext y
      simp only [ZSpan.mem_fundamentalDomain, Pi.basis_repr, Sigma.forall, Set.mem_pi, Set.mem_univ,
        true_implies]
    rw [this, measureReal_def, volume_pi_pi, ENNReal.toReal_prod, measureReal_def]
    simp
  let s := (mixedEmbedding.stdBasis E).reindex ((mixedEmbedding.stdBasis E).indexEquiv b)
  have hs : ZSpan.fundamentalDomain s = ZSpan.fundamentalDomain (mixedEmbedding.stdBasis E) :=
    ZSpan.fundamentalDomain_reindex _ _
  have hs1 : volume.real (ZSpan.fundamentalDomain s) = 1 := by
    rw [hs, Measure.real, mixedEmbedding.volume_fundamentalDomain_stdBasis]; simp
  have hc : ZSpan.fundamentalDomain ((Pi.basis fun _ : Fin j => s).map (mix E j)) = cube E j := by
    ext y
    simp only [ZSpan.mem_fundamentalDomain, Basis.map_repr, LinearEquiv.trans_apply, Pi.basis_repr, Sigma.forall]
    have : ∀ a, (∀ i, s.repr ((mix E j).symm y a) i ∈ Set.Ico (0 : ℝ) 1) ↔
        ∀ w, (y w a).re ∈ Set.Ico (0 : ℝ) 1 ∧ (y w a).im ∈ Set.Ico (0 : ℝ) 1 := by
      intro a
      rw [← ZSpan.mem_fundamentalDomain, hs, ZSpan.mem_fundamentalDomain]
      simp only [Sum.forall, Prod.forall, Fin.forall_fin_two, mixedEmbedding.stdBasis_apply_isReal,
        mixedEmbedding.stdBasis_apply_isComplex_fst, mixedEmbedding.stdBasis_apply_isComplex_snd]
      constructor
      · intro h w
        exact h.2 ⟨w, IsTotallyComplex.isComplex w⟩
      · intro h
        exact ⟨fun w => absurd w.2 (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1)),
          fun w => h w.1⟩
    simp only [this, cube, Set.mem_setOf_eq]
    exact forall_swap
  rw [ZSpan.measureReal_fundamentalDomain _ volume ((Pi.basis fun _ : Fin j => s).map (mix E j)), hc,
    ← hpi b, ZSpan.measureReal_fundamentalDomain _ volume (Pi.basis fun _ : Fin j => s), hpi s, hs1,
    Measure.real, volume_cube, Basis.det_map]
  have : (mix E j).symm ∘ ((Pi.basis fun _ : Fin j => b).map (mix E j)) = Pi.basis fun _ : Fin j => b :=
    funext fun i => by rw [Function.comp_apply, Basis.map_apply, LinearEquiv.symm_apply_apply]
  rw [this]
  simp
end GlobalTheory.LatFacts
