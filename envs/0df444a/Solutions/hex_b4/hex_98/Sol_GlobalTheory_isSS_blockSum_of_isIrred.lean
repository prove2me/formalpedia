-- Prove2me | solution 1 for GlobalTheory.isSS_blockSum_of_isIrred
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:09:04.735426+00:00
-- url     : https://prove2.me/submissions/9a5cfd97-09ae-4726-a5f3-e49fb19ebb66

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_cf.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SemisimplificationConstituents
import Definitions.hex_72.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfSimpleSSup
import Definitions.hex_d0.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockSumSemisimple
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e8.hex_b2.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SemisimplificationConstituents_blockSum_apply
import Theorems.hex_c3.hex_d7.Thm_GlobalTheory_isSS_of_sSup_irreducible_eq_top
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {k Γ : Type} [Field k] [Group Γ] {r t : ℕ}
    (ρ : Γ →* Matrix (Fin r) (Fin r) k) (χ : Fin t → (Γ →* kˣ))
    (hρ : GlobalTheory.IndefiniteRowSideFullHecke.SemisimplificationConstituents.IsIrred (matRep ρ)) : IsSS (GlobalTheory.IndefiniteRowSideFullHecke.SemisimplificationConstituents.blockSum ρ χ) := by
  classical
  refine isSS_of_sSup_irreducible_eq_top _
    ({LinearMap.range (LinearMap.inl k (Fin r → k) (Fin t → k))} ∪
      Set.range fun c : Fin t =>
        Submodule.span k {((0, Pi.single c 1) : (Fin r → k) × (Fin t → k))}) ?_ ?_
  · rintro U (rfl | ⟨c, rfl⟩)
    · have key : ∀ g (v : Fin r → k), GlobalTheory.IndefiniteRowSideFullHecke.SemisimplificationConstituents.blockSum ρ χ g
          (LinearMap.inl k (Fin r → k) (Fin t → k) v) =
          LinearMap.inl k (Fin r → k) (Fin t → k) (matRep ρ g v) := by
        intro g v
        rw [GlobalTheory.IndefiniteRowSideFullHecke.SemisimplificationConstituents.blockSum_apply]
        refine Prod.ext rfl (funext fun c => ?_)
        simp
      refine ⟨?_, fun U' hle hU' => ?_⟩
      · rintro g _ ⟨v, rfl⟩
        exact ⟨_, (key g v).symm⟩
      · have hst : Stable (matRep ρ) (U'.comap (LinearMap.inl k (Fin r → k) (Fin t → k))) := by
          intro g v hv
          rw [Submodule.mem_comap, ← key]
          exact hU' g _ hv
        have hmap := Submodule.map_comap_eq_self hle
        rcases hρ.2 _ hst with h | h
        · left
          rw [← hmap, h, Submodule.map_bot]
        · right
          rw [← hmap, h, Submodule.map_top]
    · refine ⟨?_, fun U' hle _ => ?_⟩
      · intro g v hv
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hv
        refine Submodule.mem_span_singleton.2 ⟨a * ((χ c g : kˣ) : k), ?_⟩
        rw [GlobalTheory.IndefiniteRowSideFullHecke.SemisimplificationConstituents.blockSum_apply]
        refine Prod.ext ?_ (funext fun c' => ?_)
        · simp
        · by_cases h : c' = c
          · subst h
            simp [mul_comm]
          · simp [h]
      · have hne : ((0, Pi.single c 1) : (Fin r → k) × (Fin t → k)) ≠ 0 := by
          intro h
          have := congrFun (congrArg Prod.snd h) c
          simp at this
        exact (nonzero_span_atom _ hne).le_iff.1 hle
  · rw [eq_top_iff]
    rintro ⟨v, w⟩ -
    have hdec : ((v, w) : (Fin r → k) × (Fin t → k)) =
        LinearMap.inl k (Fin r → k) (Fin t → k) v +
          ∑ c : Fin t, w c • ((0, Pi.single c 1) : (Fin r → k) × (Fin t → k)) := by
      refine Prod.ext ?_ (funext fun c' => ?_)
      · simp [Prod.fst_sum]
      · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [hdec]
    refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ ?_)
    · exact Submodule.mem_sSup.2 fun N hN => hN _ (Or.inl rfl) ⟨v, rfl⟩
    · exact Submodule.mem_sSup.2 fun N hN =>
        hN _ (Or.inr ⟨c, rfl⟩) (Submodule.mem_span_singleton_self _)
end GlobalTheory
