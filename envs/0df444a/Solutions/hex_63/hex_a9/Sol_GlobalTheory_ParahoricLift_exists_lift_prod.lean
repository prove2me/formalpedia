-- Prove2me | solution 1 for GlobalTheory.ParahoricLift.exists_lift_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:24:36.080478+00:00
-- url     : https://prove2.me/submissions/5c3d7b35-7986-4b52-8908-84806be08ab2

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_a5.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAdelicUnitarySplitPlaceComponent
import Definitions.hex_bd.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHyperspecialOfSplitPlaceStabilizer
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Theorems.hex_04.hex_3b.Thm_GlobalTheory_ParahoricLift_diagOne_mem
import Theorems.hex_6b.hex_d8.Thm_GlobalTheory_ParahoricLift_topLeftBlock_blockDiagWithIdentityGL
import Theorems.hex_ba.hex_f8.Thm_GlobalTheory_ParahoricLift_exists_isIdemAt
import Theorems.hex_d9.hex_c1.Thm_GlobalTheory_ParahoricLift_exists_local_lift
import Theorems.hex_f5.hex_45.Thm_GlobalTheory_ParahoricLift_prod_map_single
import Theorems.hex_f8.hex_5c.Thm_GlobalTheory_ParahoricLift_redFn_list_prod
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_dc.hex_b5.Thm_Formalism_L2_DIV_mem_parLev
import Theorems.hex_21.hex_e4.Thm_GlobalTheory_LevSplit_finE_mem_UA
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR
open scoped TensorProduct InnerProductSpace Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ParahoricLift
open GlobalTheory.LevSplit Formalism.L2.NTheta
variable {D : D7}
namespace GlobalTheory.ParahoricLift
theorem _root_.solution (V : HSp D) (β : GL (Fin V.rank) (Lev.EAf D)) (L : LevDat D.host.E ℂ V.rank)
    (Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)) (N : ℕ) (hB : IsBaseFrame V β Λ N)
    (hc : ∀ PP ∈ L.Pg, ∀ PP', PP' ∈ L.Pg ∨ PP' ∈ L.Q → ¬ Lev.IsConjPl PP PP') (hd : Disjoint L.Pg L.Q)
    (g0 : G0 L.Pg L.r) :
    ∃ (e : L.Pg → Formalism.L2.Theta.AE D) (κ : L.Pg → GA D V),
      (∀ PP : L.Pg, IsIdemAt (e PP) PP.1 ∧ Formalism.L2.Theta.SuppAt (e PP) V (κ PP) ∧ κ PP ∈ GfC V ∧ finE V (κ PP) ∈ St β ∧
        redFn β PP.1 (finE V (κ PP)) = diagOne L.hr (g0 PP) ∧
        ∀ PP', PP' ∈ L.Pg ∨ PP' ∈ L.Q → PP' ≠ PP.1 → redFn β PP' (finE V (κ PP)) = 1) ∧
      ∀ l : List L.Pg, l.Nodup → (∀ PP, PP ∈ l) → IsLevelLift V β L g0 (l.map κ).prod ∧
        (∀ PP : L.Pg, redFn β PP.1 (finE V (l.map κ).prod) = diagOne L.hr (g0 PP)) ∧
        ∀ PP ∈ L.Q, redFn β PP (finE V (l.map κ).prod) = 1 := by
  choose e he using fun PP : L.Pg => exists_isIdemAt (hc PP.1 PP.2 PP.1 (Or.inl PP.2))
  choose κ h1 h2 h3 h4 h5 using fun PP : L.Pg => exists_local_lift hB (he PP) (diagOne L.hr (g0 PP))
  have h6 : ∀ (PP : L.Pg) PP', PP' ∈ L.Pg ∨ PP' ∈ L.Q → PP' ≠ PP.1 → redFn β PP' (finE V (κ PP)) = 1 :=
    fun PP PP' a b => h5 PP PP' b (hc PP.1 PP.2 PP' a)
  refine ⟨e, κ, fun PP => ⟨he PP, h1 PP, h2 PP, h3 PP, h4 PP, h6 PP⟩, fun l hl hall => ?_⟩
  obtain ⟨hS, hr⟩ := redFn_list_prod V β (l.map κ) (by
    intro g hg
    obtain ⟨PP, -, rfl⟩ := List.mem_map.1 hg
    exact h3 PP)
  have rg : ∀ PP : L.Pg, redFn β PP.1 (finE V (l.map κ).prod) = diagOne L.hr (g0 PP) := by
    intro PP
    rw [hr, List.map_map, prod_map_single hl (hall PP) ((fun g => redFn β PP.1 (finE V g)) ∘ κ) (fun a ha =>
      h6 a PP.1 (Or.inl PP.2) fun h => ha (Subtype.ext h.symm))]
    exact h4 PP
  have rq : ∀ PP ∈ L.Q, redFn β PP (finE V (l.map κ).prod) = 1 := by
    intro PP hP
    rw [hr, List.map_map]
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    exact h6 a PP (Or.inr hP) fun h => Finset.disjoint_left.1 hd a.2 (h ▸ hP)
  refine ⟨⟨Subgroup.list_prod_mem _ fun g hg => ?_,
    mem_parLev.2 ⟨finE_mem_UA V _, hS, fun PP hP => ?_, fun PP hP => ?_⟩, funext fun PP => ?_⟩, rg, rq⟩
  · obtain ⟨PP, -, rfl⟩ := List.mem_map.1 hg
    exact h2 PP
  · rw [rg ⟨PP, hP⟩]; exact diagOne_mem _ _ _
  · rw [rq PP hP]; exact Subgroup.one_mem _
  · show upperLeftBlock L.hr (redFn β PP.1 _) = _
    rw [rg PP, topLeftBlock_blockDiagWithIdentityGL]
end GlobalTheory.ParahoricLift
