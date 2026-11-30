-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RelativeIndexFlags.exists_upUni
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:01:59.645128+00:00
-- url     : https://prove2.me/submissions/98c61105-b94c-460f-a60c-0fe4ff63094b

import Mathlib
import Definitions.hex_dd.hex_87.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_HTSpanLeft
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_04.hex_e3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_ExistsUpUni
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
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RelativeIndexFlags
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ}
variable {f : Fin (r + 1) → S.V}
namespace Formalism.L2.SG.Pf.RelativeIndexFlags
theorem _root_.solution {Λ : Submodule (𝓞 E) S.V} {T : E} {F : LFlag S r T} {n : S.V ≃ₗ[E] S.V}
    (hn : n ∈ NLam Λ F) :
    ∃ N : Matrix (Fin (r + 1)) (Fin (r + 1)) E, IsUpUni N ∧ RepM (frame F) n N := by
  obtain ⟨-, h1, h2⟩ := hn
  have hzo : ∀ x ∈ Submodule.span E (Set.range F.fl.e), S.hT x F.fl.z = 0 := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem y hy => obtain ⟨a, rfl⟩ := hy; exact F.fl.z_orth a
    | zero => simp
    | add y w _ _ hy hw => simp [hy, hw]
    | smul a y _ hy => simp [hy]
  have hzmem : F.fl.z ∈ orth S (Xsp F) := by
    simp only [Formalism.MainNotions.S.Lat.orth, Submodule.mem_iInf, LinearMap.mem_ker]
    exact fun x hx => hzo x hx
  have col : ∀ b : Fin (r + 1), ∃ v : Fin (r + 1) → E,
      (∀ c, b < c → v c = 0) ∧ v b = 1 ∧ n (frame F b) = ∑ c, v c • frame F c := by
    intro b
    cases b using Fin.lastCases with
    | last =>
      have hm : n F.fl.z - F.fl.z ∈ Submodule.span E (Set.range F.fl.e) := h2 _ hzmem
      obtain ⟨d, hd⟩ : ∃ d : Fin r → E, ∑ i, d i • F.fl.e i = n F.fl.z - F.fl.z := by
        rwa [Submodule.mem_span_range_iff_exists_fun] at hm
      refine ⟨Fin.snoc (α := fun _ => E) d 1, fun c hc => absurd hc (not_lt.2 (Fin.le_last c)), by simp, ?_⟩
      simp only [Formalism.MainNotions.S.Lat.frame, Formalism.MainNotions.S.FlagG.fvec, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
        Fin.snoc_last, one_smul]
      rw [hd]
      abel
    | cast i =>
      have hi : F.fl.e i ∈ Submodule.span E (F.fl.e '' {k : Fin r | k.1 < i.1 + 1}) :=
        Submodule.subset_span ⟨i, by simp, rfl⟩
      have hm : n (F.fl.e i) - F.fl.e i ∈ Submodule.span E (F.fl.e '' {k : Fin r | k.1 < i.1}) := h1 i.1 _ hi
      obtain ⟨l, hl, hle⟩ : ∃ l ∈ Finsupp.supported E E {k : Fin r | k.1 < i.1},
          Finsupp.linearCombination E F.fl.e l = n (F.fl.e i) - F.fl.e i := by
        rw [← Finsupp.mem_span_image_iff_linearCombination]
        exact hm
      rw [Finsupp.mem_supported'] at hl
      have hli : l i = 0 := hl i (by simp)
      rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype l (fun k a => a • F.fl.e k) (fun k => zero_smul E _)] at hle
      refine ⟨Fin.snoc (α := fun _ => E) (fun k => if k = i then 1 else l k) 0, ?_, by simp, ?_⟩
      · intro c hc
        cases c using Fin.lastCases with
        | last => simp
        | cast k =>
          have hik : i < k := Fin.castSucc_lt_castSucc_iff.1 hc
          simp only [Fin.snoc_castSucc, if_neg (ne_of_gt hik)]
          exact hl k (by simp only [Set.mem_setOf_eq, not_lt]; exact Fin.le_iff_val_le_val.1 hik.le)
      · have key : ∀ k, (if k = i then (1 : E) else l k) = l k + if k = i then 1 else 0 := by
          intro k
          split_ifs with h
          · simp [h, hli]
          · simp
        simp only [Formalism.MainNotions.S.Lat.frame, Formalism.MainNotions.S.FlagG.fvec, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
          Fin.snoc_last, zero_smul, add_zero, key, add_smul, Finset.sum_add_distrib, ite_smul, one_smul,
          Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [hle]
        abel
  choose v hv0 hv1 hvn using col
  refine ⟨fun c b => v b c, ?_, ?_⟩
  · intro i j
    exact ⟨fun hji => hv0 j i hji, fun hij => by subst hij; exact hv1 i⟩
  · intro b
    exact hvn b
end Formalism.L2.SG.Pf.RelativeIndexFlags
