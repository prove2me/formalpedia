-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.Cone.exists_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:28:34.9831+00:00
-- url     : https://prove2.me/submissions/2efdfe2d-2fb5-4eee-b7f1-6b35fd38a187

import Definitions.hex_ec.hex_07.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_SACommSES
import Definitions.hex_ec.hex_e3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_LowestKTypeVectorExists
import Definitions.hex_bc.hex_32.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_IsKRelationCompactWordAction
import Theorems.hex_37.hex_f2.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_Cone_sC_mul
import Theorems.hex_1d.hex_e4.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_Cone_compactWordAction_commute
import Theorems.hex_f2.hex_24.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_Cone_s__sC_28cb1255ff7f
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
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK ReciprocityTheory.ChartRestriction.DS.Lap.LemK.Cone
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M] {MM : Type*} [AddCommGroup MM] [Module ℂ MM]
  {ε : Fin n → Bool} {E : Fin n → Fin n → Module.End ℂ M} {V : Submodule ℂ M}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK.Cone
theorem _root_.solution (hV : IsKStableSub ε E V) (EM : Fin n → Fin n → Module.End ℂ MM) (φ : MM)
    (ℓ : V →ₗ[ℂ] ℂ) (W0 : Submodule ℂ (KS (n := n) V)) (hW0 : IsKStableSub ε (compactWordAction ε E V hV) W0)
    (hθ : ∀ x ∈ W0, sθ V EM φ ℓ x = 0) :
    ∃ W : Submodule ℂ (KS (n := n) V), W0 ≤ W ∧ IsKStableSub ε (sA ε E V hV) W ∧
      ∀ x ∈ W, sθ V EM φ ℓ x = 0 := by
  let G : Set (KS (n := n) V) := {x | x ∈ W0 ∨ ∃ c d, ∃ y ∈ W0, x = sC V c d y}
  refine ⟨Submodule.span ℂ G, fun x hx => Submodule.subset_span (Or.inl hx), fun a b hab x hx => ?_,
    fun x hx => ?_⟩
  · refine (Submodule.span_le (p := (Submodule.span ℂ G).comap (sA ε E V hV a b))).mpr ?_ hx
    have e : ∀ y, sA ε E V hV a b y = compactWordAction ε E V hV a b y + sC V a b y := fun y => by simp [compactWordAction]
    rintro y (hy | ⟨c, d, y, hy, rfl⟩)
    · show sA ε E V hV a b y ∈ Submodule.span ℂ G
      rw [e]
      exact add_mem (Submodule.subset_span (Or.inl (hW0 a b hab y hy)))
        (Submodule.subset_span (Or.inr ⟨a, b, y, hy, rfl⟩))
    · show sA ε E V hV a b (sC V c d y) ∈ Submodule.span ℂ G
      rw [e, ← Module.End.mul_apply, compactWordAction_commute, ← Module.End.mul_apply (sC V a b), sC_mul]
      refine add_mem (Submodule.subset_span (Or.inr ⟨c, d, _, hW0 a b hab y hy, rfl⟩)) ?_
      split_ifs
      · exact Submodule.subset_span (Or.inr ⟨a, d, y, hy, rfl⟩)
      · exact Submodule.zero_mem _
  · refine (Submodule.span_le (p := LinearMap.ker (sθ V EM φ ℓ))).mpr ?_ hx
    rintro y (hy | ⟨c, d, y, hy, rfl⟩)
    · exact hθ y hy
    · show sθ V EM φ ℓ (sC V c d y) = 0
      rw [sθ_sC, hθ y hy]; simp
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK.Cone
