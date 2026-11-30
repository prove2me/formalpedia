-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.rho_sub_eq_card_opposite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T06:18:25.988436+00:00
-- url     : https://prove2.me/submissions/47f32c6e-dc1d-4457-b4b9-bf2454469537

import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_e4.hex_03.Def_Formalism_GL3MeanSquares_GenusMassVolumeResults
import Definitions.hex_31.hex_8f.Def_Formalism_GL3MeanSquares_GlobalBoundRefinementResults
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_62.hex_ea.Def_Formalism_GL3MeanSquares_FinalB
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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


section
noncomputable section
namespace Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
end Formalism.MainNotions.StandardLattice
namespace Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
section P3
open Formalism.MainNotions.S MeasureTheory
open scoped InnerProductSpace
private lemma card_split_lemma {α : Type*} (S : Finset α) (p : α → Prop) [DecidablePred p] :
    (S.filter p).card + (S.filter (fun a => ¬ p a)).card = S.card := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  by_cases h : p a <;> simp [h]
end P3
end Formalism.MainNotions.StandardLattice
namespace Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
end Formalism.MainNotions.StandardLattice
namespace Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
section Landherr
variable {E : Type} [Field E] [NumberField E] [StarRing E]
end Landherr
end Formalism.MainNotions.StandardLattice
namespace Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
end Formalism.MainNotions.StandardLattice
namespace Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
section Transport
open Formalism.HermitianLatticesTheory Formalism.ThetaLiftIndependence
variable {K V V' : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [AddCommGroup V'] [Module K V'] [Module (𝓞 K) V']
  [IsScalarTower (𝓞 K) K V']
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {h' : V' →ₗ⋆[K] V' →ₗ[K] K}
end Transport
end Formalism.MainNotions.StandardLattice
namespace Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
attribute [instance] ColCount.fι ColCount.grp ColCount.fin ColCount.fY ColCount.act
end Formalism.MainNotions.StandardLattice
namespace Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
end Formalism.MainNotions.StandardLattice
namespace Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
end Formalism.MainNotions.StandardLattice
namespace Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
end Formalism.MainNotions.StandardLattice
namespace Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
end Formalism.MainNotions.StandardLattice
namespace Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
section T3
open Formalism.MainNotions.S MeasureTheory
open scoped InnerProductSpace
end T3
end Formalism.MainNotions.StandardLattice
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution {N : ℕ} (s : Fin N → Bool) (a b : Fin N) (hab : a < b) (hs : s a = s b) :
    rhoN s a - rhoN s b = ((univ.filter (fun c : Fin N => a < c ∧ c < b ∧ s c ≠ s a)).card : ℝ) := by
  unfold rhoN
  have e1 := card_split_lemma
    (univ.filter (fun x : Fin N => a < x ∧ s x ≠ s a)) (fun x => x < b)
  have e2 := card_split_lemma
    (univ.filter (fun x : Fin N => x < b ∧ s x ≠ s b)) (fun x => a < x)
  have m1 : (univ.filter (fun x : Fin N => a < x ∧ s x ≠ s a)).filter (fun x => x < b) =
      univ.filter (fun c : Fin N => a < c ∧ c < b ∧ s c ≠ s a) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have m2 : (univ.filter (fun x : Fin N => a < x ∧ s x ≠ s a)).filter (fun x => ¬ x < b) =
      univ.filter (fun x : Fin N => b < x ∧ s x ≠ s b) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨_, hsx⟩, hxb⟩
      refine ⟨lt_of_le_of_ne (not_lt.mp hxb) ?_, fun h => hsx (h.trans hs.symm)⟩
      rintro rfl
      exact hsx hs.symm
    · rintro ⟨hbx, hsx⟩
      exact ⟨⟨hab.trans hbx, fun h => hsx (h.trans hs)⟩, not_lt.mpr hbx.le⟩
  have m3 : (univ.filter (fun x : Fin N => x < b ∧ s x ≠ s b)).filter (fun x => a < x) =
      univ.filter (fun c : Fin N => a < c ∧ c < b ∧ s c ≠ s a) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hxb, hsx⟩, hax⟩
      exact ⟨hax, hxb, fun h => hsx (h.trans hs)⟩
    · rintro ⟨hax, hxb, hsx⟩
      exact ⟨⟨hxb, fun h => hsx (h.trans hs.symm)⟩, hax⟩
  have m4 : (univ.filter (fun x : Fin N => x < b ∧ s x ≠ s b)).filter (fun x => ¬ a < x) =
      univ.filter (fun x : Fin N => x < a ∧ s x ≠ s a) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨_, hsx⟩, hax⟩
      refine ⟨lt_of_le_of_ne (not_lt.mp hax) ?_, fun h => hsx (h.trans hs)⟩
      rintro rfl
      exact hsx hs
    · rintro ⟨hxa, hsx⟩
      exact ⟨⟨hxa.trans hab, fun h => hsx (h.trans hs.symm)⟩, not_lt.mpr hxa.le⟩
  rw [m1, m2] at e1
  rw [m3, m4] at e2
  rw [← e1, ← e2]
  push_cast
  ring
end Formalism.MainNotions.StandardLattice
