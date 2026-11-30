-- Prove2me | solution 1 for GlobalTheory.LocalH1Finiteness.finite_continuous_cocycles_localGaloisRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:31:19.185136+00:00
-- url     : https://prove2.me/submissions/c2a34346-7f58-449a-a0f0-12e66e007d83

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_87.hex_2a.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerRankVanishing
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_e1.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixingSubgroupEquivBicontinuous
import Definitions.hex_ea.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteContinuousCocyclesLocalGaloisRep
import Theorems.hex_4d.hex_77.Thm_GlobalTheory_LocalH1Finiteness_finite_cocycles_of_compact_cover
import Theorems.hex_5a.hex_85.Thm_GlobalTheory_LocalH1Finiteness_norm_toLL_le
import Theorems.hex_2b.hex_4b.Thm_GlobalTheory_LocalH1Finiteness_rep_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_90.hex_91.Thm_GlobalTheory_fixingSubgroupEquiv_bicontinuous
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction GlobalTheory.IndefiniteRowSideFullHecke.LengthValuationTwists
open GlobalTheory GlobalTheory.LocalH1Finiteness
open Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime] {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
  {Gw : Subgroup (Ω ≃ₐ[E] Ω)} {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
  (Bw : LocBridge l E Ω Gw O)
variable {l : ℕ} [Fact l.Prime] {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
  {Gw : Subgroup (Ω ≃ₐ[E] Ω)} {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
  (Bw : _root_.Formalism.BasicNotions.LocBridge l E Ω Gw O)
namespace GlobalTheory.LocalH1Finiteness
namespace _root_.GlobalTheory.LocalH1Finiteness
theorem _root_.solution (hK : _root_.Formalism.GaloisCohomology.LocalFinitenessK) {m : ℕ}
    (r : ↥Gw →* GL (Fin m) O)
    (hr : Continuous fun g => (r g : Matrix (Fin m) (Fin m) O)) :
    Module.Finite ↥Bw.LL.1 (_root_.Formalism.WeaklyAdmissibleFiltrations.continuousCocycles (Bw.rep r)) := by
  haveI : FiniteDimensional ℚ_[l] ↥Bw.LL.1 := Bw.LL.2
  haveI : FiniteDimensional ℚ_[l] ↥Bw.Kw.1 := Bw.Kw.2
  have htoLL : Continuous Bw.toLL := by
    show Continuous (fun x => ((Bw.eO x : _) : ↥Bw.LL.1))
    exact continuous_subtype_val.comp Bw.eO_cont
  let φ : _root_.Formalism.GaloisCohomology.GK l Bw.Kw.1 →* ↥(_root_.Formalism.BasicNotions.Loc.GK Bw.Kw) :=
    (Bw.Kw.1.fixingSubgroupEquiv.symm : _ ≃* _).toMonoidHom
  refine _root_.GlobalTheory.LocalH1Finiteness.finite_cocycles_of_compact_cover (l := l) (Bw.rep r) ?_ ?_ φ ?_ ?_ ?_
  · unfold _root_.ReciprocityTheory.Gal.ContAction
    have hent : ∀ a b, Continuous fun g : ↥(_root_.Formalism.BasicNotions.Loc.GK Bw.Kw) =>
        Bw.toLL ((r (Bw.e.symm g) : Matrix (Fin m) (Fin m) O) a b) := fun a b =>
      htoLL.comp ((hr.comp Bw.e_symm_cont).matrix_elem a b)
    refine continuous_pi fun a => ?_
    simp only [_root_.GlobalTheory.LocalH1Finiteness.rep_apply]
    exact continuous_finset_sum _ fun b _ =>
      ((hent a b).comp continuous_fst).mul ((continuous_apply b).comp continuous_snd)
  · intro g v
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun a => ?_
    rw [_root_.GlobalTheory.LocalH1Finiteness.rep_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg v) fun b _ => ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (_root_.GlobalTheory.LocalH1Finiteness.norm_toLL_le Bw _)).trans
      (norm_le_pi_norm v b)
  · exact (_root_.GlobalTheory.fixingSubgroupEquiv_bicontinuous _ _ Bw.Kw.1).2
  · exact Bw.Kw.1.fixingSubgroupEquiv.symm.surjective
  · intro r' M _ _ _ _ _ rho hr' hc
    exact (hK l Bw.Kw.1 Bw.Kw.2 r' M rho hr' hc).2.1
end _root_.GlobalTheory.LocalH1Finiteness
end GlobalTheory.LocalH1Finiteness
