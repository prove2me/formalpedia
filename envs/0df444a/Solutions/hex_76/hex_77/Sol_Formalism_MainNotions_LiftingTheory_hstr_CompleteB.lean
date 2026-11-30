-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.hstr_CompleteB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:07:44.73402+00:00
-- url     : https://prove2.me/submissions/4690dfff-763c-4da3-aa7d-1b8c2f4f5e8b

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_44.hex_a5.Thm_Formalism_MainNotions_LiftingTheory_liftb_letE_mem
import Theorems.hex_e3.hex_9f.Thm_Formalism_MainNotions_LiftingTheory_liftb_split
import Theorems.hex_af.hex_c5.Thm_Formalism_MainNotions_LiftingTheory_hstr_coord
import Theorems.hex_19.hex_30.Thm_Formalism_MainNotions_LiftingTheory_hstr_single_mem
import Theorems.hex_8b.hex_a5.Thm_Formalism_MainNotions_LiftingTheory_hstr_eval_mem
import Theorems.hex_3a.hex_fe.Thm_P2M_Formalism_MainNotions_LiftingTheory_hstr___mem_86804c3abece
import Theorems.hex_d6.hex_39.Thm_Formalism_MainNotions_LiftingTheory_hstr_Q_mem
import Theorems.hex_ee.hex_4f.Thm_Formalism_MainNotions_LiftingTheory_hstr_syn_coe
import Theorems.hex_f4.hex_f5.Thm_Formalism_MainNotions_LiftingTheory_hstr_syn_letter
import Theorems.hex_6e.hex_b1.Thm_Formalism_MainNotions_LiftingTheory_hstr_syn_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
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
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable [NeZero n]
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (W : LocWach PD LL O v n) [IsAdicComplete (hstrI₀ O PD.p) (PowerSeries O)]
    (T : LocLat G Qp LL O) (hfree : Formalism.MainNotions.DeltaInvariantLattices.wachFree W T) : liftb_Complete W T := by
  refine ⟨hstrI O n PD.p, hstr_Q_mem W, hstr_φ_mem W, ?_⟩
  choose r b hb huniq using hfree.2
  have hinj : Function.Injective (hstrSyn W T r b hb) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    funext κ
    obtain ⟨i, j⟩ := κ
    have h1 := hstr_syn_letter W T r b hb c i
    rw [hc] at h1
    have h2 : (0 : W.DD T) = ∑ j, (Pi.single i (c ⟨i, j⟩) : LetA O n) • b i j := by
      rw [← h1]; simp
    have h3 : (0 : W.DD T) = ∑ j, (Pi.single i ((fun _ => 0 : Fin (r i) → PowerSeries O) j) :
        LetA O n) • b i j := by simp
    exact congrFun ((huniq i 0 (W.Nl T i).zero_mem).unique h2 h3) j
  have hsurj : Function.Surjective (hstrSyn W T r b hb) := by
    intro x
    have h1 : ∀ i, ∃ a : Fin (r i) → PowerSeries O,
        (letE i : LetA O n) • (x : W.DD T) = ∑ j, (Pi.single i (a j) : LetA O n) • b i j :=
      fun i => (huniq i _ (liftb_letE_mem W T i x.2)).exists
    choose a ha using h1
    refine ⟨fun κ => a κ.1 κ.2, Subtype.ext ?_⟩
    rw [hstr_syn_coe, liftb_split W T (x : W.DD T)]
    exact Finset.sum_congr rfl (fun i _ => (ha i).symm)
  let e : ↥(W.N T) ≃+ ((Σ i, Fin (r i)) → PowerSeries O) :=
    (AddEquiv.ofBijective (hstrSyn W T r b hb) ⟨hinj, hsurj⟩).symm
  have he : ∀ c, e (hstrSyn W T r b hb c) = c := fun c =>
    (AddEquiv.ofBijective (hstrSyn W T r b hb) ⟨hinj, hsurj⟩).symm_apply_apply c
  have he' : ∀ x, hstrSyn W T r b hb (e x) = x := fun x =>
    (AddEquiv.ofBijective (hstrSyn W T r b hb) ⟨hinj, hsurj⟩).apply_symm_apply x
  refine hstr_coord (hstrI O n PD.p) (hstrI₀ O PD.p) e (fun k x => ⟨fun hx => ?_, fun hx => ?_⟩)
  · refine Submodule.smul_induction_on (p := fun x => ∀ κ, e x κ ∈ hstrI₀ O PD.p ^ k) hx ?_ ?_
    · intro a ha y _ κ
      rw [← he' y, hstr_syn_smul, he]
      exact Ideal.mul_mem_right _ _ (hstr_eval_mem κ.1 k ha)
    · intro y z hy hz κ
      rw [map_add]
      exact Ideal.add_mem _ (hy κ) (hz κ)
  · rw [← he' x]
    show (∑ κ : (Σ i, Fin (r i)), (Pi.single κ.1 (e x κ) : LetA O n) •
      (⟨b κ.1 κ.2, liftb_Nl_le W T κ.1 (hb κ.1 κ.2)⟩ : ↥(W.N T))) ∈ _
    exact Submodule.sum_mem _ (fun κ _ =>
      Submodule.smul_mem_smul (hstr_single_mem κ.1 k (hx κ)) Submodule.mem_top)
end Formalism.MainNotions.LiftingTheory
