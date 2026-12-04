-- Prove2me | solution 1 for GlobalTheory.HerrNatural.exists_lift_dense
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:17:22.690797+00:00
-- url     : https://prove2.me/submissions/abe93f37-2ea0-4770-ad58-6019654d4532

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorProperties
import Definitions.hex_f1.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HausdorffOfModuleTopologyFiniteDimensional
import Theorems.hex_ba.hex_f6.Thm_GlobalTheory_HerrNatural_le_v_iff
import Theorems.hex_f7.hex_28.Thm_GlobalTheory_HerrNatural_norm_eq_of_v_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d5.hex_01.Thm_GlobalTheory_Cyc_cyc_basic
import Theorems.hex_8a.hex_fd.Thm_GlobalTheory_Cyc_gen_dense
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
open GlobalTheory GlobalTheory.HerrNatural
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc TensorProduct
variable {l : ℕ} [Fact l.Prime]
set_option maxHeartbeats 1000000
namespace GlobalTheory.HerrNatural
theorem _root_.solution (P : LocPrime l) (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL)
    (act : GQ l →* (PadicComplex l ≃+* PadicComplex l)) (hact : IsActC act)
    (W : LocWach (P.PD K) ↥LL.1 ↥(OL LL) (P.v LL) (Module.finrank ℚ_[l] ↥(K0 K))) (hs : W.s = s) :
    ∃ γ : ↥W.GKs, W.resΓ (γ : ↥(GK K)) = W.gam ∧
      Dense {x : ↥W.GKs | ∃ h ∈ {h : ↥W.GKs | W.resΓ (h : ↥(GK K)) = 1}, ∃ a : ℕ, x = h * γ ^ a} := by
  have hχ : IsCyc P.χQ := P.χQ_cyc
  have hb := (GlobalTheory.Cyc.cyc_basic l P.χQ hχ).2.2 K
  have hK0 : ∀ g : ↥(GK K), (g : GQ l) ∈ (K0 K).fixingSubgroup := fun g x => g.2 ⟨x.1, x.2.1⟩
  have hGj : ∀ g : GQ l, g ∈ Gj K s → g ∈ GK K := fun g hg x => hg ⟨x.1, h.2.2.1 x.2⟩
  have hmap : ∀ g : ↥(GK K), algebraMap ℚ_[l] ↥LL.1 (((P.PD K).χ g : ℚ_[l]ˣ) : ℚ_[l]) - 1 =
      algebraMap ℚ_[l] ↥LL.1 ((P.χQ g : ℚ_[l]) - 1) := by
    intro g
    rw [P.PD_χ, map_sub, map_one]
  have hmem : ∀ g : ↥(GK K), g ∈ W.GKs ↔ (g : GQ l) ∈ Gj K s := by
    intro g
    rw [W.GKs_def, hmap, hs, le_v_iff, (hb g (hK0 g)).1]
  obtain ⟨g, hg⟩ := W.resΓ_onto W.gam
  have hv : P.v LL (algebraMap ℚ_[l] ↥LL.1 ((P.χQ g : ℚ_[l]) - 1)) = (s : WithTop ℚ) := by
    rw [← hmap, ← W.χΓ_res, hg, W.gam_gen, hs]
  have hn := norm_eq_of_v_eq P LL _ s hv
  have hgj : (g : GQ l) ∈ Gj K s := ((hb g (hK0 g)).1 s).2 hn.le
  have hd := ((GlobalTheory.Cyc.gen_dense l act P.χQ hact hχ K s ⟨h.1, h.2.1⟩).2 g ⟨hgj, hn⟩).2.2
  refine ⟨⟨g, (hmem g).2 hgj⟩, hg, fun x => ?_⟩
  let ι : ↥W.GKs → GQ l := fun y => ((y : ↥(GK K)) : GQ l)
  have hι : Topology.IsInducing ι := Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
  rw [hι.closure_eq_preimage_closure_image]
  refine closure_mono ?_ (hd ((hmem x).1 x.2))
  rintro y ⟨η, hη, a, rfl⟩
  have hη0 : η ∈ (K0 K).fixingSubgroup := fun x => hη ⟨x.1, (le_sup_left : K0 K ≤ Kinf K) x.2⟩
  have hη1 : P.χQ η = 1 := (hb η hη0).2.1 hη
  have hηj : η ∈ Gj K s := ((hb η hη0).1 s).2 (by
    rw [hη1]
    simp)
  let η' : ↥W.GKs := ⟨⟨η, hGj η hηj⟩, (hmem _).2 hηj⟩
  refine ⟨η' * ⟨g, (hmem g).2 hgj⟩ ^ a, ⟨η', ?_, a, rfl⟩, rfl⟩
  apply W.χΓ_inj
  rw [map_one]
  apply Units.ext
  apply Subtype.ext
  have := W.χΓ_res (η' : ↥(GK K))
  rw [P.PD_χ] at this
  change _ = algebraMap ℚ_[l] ↥LL.1 (P.χQ η : ℚ_[l]) at this
  rw [hη1, Units.val_one, map_one] at this
  exact this
end GlobalTheory.HerrNatural
