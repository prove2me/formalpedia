-- Prove2me | solution 1 for GlobalTheory.LevelIsometry.exists_sim_trivial_away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:04:48.311789+00:00
-- url     : https://prove2.me/submissions/d69b6179-5860-4685-ae01-58365cd9b467

import Mathlib
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_dd.hex_aa.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ThetaLeMsupOfSetC
import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_e4.hex_1f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LatOfLamSt
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_1b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModNOfDvdModulus
import Definitions.hex_70.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCompletedIsometryInducingHalfLevelAutomorp
import Theorems.hex_f0.hex_74.Thm_GlobalTheory_LevelIsometry_exists_tower
import Theorems.hex_62.hex_d8.Thm_GlobalTheory_LevelIsometry_exists_split
import Theorems.hex_f8.hex_51.Thm_GlobalTheory_LevelIsometry_modN_mul_of_coprime
import Theorems.hex_4a.hex_dd.Thm_GlobalTheory_LevelIsometry_exists_glue
import Theorems.hex_76.hex_59.Thm_Formalism_EigenvalueLevelCeiling_ThreeFormsAlt_exists_split
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_74.hex_34.Thm_GlobalTheory_SimAlg_dvd_form_sub
import Theorems.hex_7c.hex_86.Thm_GlobalTheory_SimAlg_exists_inv
import Theorems.hex_ca.hex_b5.Thm_GlobalTheory_SimAlg_modN_neg
import Theorems.hex_28.hex_c6.Thm_GlobalTheory_SimLift_IsSimMod_of_dvd
import Theorems.hex_44.hex_3f.Thm_GlobalTheory_SimLift_exists_inv
import Theorems.hex_15.hex_6c.Thm_GlobalTheory_SimLift_modN_of_dvd_modulus
import Theorems.hex_cd.hex_ff.Thm_GlobalTheory_SimLift_modN_trans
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
open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.DivisionValues Formalism.EigenvalueLevelCeiling
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.FormTies
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LevelIsometry
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Host Sim)
open GlobalTheory.SimLift GlobalTheory.SimAlg
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (D : Datum H)
namespace GlobalTheory.LevelIsometry
theorem _root_.solution {M : ℕ} (hM : 0 < M) {F : D.La →ₗ[𝓞 E] D.La} (hF : IsSimMod D M F 1) :
    ∃ g : Sim D, (∀ n, g.ν n = 1) ∧ (∀ x, D.ModN M (g.f M x - F x)) ∧
      ∀ N : ℕ, 0 < N → Nat.Coprime N M → ∀ x, D.ModN N (g.f N x - x) := by
  obtain ⟨s, hs0, hs1, hs2⟩ := exists_tower D hM hF
  choose a b k habk using exists_split M
  have hcop : ∀ {x y j : ℕ}, x ∣ M ^ (j + 1) → Nat.Coprime y M → Nat.Coprime x y := fun h1 h2 =>
    Nat.Coprime.coprime_dvd_left h1 (Nat.Coprime.pow_left _ h2.symm)
  have hex : ∀ n, ∃ G : D.La →ₗ[𝓞 E] D.La, 0 < n →
      (∀ x, D.ModN (a n) (G x - s (k n) x)) ∧ ∀ x, D.ModN (b n) (G x - x) := fun n => by
    by_cases hn : 0 < n
    · obtain ⟨G, hG⟩ := exists_glue D (hcop (habk n hn).2.1 (habk n hn).2.2) (s (k n))
      exact ⟨G, fun _ => hG⟩
    · exact ⟨0, fun h => absurd h hn⟩
  choose G hG using hex
  have hA : ∀ n, 0 < n → ∀ d j, d ∣ n → d ∣ M ^ (j + 1) → ∀ x, D.ModN d (G n x - s j x) := by
    intro n hn d j hd hdj x
    obtain ⟨h1, h2, h3⟩ := habk n hn
    have hda : d ∣ a n := (hcop hdj h3).dvd_of_dvd_mul_right (h1 ▸ hd)
    exact modN_trans D (modN_of_dvd_modulus D hda ((hG n hn).1 x)) (hs2 d _ _ (hda.trans h2) hdj x)
  have hB : ∀ n, 0 < n → ∀ d, d ∣ n → Nat.Coprime d M → ∀ x, D.ModN d (G n x - x) := by
    intro n hn d hd hdM x
    obtain ⟨h1, h2, h3⟩ := habk n hn
    have hdb : d ∣ b n := (hcop h2 hdM).symm.dvd_of_dvd_mul_left (h1 ▸ hd)
    exact modN_of_dvd_modulus D hdb ((hG n hn).2 x)
  have hsim : ∀ n, 0 < n → IsSimMod D n (G n) 1 := by
    intro n hn
    obtain ⟨h1, h2, h3⟩ := habk n hn
    refine ⟨isCoprime_one_left, fun x y => ?_⟩
    have hn' : (n : ℤ) = a n * b n := by exact_mod_cast h1
    rw [hn']
    refine (Nat.isCoprime_iff_coprime.2 (hcop h2 h3)).mul_dvd ?_ ?_
    · have e1 := dvd_form_sub ((hG n hn).1 x) ((hG n hn).1 y)
      have e2 := ((hs1 (k n)).of_dvd D h2).2 x y
      have := dvd_add e1 e2
      rwa [sub_add_sub_cancel] at this
    · rw [_root_.one_mul]
      exact dvd_form_sub ((hG n hn).2 x) ((hG n hn).2 y)
  refine ⟨⟨G, fun _ => 1, fun n m hn hm x => ?_, fun n hn => SimLift.exists_inv D hn (hsim n hn),
    fun n hn => (hsim n hn).2⟩, fun _ => rfl, fun x => ?_, fun N hN hNM x => hB N hN N dvd_rfl hNM x⟩
  · obtain ⟨h1, h2, h3⟩ := habk n hn
    have hnm := Nat.mul_pos hn hm
    have ha : a n ∣ n := Dvd.intro _ h1.symm
    have hb : b n ∣ n := Dvd.intro_left _ h1.symm
    have e1 := modN_add (hA _ hnm _ _ (ha.mul_right m) h2 x) (modN_neg ((hG n hn).1 x))
    have e2 := modN_add (hB _ hnm _ (hb.mul_right m) h3 x) (modN_neg ((hG n hn).2 x))
    rw [neg_sub, sub_add_sub_cancel] at e1 e2
    have := modN_mul_of_coprime D (hcop h2 h3) e1 e2
    rwa [← h1] at this
  · rw [← hs0]
    exact hA M hM M 0 dvd_rfl (by simp) x
end GlobalTheory.LevelIsometry
