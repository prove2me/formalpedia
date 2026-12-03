-- Prove2me | solution 1 for Formalism.MainNotions.N.lifting_condition_of_crystalline_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:21:48.765833+00:00
-- url     : https://prove2.me/submissions/5afae7d8-dce5-4697-bdf4-eaed2349be1a

import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_6e.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_LiftingConditionOfCrystallineLift
import Theorems.hex_a7.hex_6f.Thm_Formalism_MainNotions_N_LiftF_mono
import Theorems.hex_e8.hex_e4.Thm_Formalism_MainNotions_N_caseA_of_unram
import Theorems.hex_56.hex_93.Thm_Formalism_MainNotions_N_Hmax_const_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c7.hex_1a.Thm_Formalism_MainNotions_N_Br_PD_p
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.WeaklyAdmissibleFiltrations
open NumberField IsDedekindDomain
namespace Formalism.MainNotions.N
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (i : D.nd.Loc)
    (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (dc : Formalism.MainNotions.TruncatedSeriesCountingIdentities.Decl D i)
    (e' : HeightOneSpectrum (𝓞 D.host.E) → ℕ) (M h : ℕ) (CA CB CK : ℝ) (hCA : 0 ≤ CA)
    (h54 : Formalism.MainNotions.LiftingTheory.LiftTheoremAllCases D HW F CA CB CK) (hl : D.nd.l i ≠ 2)
    (hur : ∀ w (hw : w ∈ placesOver D.host.E (D.nd.l i)), w ∈ dc.col →
      (D.nbr i w hw).Kw.1 ≤ MaximalUnramifiedExtension (D.nd.l i))
    (hwin : ∀ w (hw : w ∈ placesOver D.host.E (D.nd.l i)), w ∈ dc.col →
      ∀ C : Formalism.MainNotions.TruncatedSeriesCountingIdentities.CoefExt D i w hw, C.IsGood → LiftWin D i r w hw C M h)
    (he : ∀ w ∈ dc.col, CA * (1 + ((M + h : ℕ) : ℝ) / (D.nd.l i : ℝ) +
      (1 + Real.logb (D.nd.l i) (((M + h : ℕ) : ℝ) + 1))) ≤ (e' w : ℝ)) :
    Formalism.MainNotions.TruncatedSeriesCountingIdentities.LiftExponentAtPlaces (D := D) i r dc e' := by
  intro w hw hcol C hC

  have hgood : Good (D.nbr i w hw).Kw 1 C.LL := by
    refine ⟨le_rfl, fun h2 => absurd h2 hl, ?_, ?_⟩
    · unfold Formalism.BasicNotions.Loc.Ks Formalism.BasicNotions.Loc.K0
      exact le_sup_of_le_left (le_inf le_rfl (hur w hw hcol))
    · intro τ x
      obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_of_splits' τ (fun (y : Om (D.nd.l i)) =>
        ⟨(Algebra.IsIntegral.isIntegral (R := ℚ_[D.nd.l i]) (A := Om (D.nd.l i)) y).tower_top,
          by first | exact IsAlgClosed.splits _ | exact IsAlgClosed.splits_codomain' _ | exact IsAlgClosed.splits_of_splits _ | simp⟩)
      have e : φ x = τ x := by
        rw [← hφ]
        rfl
      rw [← e]
      have hle : Ks (D.nbr i w hw).Kw 1 ≤ C.LL.1.comap φ := by
        unfold Formalism.BasicNotions.Loc.Ks Formalism.BasicNotions.Loc.K0
        refine sup_le ?_ ?_
        · intro y hy
          show φ y ∈ C.LL.1
          exact C.le ((D.nbr i w hw).LL_split (φ.comp (D.nbr i w hw).Kw.1.val)
            ⟨y, (IntermediateField.mem_inf.mp hy).1⟩)
        · rw [IntermediateField.adjoin_le_iff]
          intro y hy
          show φ y ∈ C.LL.1
          apply hC
          have hy1 : y ^ D.nd.l i = 1 := by simpa using hy
          obtain ⟨c, hc⟩ := Nat.dvd_lcm_left (D.nd.l i) D.host.condN
          rw [← map_pow, hc, pow_mul, hy1, one_pow, map_one]
      exact hle x.2
  have hA : Formalism.MainNotions.LiftingTheory.CaseA ((HW (D.nd.l i)).W (D.nbr i w hw).Kw 1 C.LL hgood) :=
    caseA_of_unram (D.loc (D.nd.l i)) (HW (D.nd.l i)) hgood (hur w hw hcol) hl
  unfold LiftAt
  intro V1 _ _ _ _ _ _ _ _ _ _ _ ρ1 L1 hc1 hs1 V2 _ _ _ _ _ _ _ _ _ _ _ ρ2 L2 hc2 hs2 Fm hFm
  let T1 : LocLat (Br.G D.nbr i w hw) ℚ_[D.nd.l i] ↥C.LL.1 ↥(OL C.LL) := ⟨V1, ρ1, hc1, L1⟩
  let T2 : LocLat (Br.G D.nbr i w hw) ℚ_[D.nd.l i] ↥C.LL.1 ↥(OL C.LL) := ⟨V2, ρ2, hc2, L2⟩
  have hw1 := hwin w hw hcol C hC T1 hs1
  have hw2 := hwin w hw hcol C hC T2 hs2
  have hJ : Formalism.MainNotions.LiftingTheory.JumpsLet ((HW (D.nd.l i)).W (D.nbr i w hw).Kw 1 C.LL hgood) T1 (fun _ => M) (fun _ => h) :=
    fun _ τ _ => hw1.2 τ
  have hSur : Formalism.MainNotions.LiftingTheory.Sur ((HW (D.nd.l i)).W (D.nbr i w hw).Kw 1 C.LL hgood) (T₁ := T1) (T₂ := T2) Fm :=
    ⟨hw1.1, hw2.1, hFm⟩

  have hlift := h54.1 (D.nd.l i) (D.nbr i w hw).Kw 1 C.LL hgood hA T1 T2 Fm (fun _ => M) (fun _ => h) hSur hJ
  have hbound := (h54.2.2.2.1 (D.nd.l i) (D.nbr i w hw).Kw 1 C.LL hgood T1 (fun _ => M) (fun _ => h) hw1.1 hJ).1 hA
  rw [(D.loc (D.nd.l i)).PD_p] at hbound
  have hH := Hmax_const_le (Module.finrank ℚ_[D.nd.l i] ↥(K0 (D.nbr i w hw).Kw)) M h
  have hl1 : (1 : ℝ) < D.nd.l i := by exact_mod_cast (D.nd.lPrime i).out.one_lt
  have hHr : (Formalism.MainNotions.LiftingTheory.Hmax (Module.finrank ℚ_[D.nd.l i] ↥(K0 (D.nbr i w hw).Kw)) (fun _ => M) (fun _ => h) : ℝ) ≤
      ((M + h : ℕ) : ℝ) := by exact_mod_cast hH
  have hlog : Real.logb (D.nd.l i)
      ((Formalism.MainNotions.LiftingTheory.Hmax (Module.finrank ℚ_[D.nd.l i] ↥(K0 (D.nbr i w hw).Kw)) (fun _ => M) (fun _ => h) : ℝ) + 1) ≤
      Real.logb (D.nd.l i) (((M + h : ℕ) : ℝ) + 1) :=
    Real.logb_le_logb_of_le hl1 (by positivity) (by linarith)
  have hdiv : (Formalism.MainNotions.LiftingTheory.Hmax (Module.finrank ℚ_[D.nd.l i] ↥(K0 (D.nbr i w hw).Kw)) (fun _ => M) (fun _ => h) : ℝ) /
      (D.nd.l i : ℝ) ≤ ((M + h : ℕ) : ℝ) / (D.nd.l i : ℝ) := by
    gcongr
  have hmono := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (le_refl (1 : ℝ)) hdiv) (add_le_add (le_refl (1 : ℝ)) hlog)) hCA
  have hle : Formalism.MainNotions.LiftingTheory.ePA (D.nd.l i)
      (Formalism.MainNotions.LiftingTheory.Mmax (Module.finrank ℚ_[D.nd.l i] ↥(K0 (D.nbr i w hw).Kw)) (fun _ => M))
      (Formalism.MainNotions.LiftingTheory.Hmax (Module.finrank ℚ_[D.nd.l i] ↥(K0 (D.nbr i w hw).Kw)) (fun _ => M) (fun _ => h))
      (Formalism.MainNotions.LiftingTheory.jumpSet ((HW (D.nd.l i)).W (D.nbr i w hw).Kw 1 C.LL hgood) T1
        (Formalism.MainNotions.LiftingTheory.Mmax (Module.finrank ℚ_[D.nd.l i] ↥(K0 (D.nbr i w hw).Kw)) (fun _ => M))
        (Formalism.MainNotions.LiftingTheory.Mmax (Module.finrank ℚ_[D.nd.l i] ↥(K0 (D.nbr i w hw).Kw)) (fun _ => h))) ≤ e' w := by
    exact_mod_cast hbound.trans (hmono.trans (he w hcol))
  rw [(D.loc (D.nd.l i)).PD_p] at hlift
  exact LiftF_mono _ _ hle hlift
end Formalism.MainNotions.N
