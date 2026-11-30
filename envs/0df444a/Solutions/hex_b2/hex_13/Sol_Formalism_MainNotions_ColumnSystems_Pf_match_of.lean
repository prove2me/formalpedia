-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.match_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:58:24.288381+00:00
-- url     : https://prove2.me/submissions/d520bd01-54f0-480b-b933-8102ad0f525a

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_3d.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FirstCoefficientFacts
import Definitions.hex_29.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_LeAndHalfLeProdOneSubExpNegOfBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountUp
import Definitions.hex_1f.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountLow
import Theorems.hex_57.hex_c3.Thm_Formalism_MainNotions_ColumnSystems_Pf_cl_prod_le
import Theorems.hex_94.hex_e8.Thm_Formalism_MainNotions_ColumnSystems_Pf_cl_Fs_nonneg
import Theorems.hex_38.hex_e7.Thm_Formalism_MainNotions_ColumnSystems_Pf_cl_Fs_finite
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_36.hex_9f.Thm_Formalism_MainNotions_ColumnSystems_Pf_chainCount_eq
import Theorems.hex_78.hex_b2.Thm_Formalism_MainNotions_ColumnSystems_Pf_prod_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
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


section
noncomputable section
namespace Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Finset
section Data
variable {s r : ℕ} (mu : Fin (2 * s + 1 + 1) → Fin (r + 1) → ℤ) (lam : Fin r → ℤ)
end Data
private theorem antitone_of_succ_le' {r : ℕ} (f : Fin r → ℤ) (h : ∀ i j : Fin r, i.val + 1 = j.val → f j ≤ f i) :
    ∀ i j : Fin r, i ≤ j → f j ≤ f i := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  simp only [Fin.mk_le_mk] at hij
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact le_rfl
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with hlt | hge
    · exact le_trans (h ⟨j, by omega⟩ ⟨j + 1, hj⟩ rfl) (ih (by omega) (by omega))
    · have : i = j + 1 := by omega
      subst this; exact le_rfl
private theorem wdim_pos_of_antitone {r : ℕ} (lam : Fin r → ℤ) (h : ∀ i j : Fin r, i ≤ j → lam j ≤ lam i) :
    0 < wdim lam := by
  unfold wdim
  apply Finset.prod_pos; intro i _
  apply Finset.prod_pos; intro j _
  split_ifs with hij
  · have hl : (lam j : ℚ) ≤ (lam i : ℚ) := by exact_mod_cast h i j hij.le
    have hij' : ((i : ℕ) : ℚ) < ((j : ℕ) : ℚ) := by exact_mod_cast (show (i : ℕ) < (j : ℕ) from hij)
    apply div_pos <;> linarith
  · exact one_pos
private theorem antitone_lam_of_inter {r : ℕ} {mu : Fin (r + 1) → ℤ} {lam : Fin r → ℤ} (h : Inter mu lam) :
    ∀ i j : Fin r, i ≤ j → lam j ≤ lam i :=
  antitone_of_succ_le' lam (fun i j hij => by
    have e : j.castSucc = i.succ := Fin.ext (by simp only [Fin.coe_castSucc, Fin.val_succ]; omega)
    have h1 := (h j).2
    rw [e] at h1
    exact le_trans h1 (h i).1)
end Formalism.MainNotions.ColumnSystems.Pf
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Finset
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {C0 CYb Cde Ck CD Cb CE1 CE2 Cc : ℝ} (hCD : ChainDimAt)
    (hMU : MatchUpAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc) (hML : MatchLowAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc) :
    MatchAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc := by
  classical
  intro X _ hD hI hc j m hm hmA rz ry hdig
  obtain ⟨Ψ, hinj, hΨ⟩ := hML X hD hI hc j m hm hmA rz ry hdig
  have hfin := cl_Fs_finite hCD hMU X hD hI hc j m hm rz ry hdig
  have e : (∑ᶠ z, Fs C0 CE1 CE2 X j m rz ry z) =
      ∑ᶠ b, ∑ᶠ x, ∑ᶠ ka, Fs C0 CE1 CE2 X j m rz ry (b, x, ka) := by
    rw [finsum_curry _ hfin]
    refine finsum_congr (fun b => ?_)
    exact finsum_curry _ (hfin.preimage (fun y1 _ y2 _ h => (Prod.mk.inj h).2))
  rw [chainCount_eq, ← e]
  have key := cl_prod_le (fun x : (Fin (2 * segS X.TT j + 1 + 1) → Fin (X.m + 1) → ℤ) × (Fin X.m → ℤ) =>
      IsPair (((X.seg C0 CE1 CE2 j).A0 X.p - (⌈m⌉₊ : ℤ)).toNat) (clA C0 CE1 CE2 X j rz ry)
          (clC C0 CE1 CE2 X j rz ry) x.1 x.2 ∧
        KeptPair X.p (X.La C0) (clA C0 CE1 CE2 X j rz ry) (clC C0 CE1 CE2 X j rz ry) x.1 x.2)
    (fun x => wdim x.2)
    (by
      intro a ha
      obtain ⟨⟨-, hint⟩, -⟩ := ha
      exact wdim_pos_of_antitone _ (antitone_lam_of_inter hint))
    ⌊X.La C0 * ((X.seg C0 CE1 CE2 j).bPlus : ℝ) / X.k⌋₊
    (fun jp => (sdXi X.m ((X.seg C0 CE1 CE2 j).bPlus - jp) : ℚ))
    (by intro n; unfold sdXi; exact_mod_cast Nat.choose_pos (by omega))
    (Fs C0 CE1 CE2 X j m rz ry) (cl_Fs_nonneg C0 CE1 CE2 X j m rz ry) hfin
    (fun t => Ψ (t.1.1, t.1.2, t.2))
    (by
      intro t ht t' ht' he
      have h1 := @hinj (t.1.1, t.1.2, t.2) ht (t'.1.1, t'.1.2, t'.2) ht' he
      have e1 := congrArg (fun z => z.1) h1
      have e2 := congrArg (fun z => z.2.1) h1
      have e3 := congrArg (fun z => z.2.2) h1
      simp only at e1 e2 e3
      exact Prod.ext (Prod.ext e1 e2) e3)
    (by
      intro t hp hj
      have hok : TgtOK C0 CE1 CE2 X j m rz ry (t.1.1, t.1.2, t.2) := by
        unfold TgtOK; exact ⟨hp, hj⟩
      obtain ⟨hs, hl, hjp⟩ := hΨ (t.1.1, t.1.2, t.2) hok
      unfold Fs
      rw [if_pos hs, hl, hjp])
  unfold keptPairSum
  convert key
end Formalism.MainNotions.ColumnSystems.Pf
