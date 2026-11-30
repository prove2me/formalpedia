-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.eA_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:04:05.623138+00:00
-- url     : https://prove2.me/submissions/5b903a16-b280-4e76-8e03-791aa4580dbf

import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_2f.hex_2f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcIffLocalOfAdmissible
import Definitions.hex_1b.hex_7f.Def_Formalism_TruncatedSeriesCounting_EtaDeterminantPolynomialIdentities
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_8d.hex_43.Def_Formalism_DistinguishedUnitIdeals_DescentLemmasAllHold
import Definitions.hex_e5.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_BoundedNumeratorPowerSummability
import Theorems.hex_45.hex_ea.Thm_Formalism_MainNotions_WachCoordinates_gPar_A
import Theorems.hex_72.hex_4b.Thm_Formalism_MainNotions_WachCoordinates_tyA_thick
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_e5.hex_69.Thm_Formalism_MainNotions_LocalTheoryWindows_tyA_thick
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
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates
namespace Formalism.MainNotions.WachCoordinates
theorem _root_.solution (C₁ : ℝ) (hC₁ : 0 ≤ C₁) (hE : ThmEBound C₁) (l : ℕ) (hlp : l.Prime) (hl : 11 ≤ l)
    (n : ℕ) [NeZero n] (j b w S η : ℕ) (typ : ZMod n → Bool) (sz : ZMod n → ℕ)
    (cuts : Finset (ZMod n)) (arcLen : ZMod n → ℕ) (H₁ H₂ : ZMod n → ℕ)
    (hg : gPar (w + S + η) S η ≤ hA b w S η sz)
    (hcuts : CutsOK n j (tyA b η typ sz) cuts arcLen) (hell : ellMax cuts arcLen ≤ 3 * j + 1)
    (hH : ∀ i, H₁ i ≤ 2 * hA b w S η sz ∧ H₂ i ≤ 2 * hA b w S η sz)
    (hHG : ∀ i, ¬ Thick b η sz i → H₁ i ≤ 2 * (w + S + η) ∧ H₂ i ≤ 2 * (w + S + η)) :
    (ePar l n j (gPar (w + S + η) S η) (hA b w S η sz) H₁ H₂ cuts arcLen : ℝ) ≤
      4 * C₁ * ((hCor b w S η sz : ℝ) / ((l : ℝ) - 1) ^ (j + 1) +
        (((w + S + η : ℕ) : ℝ) + 1) * ((j : ℝ) + 1) + Real.logb l (hCor b w S η sz : ℝ)) := by
  have h0 := hE l hlp (by omega) n j (w + S + η) S η (hA b w S η sz) (tyA b η typ sz) cuts arcLen
    H₁ H₂ hcuts hg hH
    (fun c hc k hk1 hkj => hHG _ (fun ht => by
      have h1 := hcuts.2.2.2.2 c hc k hk1 hkj
      have h2 := (tyA_thick b η typ sz (c + (k : ZMod n))).2 ht
      rw [h1] at h2
      simp [LT.thick] at h2))
  refine le_trans h0 ?_
  have hl' : (11 : ℝ) ≤ l := by exact_mod_cast hl
  have hgle : ((gPar (w + S + η) S η : ℕ) : ℝ) ≤ ((w + S + η : ℕ) : ℝ) + 1 := by
    have : gPar (w + S + η) S η ≤ w + S + η + 1 := by rw [gPar_A]; omega
    exact_mod_cast this
  have hellR : ((ellMax cuts arcLen : ℕ) : ℝ) ≤ 3 * ((j : ℝ) + 1) := by
    have : ellMax cuts arcLen ≤ 3 * (j + 1) := by omega
    exact_mod_cast this
  have hprod : ((gPar (w + S + η) S η : ℕ) : ℝ) * ((ellMax cuts arcLen : ℕ) : ℝ) ≤
      3 * ((((w + S + η : ℕ) : ℝ) + 1) * ((j : ℝ) + 1)) := by
    calc ((gPar (w + S + η) S η : ℕ) : ℝ) * ((ellMax cuts arcLen : ℕ) : ℝ)
        ≤ (((w + S + η : ℕ) : ℝ) + 1) * (3 * ((j : ℝ) + 1)) :=
          mul_le_mul hgle hellR (by positivity) (by positivity)
      _ = 3 * ((((w + S + η : ℕ) : ℝ) + 1) * ((j : ℝ) + 1)) := by ring
  have hone : (1 : ℝ) ≤ (((w + S + η : ℕ) : ℝ) + 1) * ((j : ℝ) + 1) := by
    have h1 : (0 : ℝ) ≤ ((w + S + η : ℕ) : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ (j : ℝ) := by positivity
    nlinarith
  have hX1 : (1 : ℝ) ≤ ((l : ℝ) - 1) ^ (j + 1) := one_le_pow₀ (by linarith)
  have hAdef : hA b w S η sz = max (hCor b w S η sz) 1 := rfl
  rw [hAdef]
  generalize hCor b w S η sz = hc
  generalize ((l : ℝ) - 1) ^ (j + 1) = X at hX1 ⊢
  have hlog : Real.logb l ((max hc 1 : ℕ) : ℝ) = Real.logb l (hc : ℝ) := by
    rcases Nat.eq_zero_or_pos hc with h | h
    · rw [h]; simp
    · rw [max_eq_left h]
  have hlog0 : 0 ≤ Real.logb l (hc : ℝ) := by
    rcases Nat.eq_zero_or_pos hc with h | h
    · rw [h]; simp
    · apply Real.logb_nonneg (by linarith)
      exact_mod_cast h
  have hAle : ((max hc 1 : ℕ) : ℝ) ≤ (hc : ℝ) + 1 := by
    have : max hc 1 ≤ hc + 1 := by omega
    exact_mod_cast this
  have hdiv : ((max hc 1 : ℕ) : ℝ) / X ≤ (hc : ℝ) / X + 1 := by
    calc ((max hc 1 : ℕ) : ℝ) / X ≤ ((hc : ℝ) + 1) / X :=
          div_le_div_of_nonneg_right hAle (by linarith)
      _ = (hc : ℝ) / X + 1 / X := add_div _ _ _
      _ ≤ (hc : ℝ) / X + 1 := by
          have : 1 / X ≤ 1 := by rw [div_le_one (by linarith)]; exact hX1
          linarith
  have hq : 0 ≤ (hc : ℝ) / X := div_nonneg (by positivity) (by linarith)
  rw [hlog]
  have hsum : ((max hc 1 : ℕ) : ℝ) / X +
      ((gPar (w + S + η) S η : ℕ) : ℝ) * ((ellMax cuts arcLen : ℕ) : ℝ) + Real.logb l (hc : ℝ) ≤
      4 * ((hc : ℝ) / X + (((w + S + η : ℕ) : ℝ) + 1) * ((j : ℝ) + 1) + Real.logb l (hc : ℝ)) := by
    linarith
  calc C₁ * (((max hc 1 : ℕ) : ℝ) / X +
        ((gPar (w + S + η) S η : ℕ) : ℝ) * ((ellMax cuts arcLen : ℕ) : ℝ) + Real.logb l (hc : ℝ))
      ≤ C₁ * (4 * ((hc : ℝ) / X + (((w + S + η : ℕ) : ℝ) + 1) * ((j : ℝ) + 1) +
          Real.logb l (hc : ℝ))) := mul_le_mul_of_nonneg_left hsum hC₁
    _ = 4 * C₁ * ((hc : ℝ) / X + (((w + S + η : ℕ) : ℝ) + 1) * ((j : ℝ) + 1) +
          Real.logb l (hc : ℝ)) := by ring
end Formalism.MainNotions.WachCoordinates
