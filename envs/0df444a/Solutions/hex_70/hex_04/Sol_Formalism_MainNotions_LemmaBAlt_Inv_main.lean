-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.Inv_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:07:51.192793+00:00
-- url     : https://prove2.me/submissions/d06e06a8-0f52-4b22-94e6-a6ab03fb1601

import Definitions.hex_0e.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColumnKernelComponentsIntegral
import Definitions.hex_a6.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColStepFactor
import Theorems.hex_1b.hex_ce.Thm_Formalism_MainNotions_LemmaBAlt_oS_zero
import Theorems.hex_ab.hex_e8.Thm_Formalism_MainNotions_LemmaBAlt_oS_succ
import Theorems.hex_4f.hex_b6.Thm_Formalism_MainNotions_LemmaBAlt_oS_pow
import Theorems.hex_d9.hex_15.Thm_Formalism_MainNotions_LemmaBAlt_SgW_supported
import Theorems.hex_cf.hex_d3.Thm_Formalism_MainNotions_LemmaBAlt_colStep_factor
import Theorems.hex_0c.hex_4b.Thm_Formalism_MainNotions_LemmaBAlt_piR_ker
import Theorems.hex_9e.hex_67.Thm_Formalism_MainNotions_LemmaBAlt_piR_w
import Theorems.hex_71.hex_c8.Thm_Formalism_MainNotions_LemmaBAlt_piS_frob
import Theorems.hex_52.hex_26.Thm_Formalism_MainNotions_LemmaBAlt_yO_cond
import Theorems.hex_9f.hex_28.Thm_Formalism_MainNotions_LemmaBAlt_yO_ncond
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_ca.hex_06.Thm_Formalism_MainNotions_LemmaBAlt_ZZ_pow
import Theorems.hex_37.hex_5a.Thm_Formalism_MainNotions_LemmaBAlt_ZZ_unused
import Theorems.hex_2d.hex_4e.Thm_Formalism_MainNotions_LemmaBAlt_ZZ_used
import Theorems.hex_c5.hex_98.Thm_Formalism_MainNotions_LemmaBAlt_ZZ_zero
import Theorems.hex_16.hex_ba.Thm_Formalism_MainNotions_LemmaBAlt_colStep_map
import Theorems.hex_a1.hex_69.Thm_Formalism_MainNotions_LemmaBAlt_colStep_smul
import Theorems.hex_2c.hex_cd.Thm_Formalism_MainNotions_LemmaBAlt_costly_used
import Theorems.hex_d0.hex_41.Thm_Formalism_MainNotions_LemmaBAlt_extOne_map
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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable (p : ℕ) [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {N r K : ℕ}
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution [CharP (FF O) p] (S : UniformizedDVR p O) (LL : LiftLetters (Fin N))
    (mu : Fin (N + 1) → Fin (r + K) → ℤ) (c : ℤ) (hmono : Monotone LL.pos)
    (hposc : ∀ i j : Fin N, i < j → IsUsed mu c i → IsCostly mu c j → LL.pos i < LL.pos j)
    (HV : SgVanish LL mu c) (j : ℕ) (hj : j ≤ N) :
    ∀ s : ℤ, (∀ i : Fin N, i.val < j → IsUsed mu c i → LL.pos i ≤ s) → ∀ J, ∃ Y : MvPolynomial (Fin N × Fin (r + K)) O,
      ZZ p (yO S.w LL) LL.pos mu c j s J = C S.w ^ oS p LL.pos mu c j s * Y ∧
      MvPolynomial.map (IsLocalRing.residue O) Y = piS p O LL.pos s (SgW ℤ LL mu c j J) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  induction j with
  | zero =>
    intro s _ J
    refine ⟨extOne J, by rw [ZZ_zero, oS_zero]; simp, ?_⟩
    simp only [SgW]
    rw [extOne_map, extOne_map]
  | succ j ih =>
    intro s hs J
    have h : j < N := hj
    have ih' := ih (by omega)
    by_cases hu : colH (mu ⟨j, by omega⟩) c = colH (mu ⟨j + 1, by omega⟩) c
    · have hnc : ¬ IsCostly mu c ⟨j, h⟩ := fun hc => costly_used mu c _ hc hu
      obtain ⟨Y, h1, h2⟩ := ih' s (fun i hi => hs i (by omega)) J
      refine ⟨Y, ?_, ?_⟩
      · rw [ZZ_unused p _ _ mu c s j h hu, oS_succ p _ mu c s j h, if_neg hnc, add_zero]; exact h1
      · rw [h2]; simp only [SgW, dif_pos h]
        congr 1
        unfold colStep; rw [hu]; simp
    · set s0 := LL.pos ⟨j, h⟩ with hs0
      have hs0s : s0 ≤ s := hs ⟨j, h⟩ (by simp) hu
      have hprev : ∀ i : Fin N, i.val < j → IsUsed mu c i → LL.pos i ≤ s0 := fun i hi _ =>
        hmono (show i ≤ ⟨j, h⟩ from Fin.le_def.mpr (by simp; omega))

      have stepA : ∀ J, ∃ Y : MvPolynomial (Fin N × Fin (r + K)) O,
          colStep c (colH (mu ⟨j, by omega⟩) c) (colH (mu ⟨j + 1, by omega⟩) c) (yO S.w LL ⟨j, h⟩)
            (ZZ p (yO S.w LL) LL.pos mu c j s0) J = C S.w ^ oS p LL.pos mu c (j + 1) s0 * Y ∧
          MvPolynomial.map (IsLocalRing.residue O) Y = piS p O LL.pos s0 (SgW ℤ LL mu c (j + 1) J) := by
        intro J
        have eS : piS p O LL.pos s0 (SgW ℤ LL mu c (j + 1) J) =
            colStep c (colH (mu ⟨j, by omega⟩) c) (colH (mu ⟨j + 1, by omega⟩) c)
              (fun b => piS p O LL.pos s0 (nomL ℤ LL mu c ⟨j, h⟩ b))
              (fun J => piS p O LL.pos s0 (SgW ℤ LL mu c j J)) J := by
          simp only [SgW, dif_pos h, colStep_map]
        have eX : ∀ b : Fin (r + K), piS p O LL.pos s0 (X (⟨j, h⟩, b)) = X (⟨j, h⟩, b) := by
          intro b; simp [piS, hs0]
        rw [eS]
        by_cases hc : IsCostly mu c ⟨j, h⟩
        ·
          have hs1 : ∀ i : Fin N, i.val < j → IsUsed mu c i → LL.pos i ≤ s0 - 1 := fun i hi hui => by
            have := hposc i ⟨j, h⟩ (Fin.lt_def.mpr (by simpa using hi)) hui hc
            omega
          choose Y1 hY1 hY2 using ih' (s0 - 1) hs1
          have e1 : (s0 - (s0 - 1)).toNat = 1 := by omega
          have eZ : ZZ p (yO S.w LL) LL.pos mu c j s0 =
              fun J => C S.w ^ oS p LL.pos mu c j s0 * (Y1 J) ^ p := by
            rw [ZZ_pow p hp0 _ _ mu c j (by omega) (s0 - 1) s0 (by omega) hs1,
              oS_pow p _ mu c j (s0 - 1) s0 (by omega) hs1, e1, pow_one]
            funext J; simp only [powC]; rw [hY1, mul_pow, ← pow_mul]
          have eV : ∀ J, MvPolynomial.map (IsLocalRing.residue O) ((Y1 J) ^ p) =
              piS p O LL.pos s0 (SgW ℤ LL mu c j J) := by
            intro J
            rw [map_pow, hY2, ← piS_frob p LL.pos (s0 - 1) s0 (by omega) _ (fun v hv => hs1 v.1 hv.1 hv.2) _
              (SgW_supported LL mu c j J), e1, pow_one]
          have pair : ∀ m J', (condUS LL ⟨j, h⟩ m ∨ SgW ℤ LL mu c j J' = 0) →
              ∃ u, yO S.w LL ⟨j, h⟩ m * (Y1 J') ^ p = C S.w * u ∧
                MvPolynomial.map (IsLocalRing.residue O) u =
                  piS p O LL.pos s0 (nomL ℤ LL mu c ⟨j, h⟩ m) * piS p O LL.pos s0 (SgW ℤ LL mu c j J') := by
            intro m J' hm
            by_cases hcm : condUS LL ⟨j, h⟩ m
            · refine ⟨X (⟨j, h⟩, m) * (Y1 J') ^ p, by rw [yO_cond _ _ _ _ hcm]; ring, ?_⟩
              rw [map_mul, eV, map_X]
              have : nomL ℤ LL mu c ⟨j, h⟩ m = X (⟨j, h⟩, m) := by
                unfold nomL; rw [if_pos (iff_of_true hcm hc)]
              rw [this, eX]
            · have hz : SgW ℤ LL mu c j J' = 0 := hm.resolve_left hcm
              obtain ⟨T, hT⟩ := piR_ker p S (Y1 J') (by rw [hY2, hz, map_zero])
              have hp1 : p - 1 ≠ 0 := by have := (Fact.out : p.Prime).two_le; omega
              refine ⟨X (⟨j, h⟩, m) * (C S.w ^ (p - 1) * T ^ p), ?_, ?_⟩
              · rw [yO_ncond _ _ _ _ hcm, hT, mul_pow]
                have e : (C S.w : MvPolynomial (Fin N × Fin (r + K)) O) ^ p = C S.w ^ (p - 1) * C S.w := by
                  rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).one_le]
                rw [e]; ring
              · rw [map_mul, map_mul, map_pow, piR_w p S, zero_pow hp1, hz, map_zero]; simp
          obtain ⟨Y, hYa, hYb⟩ := colStep_factor (C S.w) (MvPolynomial.map (IsLocalRing.residue O)) c _ _ hu
            (yO S.w LL ⟨j, h⟩) (fun J => (Y1 J) ^ p) (fun b => piS p O LL.pos s0 (nomL ℤ LL mu c ⟨j, h⟩ b))
            (fun J => piS p O LL.pos s0 (SgW ℤ LL mu c j J))
            (fun m J => ⟨fun hw hmJ => pair m _ (by
                by_cases hcm : condUS LL ⟨j, h⟩ m
                · exact Or.inl hcm
                · exact Or.inr ((HV j h hc m hcm J).1 hw hmJ)),
              fun hw hmJ => pair m _ (by
                by_cases hcm : condUS LL ⟨j, h⟩ m
                · exact Or.inl hcm
                · exact Or.inr ((HV j h hc m hcm J).2 hw hmJ))⟩) J
          refine ⟨Y, ?_, hYb⟩
          rw [eZ, colStep_smul, hYa, oS_succ p _ mu c s0 j h, if_pos hc, ← hs0]
          simp only [sub_self, Int.toNat_zero, pow_zero]
          ring
        ·
          choose Y hY1 hY2 using ih' s0 hprev
          have eZ : ZZ p (yO S.w LL) LL.pos mu c j s0 = fun J => C S.w ^ oS p LL.pos mu c j s0 * Y J :=
            funext hY1
          refine ⟨colStep c (colH (mu ⟨j, by omega⟩) c) (colH (mu ⟨j + 1, by omega⟩) c) (yO S.w LL ⟨j, h⟩) Y J, ?_, ?_⟩
          · rw [eZ, colStep_smul, oS_succ p _ mu c s0 j h, if_neg hc, add_zero]
          · rw [colStep_map]
            congr 1
            · funext b
              by_cases hcm : condUS LL ⟨j, h⟩ b
              · rw [yO_cond _ _ _ _ hcm, map_mul, piR_w p S, zero_mul]
                have : nomL ℤ LL mu c ⟨j, h⟩ b = 0 := by
                  unfold nomL; rw [if_neg (fun e => hc (e.mp hcm))]
                rw [this, map_zero]
              · rw [yO_ncond _ _ _ _ hcm, map_X]
                have : nomL ℤ LL mu c ⟨j, h⟩ b = X (⟨j, h⟩, b) := by
                  unfold nomL; rw [if_pos (iff_of_false hcm hc)]
                rw [this, eX]
            · funext J'; exact hY2 J'

      obtain ⟨Y, hYa, hYb⟩ := stepA J
      refine ⟨Y ^ (p ^ (s - s0).toNat), ?_, ?_⟩
      · rw [ZZ_used p _ _ mu c s j h hu]
        simp only [powC]
        rw [← hs0, hYa, mul_pow, ← pow_mul, oS_pow p _ mu c (j + 1) s0 s hs0s]
        intro i hi hui
        exact hmono (show i ≤ ⟨j, h⟩ from Fin.le_def.mpr (by simp; omega))
      · rw [map_pow, hYb]
        exact piS_frob p LL.pos s0 s hs0s _
          (fun v hv => hmono (show v.1 ≤ ⟨j, h⟩ from Fin.le_def.mpr (by have := hv.1; simp; omega))) _
          (SgW_supported LL mu c (j + 1) J)
end Formalism.MainNotions.LemmaBAlt
