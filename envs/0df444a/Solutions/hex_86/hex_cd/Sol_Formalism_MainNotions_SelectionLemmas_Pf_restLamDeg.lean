-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.restLamDeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:38:03.323355+00:00
-- url     : https://prove2.me/submissions/ec24df52-aae6-4eec-a751-45d0b43c9698

import Definitions.hex_37.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_RestLamOf
import Definitions.hex_f7.hex_36.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DivMulSubLeDivSubDiv
import Definitions.hex_64.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DistAddTwoLeOfSameVec
import Definitions.hex_24.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscriminantNonzeroModUniformiser
import Definitions.hex_9f.hex_51.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_BfamAtWLetterEq
import Theorems.hex_85.hex_bc.Thm_Formalism_MainNotions_SelectionLemmas_Pf_lamd_eZ_per
import Theorems.hex_32.hex_6b.Thm_Formalism_MainNotions_SelectionLemmas_Pf_lamd_nz_per
import Theorems.hex_c5.hex_26.Thm_Formalism_MainNotions_SelectionLemmas_Pf_bfam_at_w_letter_eq
import Theorems.hex_18.hex_b3.Thm_Formalism_MainNotions_SelectionLemmas_Pf_lamd_Bw_pos
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_fc.hex_3c.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_comb_frame_top
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_33.hex_79.Thm_Formalism_MainNotions_SelectionLemmas_Pf_TE_fr_le
import Theorems.hex_6c.hex_49.Thm_Formalism_MainNotions_SelectionLemmas_Pf_TE_frp_mem
import Theorems.hex_72.hex_cb.Thm_Formalism_MainNotions_SelectionLemmas_Pf_fr_add_mul_period
import Theorems.hex_4d.hex_49.Thm_Formalism_MainNotions_SelectionLemmas_Pf_fr_zero_le
import Theorems.hex_99.hex_02.Thm_Formalism_MainNotions_SelectionLemmas_Pf_lam_eval
import Theorems.hex_4c.hex_78.Thm_Formalism_MainNotions_SelectionLemmas_Pf_lam_img_apply
import Theorems.hex_45.hex_c1.Thm_Formalism_MainNotions_SelectionLemmas_Pf_mem_letters_bounds
import Theorems.hex_11.hex_ac.Thm_Formalism_MainNotions_SelectionLemmas_Pf_restLamGeo
import Theorems.hex_c0.hex_a5.Thm_Formalism_MainNotions_SelectionLemmas_Pf_restLamTau
import Theorems.hex_b5.hex_8e.Thm_Formalism_MainNotions_SelectionLemmas_Pf_restPad
import Theorems.hex_be.hex_f7.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sum_Qc_per
import Theorems.hex_3c.hex_bd.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sum_eZ_val
import Theorems.hex_d8.hex_ec.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sum_late_mem
import Theorems.hex_ab.hex_ec.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sum_posOf_per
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
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution : RestLamDeg 1088 := by
  intro p n' r K _ _ _ X hX hLa hk la hla e he
  classical
  have hV := hX.valid
  have hr : 0 < r := NeZero.pos r
  have hG := restLamGeo 1088 p n' r K X hX hLa hk
  have hlaS : ∀ t, (∑ c, la t c ≤ X.a' p K t) ∧ ∀ j : ℤ, ∀ x ∈ X.toLate j, posOf n' x = t →
      (∀ c, la t c < X.Pz p K j x) ∧ (∑ c, la t c) % X.Pz p K j x = X.a' p K t % X.Pz p K j x := fun t =>
    (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hla t)).2
  refine ⟨?_, ?_⟩
  · intro j x hx hW c
    have := ((hlaS (posOf n' x)).2 j x (Finset.mem_filter.mpr ⟨hx, hW⟩) rfl).1 c
    simpa [Dat.lamL, Dat.Pz] using this
  · intro m hm t
    have hok : ∀ j v, m j v ≠ 0 → v ∈ okVars X.F K (j.val : ℤ) := fun j => (hm j).1
    have hdeg : ∀ j x, ∑ c, m j (x, c) = X.bfam p K la e (j.val : ℤ) x := fun j => (hm j).2.1
    have hsplit : ∑ c : Fin (r + K), (Dat.lamL K la + ∑ j, imgMon (X.lamG K j) (X.lamE p K j) (m j)) (t, c) =
        ∑ c, la t c + ∑ c : Fin (r + K), (∑ j, imgMon (X.lamG K j) (X.lamE p K j) (m j)) (t, c) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finsupp.add_apply]
      simp [Dat.lamL]
    rw [hsplit]
    by_cases ht : t ∈ X.F.TT
    · obtain ⟨j0, x0, hx0, rfl⟩ := hG.EX t ht
      rw [Finset.sum_congr rfl fun c _ => lam_eval X p K hG m hok j0 x0 hx0 c, ← Finset.mul_sum,
        Finset.sum_add_distrib, hdeg j0 x0, ← Finset.mul_sum]
      have hWs : ∑ c, segmentWeightExponent X K m (posOf n' x0) c =
          ∑ j : Fin X.F.J, ∑ x ∈ (X.F.letters (j.val : ℤ)).filter fun x => X.F.IsW (j.val : ℤ) x,
            if posOf n' x = posOf n' x0 then X.bfam p K la e (j.val : ℤ) x else 0 := by
        unfold segmentWeightExponent
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases h : posOf n' x = posOf n' x0
        · simp only [h, if_true]
          exact hdeg j x
        · simp only [h, if_false, Finset.sum_const_zero]
      rw [hWs]
      obtain ⟨hl1, hl2, hl3, hl4⟩ := sum_late_mem hx0
      obtain ⟨hs1, hs2⟩ := hlaS (posOf n' x0)
      obtain ⟨-, hs3⟩ := hs2 (j0.val : ℤ) x0 hx0 rfl
      have hPnz : X.Pz p K (j0.val : ℤ) x0 * X.nz p K la (j0.val : ℤ) x0 =
          X.a' p K (posOf n' x0) - ∑ c, la (posOf n' x0) c := by
        unfold Dat.nz
        exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hs3.symm))
      have hkey : X.bfam p K la e (j0.val : ℤ) x0 + X.Qc p K (j0.val : ℤ) *
          (∑ j : Fin X.F.J, ∑ x ∈ (X.F.letters (j.val : ℤ)).filter fun x => X.F.IsW (j.val : ℤ) x,
            if posOf n' x = posOf n' x0 then X.bfam p K la e (j.val : ℤ) x else 0) =
          X.nz p K la (j0.val : ℤ) x0 := by
        by_cases h0 : X.F.fr (j0.val : ℤ) 0 ≤ x0
        · obtain ⟨i0, hi0, rfl⟩ := comb_frame_top X.F hV (j0.val : ℤ) x0 hl4 h0 (r - 1) (by omega) hl3
          obtain ⟨j1, mm, hj1⟩ : ∃ (j1 : Fin X.F.J) (mm : ℤ),
              (j1.val : ℤ) - 1 = (j0.val : ℤ) + mm * (X.F.J : ℤ) := by
            have hj0 := j0.isLt
            by_cases h : j0.val + 1 < X.F.J
            · exact ⟨⟨j0.val + 1, h⟩, 0, by push_cast; ring⟩
            · refine ⟨⟨0, by omega⟩, -1, ?_⟩
              have hJ' : (X.F.J : ℤ) = (j0.val : ℤ) + 1 := by
                have : X.F.J = j0.val + 1 := by omega
                exact_mod_cast this
              push_cast
              rw [hJ']; ring
          have hx1eq : X.F.fr ((j1.val : ℤ) - 1) i0 = X.F.fr (j0.val : ℤ) i0 + mm * n' := by
            rw [hj1]; exact fr_add_mul_period hV (j0.val : ℤ) i0 mm
          have hx1l : X.F.fr ((j1.val : ℤ) - 1) i0 ∈ X.F.letters (j1.val : ℤ) := TE.frp_mem hV (j1.val : ℤ) i0 hi0
          have hx1W : X.F.IsW (j1.val : ℤ) (X.F.fr ((j1.val : ℤ) - 1) i0) :=
            TE.fr_le hV ((j1.val : ℤ) - 1) i0 (r - 1) (by omega) (by omega)
          have hx1p : posOf n' (X.F.fr ((j1.val : ℤ) - 1) i0) = posOf n' (X.F.fr (j0.val : ℤ) i0) := by
            rw [hx1eq, sum_posOf_per]
          have hval : X.bfam p K la e (j1.val : ℤ) (X.F.fr ((j1.val : ℤ) - 1) i0) =
              (X.nz p K la (j0.val : ℤ) (X.F.fr (j0.val : ℤ) i0) - e j0 ⟨i0, hi0⟩) / X.Qc p K (j0.val : ℤ) := by
            rw [bfam_at_w_letter_eq X p K hV la e (j1.val : ℤ) i0 hi0, hx1eq, hj1, lamd_nz_per X p K hV, lamd_eZ_per,
              sum_Qc_per X p K hV, sum_eZ_val]
          have hsum : (∑ j : Fin X.F.J, ∑ x ∈ (X.F.letters (j.val : ℤ)).filter fun x => X.F.IsW (j.val : ℤ) x,
              if posOf n' x = posOf n' (X.F.fr (j0.val : ℤ) i0) then X.bfam p K la e (j.val : ℤ) x else 0) =
              X.bfam p K la e (j1.val : ℤ) (X.F.fr ((j1.val : ℤ) - 1) i0) := by
            rw [Finset.sum_eq_single j1]
            · rw [Finset.sum_eq_single (X.F.fr ((j1.val : ℤ) - 1) i0)]
              · rw [if_pos hx1p]
              · intro x hx hne
                obtain ⟨hxl, hxW⟩ := Finset.mem_filter.mp hx
                rw [if_neg]
                intro h
                exact hne (hG.U2 j1 j1 x hxl hxW _ hx1l hx1W (h.trans hx1p.symm)).2
              · intro h
                exact absurd (Finset.mem_filter.mpr ⟨hx1l, hx1W⟩) h
            · intro j _ hne
              refine Finset.sum_eq_zero fun x hx => ?_
              obtain ⟨hxl, hxW⟩ := Finset.mem_filter.mp hx
              rw [if_neg]
              intro h
              exact hne (hG.U2 j j1 x hxl hxW _ hx1l hx1W (h.trans hx1p.symm)).1
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsum, hval, restLamTau p n' r K X hX la e j0 ⟨i0, hi0⟩]
          have hEE := (Finset.mem_filter.mp
            (Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp he j0) ⟨i0, hi0⟩)).2
          have hpad := (restPad p n' r K X hX hLa hk la hla e he (j1.val : ℤ)).1 _ hx1l hx1W
          have hBw := lamd_Bw_pos hX hLa hk (j1.val : ℤ) _ hx1l
          rw [hval] at hpad
          have hpos : 1 ≤ (X.nz p K la (j0.val : ℤ) (X.F.fr (j0.val : ℤ) i0) - e j0 ⟨i0, hi0⟩) /
              X.Qc p K (j0.val : ℤ) := by
            have : (1 : ℤ) ≤ (((X.nz p K la (j0.val : ℤ) (X.F.fr (j0.val : ℤ) i0) - e j0 ⟨i0, hi0⟩) /
              X.Qc p K (j0.val : ℤ) : ℕ) : ℤ) := le_trans hBw hpad
            exact_mod_cast this
          have hle : e j0 ⟨i0, hi0⟩ ≤ X.nz p K la (j0.val : ℤ) (X.F.fr (j0.val : ℤ) i0) := by
            by_contra hlt
            have hz : X.nz p K la (j0.val : ℤ) (X.F.fr (j0.val : ℤ) i0) - e j0 ⟨i0, hi0⟩ = 0 := by omega
            rw [hz, Nat.zero_div] at hpos
            omega
          have hdvd : X.Qc p K (j0.val : ℤ) ∣
              X.nz p K la (j0.val : ℤ) (X.F.fr (j0.val : ℤ) i0) - e j0 ⟨i0, hi0⟩ :=
            Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hEE.symm)
          rw [Nat.mul_div_cancel' hdvd]
          omega
        · have hz : (∑ j : Fin X.F.J, ∑ x ∈ (X.F.letters (j.val : ℤ)).filter fun x => X.F.IsW (j.val : ℤ) x,
              if posOf n' x = posOf n' x0 then X.bfam p K la e (j.val : ℤ) x else 0) = 0 := by
            refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun x hx => ?_
            obtain ⟨hxl, hxW⟩ := Finset.mem_filter.mp hx
            rw [if_neg]
            intro h
            obtain ⟨⟨i, hi, hxi⟩, -⟩ := hG.LK j j0 x hxl hxW x0 hx0 h
            exact h0 (hxi ▸ fr_zero_le hV (j0.val : ℤ) i hi)
          rw [hz, mul_zero, add_zero]
          unfold Dat.bfam
          rw [if_pos hl1, if_neg hl2, if_neg h0]
      rw [hkey, hPnz]
      omega
    · have ha : X.a' p K t = 0 := by
        unfold Dat.a' Dat.d
        rw [if_neg ht]
        omega
      have h1 : ∑ c, la t c = 0 := by
        have := (hlaS t).1
        omega
      have h2 : ∑ c : Fin (r + K), (∑ j, imgMon (X.lamG K j) (X.lamE p K j) (m j)) (t, c) = 0 := by
        refine Finset.sum_eq_zero fun c _ => ?_
        rw [Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [lam_img_apply X p K j (m j) (hok j) t c]
        refine Finset.sum_eq_zero fun x hx => ?_
        rw [if_neg]
        intro h
        exact ht (h ▸ (mem_letters_bounds hx).2.2)
      rw [h1, h2, ha]
end Formalism.MainNotions.SelectionLemmas.Pf
