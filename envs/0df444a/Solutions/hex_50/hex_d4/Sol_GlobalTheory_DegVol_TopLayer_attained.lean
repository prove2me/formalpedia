-- Prove2me | solution 1 for GlobalTheory.DegVol.TopLayer.attained
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:12:33.579003+00:00
-- url     : https://prove2.me/submissions/a805b615-c3c4-40ad-ab78-64e354ddfa2b

import Mathlib
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_d9.hex_95.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsFundOne
import Definitions.hex_90.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummary
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummary
import Definitions.hex_8b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormFlagLatticesNearUnderStabiliser
import Definitions.hex_d1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoordOfMemXa
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsBlockOfFrame
import Theorems.hex_48.hex_8c.Thm_GlobalTheory_DegVol_TopLayer_pr_exists
import Theorems.hex_3a.hex_fc.Thm_GlobalTheory_DegVol_TopLayer_pr_anti
import Theorems.hex_27.hex_49.Thm_GlobalTheory_DegVol_TopLayer_IsBlock_anti
import Theorems.hex_48.hex_fb.Thm_GlobalTheory_DegVol_TopLayer_IsBlock_uniq
import Theorems.hex_be.hex_44.Thm_GlobalTheory_DegVol_TopLayer_exists_isDual
import Theorems.hex_79.hex_47.Thm_GlobalTheory_DegVol_TopLayer_IsDual_iso
import Theorems.hex_f4.hex_77.Thm_GlobalTheory_DegVol_TopLayer_ref_pair
import Theorems.hex_da.hex_5c.Thm_GlobalTheory_DegVol_TopLayer_e_mem_ref
import Theorems.hex_d5.hex_d8.Thm_P2M_GlobalTheory_DegVol_TopLayer_e__mem_ref_f4539748d3ff
import Theorems.hex_1a.hex_e8.Thm_GlobalTheory_DegVol_TopLayer_ist_mem_ref
import Theorems.hex_96.hex_96.Thm_GlobalTheory_DegVol_TopLayer_IsDual_ref
import Theorems.hex_ff.hex_76.Thm_GlobalTheory_DegVol_TopLayer_elem_apply
import Theorems.hex_74.hex_6d.Thm_GlobalTheory_DegVol_TopLayer_elem_symm_apply
import Theorems.hex_83.hex_5a.Thm_GlobalTheory_DegVol_TopLayer_elem_isom
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_42.hex_46.Thm_Formalism_HermitianLatticeCounting_P_e_mem_X
import Theorems.hex_2b.hex_98.Thm_Formalism_HermitianLatticeCounting_P_e_mem_Xa
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_87.hex_2c.Thm_GlobalTheory_DegCnt_NFGeom_e_eq
import Theorems.hex_38.hex_5b.Thm_GlobalTheory_DegCnt_PosJ_ipow_mul
import Theorems.hex_bc.hex_ac.Thm_GlobalTheory_DegCnt_PosJ_star_mem_ipow
import Theorems.hex_94.hex_90.Thm_GlobalTheory_UnipStab_e_mem_X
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
noncomputable section
open NumberField MeasureTheory Matrix Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.DegVol
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegVol GlobalTheory.DegVol.TopLayer
open Formalism.HermitianLatticeCounting.P GlobalTheory.DegCnt.NFGeom GlobalTheory.DegCnt.PosJ
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  {H : HermSpace K V} {r : ℕ} (N : NF H r)
variable {N}
variable (N)
variable {N}
variable [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {L : Submodule (𝓞 K) V}
namespace GlobalTheory.DegVol.TopLayer
theorem _root_.solution {β : Fin r → ℕ} (hβ : IsBlock N β) {a b : Fin r} (hab : a < b) (hb : β a = β b) {t : K}
    (ht : t ∈ ipow N.𝔡 ((a.val : ℤ) - b.val)) : ∃ s ∈ N.Gam (N.Ref L), ∀ c : Fin r,
      s (N.F.e c.castSucc) = N.F.e c.castSucc + (if c = b then t else 0) • N.F.e a.castSucc := by
  obtain ⟨d, hd⟩ := exists_isDual N b
  have hab' : a.val < b.val := Fin.lt_def.mp hab
  have hx : H.B (N.F.e a.castSucc) (N.F.e a.castSucc) = 0 := N.F.iso a a
  have hv : H.B (star t • d) (star t • d) = 0 := by
    rw [LinearMap.map_smulₛₗ, map_smul H.B, LinearMap.smul_apply, IsDual.iso hd, smul_zero, smul_zero]
  have hxv : H.B (N.F.e a.castSucc) (star t • d) = 0 := by
    rw [LinearMap.map_smulₛₗ, IsDual.e hβ hd a, if_neg (ne_of_lt hab), smul_zero]
  have hBv : ∀ y, H.B y (star t • d) = t * H.B y d := by
    intro y
    rw [LinearMap.map_smulₛₗ, starRingEnd_apply, star_star, smul_eq_mul]
  have hea : ∀ y, H.B y (N.F.e a.castSucc) = star (H.B (N.F.e a.castSucc) y) := fun y =>
    (H.herm (N.F.e a.castSucc) y).symm

  have key : (∀ y ∈ N.Ref L, H.B y (N.F.e a.castSucc) • (star t • d) ∈ N.Ref L) ∧
      (∀ c : Fin r, H.B (N.F'.e c.castSucc) (star t • d) • N.F.e a.castSucc -
        H.B (N.F'.e c.castSucc) (N.F.e a.castSucc) • (star t • d) ∈ N.F'.Xa c.val) ∧
      (∀ y : V, (∀ c : Fin r, H.B (N.F'.e c.castSucc) y = 0) →
        H.B y (star t • d) • N.F.e a.castSucc - H.B y (N.F.e a.castSucc) • (star t • d) ∈ N.F'.X) := by
    by_cases haj : N.j ≤ a.val
    · have hbj : N.j ≤ b.val := le_trans haj (le_of_lt hab')
      have hdi : d = N.ist b := by
        rcases hd with ⟨_, rfl⟩ | ⟨p, hp, _⟩
        · rfl
        · exact absurd (pr_lt N hp).1 (not_lt.mpr hbj)
      subst hdi
      have hpa0 : ∀ c : Fin r, H.B (N.F.e a.castSucc) (N.F'.e c.castSucc) = 0 := by
        intro c
        by_contra hne
        exact absurd (pr_lt N hne).1 (not_lt.mpr haj)
      have hea' : N.F.e a.castSucc = N.c⁻¹ • N.F'.e a.castSucc := NFGeom.e_eq N a.castSucc (by simpa using haj)
      refine ⟨fun y hy => ?_, fun c => ?_, fun y hy => ?_⟩
      · have hya : H.B y (N.F.e a.castSucc) ∈ ipow N.𝔡 ((r : ℤ) - a.val) := by
          refine ref_pair N L ?_ _ ?_ ?_ ?_ hy
          · exact Submodule.mem_sup_left (Submodule.mem_sup_left (GlobalTheory.UnipStab.e_mem_X N.F a))
          · intro c t' _
            rw [N.F.iso c a, mul_zero]
            exact zero_mem _
          · intro c _ t' _
            rw [hea, hpa0 c, star_zero, mul_zero]
            exact zero_mem _
          · intro c hc t' ht'
            rw [hea, N.ist_e a c hc]
            split_ifs with hac
            · subst hac
              simpa using ht'
            · rw [star_zero, mul_zero]
              exact zero_mem _
        rw [smul_smul]
        apply ist_mem_ref N L b hbj
        have hm := ipow_mul N.𝔡_ne hya (star_mem_ipow N.𝔡_ne N.𝔡_star _ t ht)
        have e : ((r : ℤ) - a.val) + ((a.val : ℤ) - b.val) = (r : ℤ) - b.val := by ring
        rw [e] at hm
        exact hm
      · rw [hea, hpa0 c, star_zero, zero_smul, sub_zero, hBv]
        by_cases hcb : c = b
        · subst hcb
          refine Submodule.smul_mem _ _ ?_
          rw [hea']
          exact Submodule.smul_mem _ _ (Formalism.HermitianLatticeCounting.P.e_mem_Xa N.F' a hab')
        · have h0 : H.B (N.F'.e c.castSucc) (N.ist b) = 0 := by
            by_cases hcj : N.j ≤ c.val
            · rw [N.same c.castSucc (by simpa using hcj), map_smul H.B, LinearMap.smul_apply,
                N.ist_e c b hbj, if_neg hcb, smul_zero]
            · exact N.ist_e' c b (not_le.mp hcj) hbj
          rw [h0, mul_zero, zero_smul]
          exact zero_mem _
      · have h0 : H.B y (N.F.e a.castSucc) = 0 := by
          rw [hea', LinearMap.map_smulₛₗ, ← H.herm (N.F'.e a.castSucc) y, hy a, star_zero, smul_zero]
        rw [h0, zero_smul, sub_zero]
        refine Submodule.smul_mem _ _ ?_
        rw [hea']
        exact Submodule.smul_mem _ _ (GlobalTheory.UnipStab.e_mem_X N.F' a)
    · push Not at haj
      have hbj : b.val < N.j := by
        by_contra hbj
        push Not at hbj
        exact absurd ((hβ.2.1 a b hbj).1 hb) (not_le.mpr haj)
      obtain ⟨p, hp, hdp⟩ : ∃ p, pr N b p ≠ 0 ∧ d = (star (pr N b p))⁻¹ • N.F'.e p.castSucc := by
        rcases hd with ⟨hbj', _⟩ | h'
        · exact absurd hbj (not_lt.mpr hbj')
        · exact h'
      subst hdp
      obtain ⟨pa, hpa⟩ := pr_exists N haj
      have hppa : p < pa := IsBlock.anti hβ hpa hp hb hab
      obtain ⟨hsum, hPQ⟩ := pr_anti N hab hppa hpa hp
      have hpj : p.val < N.j := (pr_lt N hp).2
      have hvX : ∀ n : ℕ, p.val < n →
          star t • ((star (pr N b p))⁻¹ • N.F'.e p.castSucc) ∈ N.F'.Xa n := fun n hn =>
        Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Formalism.HermitianLatticeCounting.P.e_mem_Xa N.F' p hn))
      have hBp : ∀ y, H.B y (star t • ((star (pr N b p))⁻¹ • N.F'.e p.castSucc)) =
          t * (pr N b p)⁻¹ * H.B y (N.F'.e p.castSucc) := by
        intro y
        rw [LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, map_inv₀, starRingEnd_apply, starRingEnd_apply,
          star_star, star_star, smul_eq_mul, smul_eq_mul, mul_assoc]
      refine ⟨fun y hy => ?_, fun c => ?_, fun y hy => ?_⟩
      · have hw : H.B y (N.F.e a.castSucc) * (star (pr N a pa))⁻¹ ∈ N.aa pa := by
          let A : Submodule (𝓞 K) K := (N.aa pa).comap
            ((LinearMap.mulRight K (star (pr N a pa))⁻¹).restrictScalars (𝓞 K))
          have hA : ∀ z, z ∈ A ↔ z * (star (pr N a pa))⁻¹ ∈ N.aa pa := fun z => Iff.rfl
          rw [← hA]
          refine ref_pair N L ?_ A ?_ ?_ ?_ hy
          · exact Submodule.mem_sup_left (Submodule.mem_sup_left (GlobalTheory.UnipStab.e_mem_X N.F a))
          · intro c t' _
            rw [N.F.iso c a, mul_zero]
            exact zero_mem _
          · intro c _ t' ht'
            rw [hA, hea]
            by_cases hcp : c = pa
            · subst hcp
              have hne : star (pr N a c) ≠ 0 := star_ne_zero.mpr hpa
              rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]
              exact ht'
            · have h0 : H.B (N.F.e a.castSucc) (N.F'.e c.castSucc) = 0 := by
                by_contra hne
                exact hcp (IsBlock.uniq hβ hne hpa)
              rw [h0, star_zero, mul_zero, zero_mul]
              exact zero_mem _
          · intro c hc t' _
            have hac : a ≠ c := fun h => absurd (h ▸ hc) (not_le.mpr haj)
            rw [hA, hea, N.ist_e a c hc, if_neg hac, star_zero, mul_zero, zero_mul]
            exact zero_mem _
        rw [smul_smul, smul_smul]
        apply e'_mem_ref N L p hpj
        have hm := ipow_mul N.𝔡_ne hw (star_mem_ipow N.𝔡_ne N.𝔡_star _ t ht)
        have e : -((r : ℤ) - pa.val) + ((a.val : ℤ) - b.val) = -((r : ℤ) - p.val) := by
          omega
        rw [e] at hm
        rcases hPQ with hPQ | hPQ
        · have he : H.B y (N.F.e a.castSucc) * star t * (star (pr N b p))⁻¹ =
              H.B y (N.F.e a.castSucc) * (star (pr N a pa))⁻¹ * star t := by
            rw [show pr N a pa = pr N b p from hPQ]
            ring
          rw [he]
          exact hm
        · have he : H.B y (N.F.e a.castSucc) * star t * (star (pr N b p))⁻¹ =
              -(H.B y (N.F.e a.castSucc) * (star (pr N a pa))⁻¹ * star t) := by
            rw [show pr N a pa = -pr N b p from hPQ, star_neg, inv_neg]
            ring
          rw [he]
          exact neg_mem hm
      · rw [hBp, N.F'.iso c p, mul_zero, zero_smul, zero_sub, hea]
        by_cases h0 : H.B (N.F.e a.castSucc) (N.F'.e c.castSucc) = 0
        · rw [h0, star_zero, zero_smul, neg_zero]
          exact zero_mem _
        · have hc : c = pa := IsBlock.uniq hβ h0 hpa
          subst hc
          exact neg_mem (Submodule.smul_mem _ _ (hvX _ (Fin.lt_def.mp hppa)))
      · have h0 : H.B y (N.F'.e p.castSucc) = 0 := by
          rw [← H.herm (N.F'.e p.castSucc) y, hy p, star_zero]
        rw [hBp, h0, mul_zero, zero_smul, zero_sub]
        exact neg_mem (Submodule.smul_mem _ _ (hvX r p.isLt))
  obtain ⟨hK1, hK2, hK3⟩ := key
  have hT : ∀ y ∈ N.Ref L, H.B y (star t • d) • N.F.e a.castSucc -
      H.B y (N.F.e a.castSucc) • (star t • d) ∈ N.Ref L := by
    intro y hy
    refine sub_mem ?_ (hK1 y hy)
    rw [hBv]
    apply e_mem_ref N L a
    have hm := ipow_mul N.𝔡_ne ht (IsDual.ref hβ hd hy)
    have e : ((a.val : ℤ) - b.val) + -((r : ℤ) - b.val) = -((r : ℤ) - a.val) := by ring
    rw [e] at hm
    exact hm
  have hE : ∀ c : Fin r, elem H _ _ hx hv hxv (N.F.e c.castSucc) - N.F.e c.castSucc =
      (if c = b then t else 0) • N.F.e a.castSucc := by
    intro c
    rw [elem_apply, add_sub_cancel_left, hBv, IsDual.e hβ hd c, N.F.iso c a, zero_smul, sub_zero]
    split_ifs <;> simp
  have hinF : N.F.InN ((elem H _ _ hx hv hxv : V ≃ₗ[K] V) : V →ₗ[K] V) := by
    refine ⟨fun y w => elem_isom _ _ hx hv hxv y w, (elem H _ _ hx hv hxv).bijective, fun c => ?_, fun y hy => ?_⟩
    · rw [LinearEquiv.coe_coe, hE c]
      split_ifs with hcb
      · subst hcb
        exact Submodule.smul_mem _ _ (Formalism.HermitianLatticeCounting.P.e_mem_Xa N.F a hab')
      · rw [zero_smul]
        exact zero_mem _
    · rw [LinearEquiv.coe_coe, elem_apply, add_sub_cancel_left, hea, hy a, star_zero, zero_smul, sub_zero]
      exact Submodule.smul_mem _ _ (GlobalTheory.UnipStab.e_mem_X N.F a)
  have hinF' : N.F'.InN ((elem H _ _ hx hv hxv : V ≃ₗ[K] V) : V →ₗ[K] V) := by
    refine ⟨fun y w => elem_isom _ _ hx hv hxv y w, (elem H _ _ hx hv hxv).bijective, fun c => ?_, fun y hy => ?_⟩
    · rw [LinearEquiv.coe_coe, elem_apply, add_sub_cancel_left]
      exact hK2 c
    · rw [LinearEquiv.coe_coe, elem_apply, add_sub_cancel_left]
      exact hK3 y hy
  refine ⟨elem H _ _ hx hv hxv, Subgroup.mem_inf.2 ⟨Subgroup.subset_closure ⟨hinF, hinF'⟩, ?_⟩,
    fun c => eq_add_of_sub_eq' (hE c)⟩
  rw [MulAction.mem_stabilizer_iff]
  apply le_antisymm
  · intro y hy
    obtain ⟨y0, hy0, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hy
    have hh : elem H _ _ hx hv hxv y0 ∈ N.Ref L := by
      rw [elem_apply]
      exact add_mem hy0 (hT y0 hy0)
    exact hh
  · intro y hy
    rw [Submodule.mem_smul_pointwise_iff_exists]
    refine ⟨(elem H _ _ hx hv hxv).symm y, ?_, (elem H _ _ hx hv hxv).apply_symm_apply y⟩
    rw [elem_symm_apply]
    exact sub_mem hy (hT y hy)
end GlobalTheory.DegVol.TopLayer
