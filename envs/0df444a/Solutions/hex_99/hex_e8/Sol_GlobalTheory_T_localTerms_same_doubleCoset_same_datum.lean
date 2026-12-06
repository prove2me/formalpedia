-- Prove2me | solution 1 for GlobalTheory.T.localTerms_same_doubleCoset_same_datum
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:58:46.845862+00:00
-- url     : https://prove2.me/submissions/1ddd9a44-b2ca-4c6a-a5b7-4bc95c00610e

import Mathlib
import Definitions.hex_4c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalTermsSameDoubleCosetSameDatum
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_fc.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalTermsSameDoubleCosetSameDatumStatement
import Theorems.hex_72.hex_a0.Thm_GlobalTheory_FrameBasic_main
import Theorems.hex_d9.hex_05.Thm_GlobalTheory_HL_CoordExist_exists_coord
import Theorems.hex_05.hex_f8.Thm_GlobalTheory_HL_CoordInnerFst_transport
import Theorems.hex_0e.hex_7d.Thm_GlobalTheory_HL_CoordInnerSnd_X_le_perp
import Theorems.hex_4f.hex_01.Thm_GlobalTheory_HL_CoordInnerSnd_e_mem_X
import Theorems.hex_7d.hex_d6.Thm_GlobalTheory_HL_CoordInnerSnd_h_add_right
import Theorems.hex_ef.hex_f5.Thm_GlobalTheory_HL_CoordInnerSnd_h_prF_es
import Theorems.hex_59.hex_a7.Thm_GlobalTheory_HL_CoordInnerSnd_h_smul_right
import Theorems.hex_11.hex_86.Thm_GlobalTheory_HL_CoordInnerSnd_transport
import Theorems.hex_2a.hex_4e.Thm_GlobalTheory_HL_CoordUnip_grp_apply
import Theorems.hex_dc.hex_cc.Thm_GlobalTheory_HL_CoordUnip_transport
import Theorems.hex_5b.hex_0e.Thm_GlobalTheory_HL_FrameOnto_exists_matrix
import Theorems.hex_f9.hex_f8.Thm_GlobalTheory_HL_StdLat_stdLat_spec
import Theorems.hex_06.hex_f9.Thm_GlobalTheory_HL_TermBasic_isSD_smul
import Theorems.hex_83.hex_e8.Thm_GlobalTheory_HL_TermBasic_mem_smul
import Theorems.hex_86.hex_eb.Thm_GlobalTheory_HL_TermBasic_trace_smul
import Theorems.hex_c4.hex_ea.Thm_GlobalTheory_LocOver_SameDC_Lset_img
import Theorems.hex_00.hex_c7.Thm_GlobalTheory_LocOver_SameDC_NU_conj
import Theorems.hex_5b.hex_d8.Thm_GlobalTheory_LocOver_SameDC_X_comp
import Theorems.hex_2a.hex_4e.Thm_GlobalTheory_LocOver_SameDC_cong_img
import Theorems.hex_95.hex_a6.Thm_GlobalTheory_LocOver_SameDC_good_inv
import Theorems.hex_17.hex_7c.Thm_GlobalTheory_LocOver_SameDC_good_map_le
import Theorems.hex_49.hex_2a.Thm_GlobalTheory_LocOver_SameDC_good_of_NU
import Theorems.hex_ef.hex_e3.Thm_GlobalTheory_LocOver_SameDC_good_perp
import Theorems.hex_cb.hex_3e.Thm_GlobalTheory_LocOver_SameDC_iota_char
import Theorems.hex_05.hex_83.Thm_GlobalTheory_LocOver_SameDC_isTerm_move
import Theorems.hex_67.hex_24.Thm_GlobalTheory_LocOver_SameDC_mkW_eq
import Theorems.hex_de.hex_16.Thm_GlobalTheory_LocOver_SameDC_perp_map_iff
import Theorems.hex_58.hex_9d.Thm_GlobalTheory_LocOver_SameDC_tri_map
import Theorems.hex_7a.hex_24.Thm_GlobalTheory_LocOver_SameDC_tri_trans
import Theorems.hex_42.hex_34.Thm_GlobalTheory_LocOver_SameDC_unitary_inv
import Theorems.hex_10.hex_12.Thm_GlobalTheory_LocOver_SameDC_unitary_mul
import Theorems.hex_8b.hex_0c.Thm_GlobalTheory_LocOver_TermLat_change_of
import Theorems.hex_cd.hex_1b.Thm_GlobalTheory_LocOver_TermLat_dl_change
import Theorems.hex_49.hex_87.Thm_GlobalTheory_LocOver_TermLat_frame_of
import Theorems.hex_c4.hex_49.Thm_GlobalTheory_LocOver_TermLat_lset_of
import Theorems.hex_37.hex_af.Thm_GlobalTheory_LocOver_TermLat_selfDual_of
import Theorems.hex_3e.hex_f8.Thm_GlobalTheory_LocOver_TermOver_img_frame
import Theorems.hex_a7.hex_ab.Thm_GlobalTheory_LocOver_TermOver_img_mul
import Theorems.hex_7c.hex_2f.Thm_GlobalTheory_LocOver_TermOver_img_one
import Theorems.hex_3b.hex_f2.Thm_GlobalTheory_LocOver_TermOver_img_selfDual
import Theorems.hex_3f.hex_9d.Thm_GlobalTheory_LocOver_TermOver_mem_img
import Theorems.hex_76.hex_f6.Thm_GlobalTheory_LocOver_UnipOnto_Fj_es
import Theorems.hex_cb.hex_c5.Thm_GlobalTheory_LocOver_UnipOnto_Fj_le_X
import Theorems.hex_63.hex_c6.Thm_GlobalTheory_LocOver_UnipOnto_NU_mem
import Theorems.hex_48.hex_b5.Thm_GlobalTheory_LocOver_UnipOnto_N_eq
import Theorems.hex_36.hex_6d.Thm_GlobalTheory_LocOver_UnipOnto_X_le_perp
import Theorems.hex_a8.hex_74.Thm_GlobalTheory_LocOver_UnipOnto_e_mem
import Theorems.hex_82.hex_d7.Thm_GlobalTheory_LocOver_UnipOnto_eichE_apply
import Theorems.hex_d3.hex_07.Thm_GlobalTheory_LocOver_UnipOnto_eich_fix
import Theorems.hex_30.hex_d4.Thm_GlobalTheory_LocOver_UnipOnto_eich_mem
import Theorems.hex_4c.hex_bd.Thm_GlobalTheory_LocOver_UnipOnto_h_smul_right
import Theorems.hex_cf.hex_cc.Thm_GlobalTheory_LocOver_UnipOnto_mem_of_tri
import Theorems.hex_30.hex_61.Thm_GlobalTheory_LocOver_UnipOnto_pairing_isotropicSpan_lastVector
import Theorems.hex_44.hex_8f.Thm_GlobalTheory_LocOver_UnipOnto_spanf_le
import Theorems.hex_9d.hex_b5.Thm_GlobalTheory_LocOver_UnipOnto_tri_of_mem
import Theorems.hex_c7.hex_c8.Thm_GlobalTheory_LocOver_UnipOnto_z_X
import Theorems.hex_04.hex_27.Thm_GlobalTheory_LocOver_UnipOnto_z_es
import Theorems.hex_37.hex_3b.Thm_GlobalTheory_StdLatImg_decomp
import Theorems.hex_79.hex_9e.Thm_GlobalTheory_StdLatImg_h_prF_left
import Theorems.hex_8c.hex_8e.Thm_GlobalTheory_StdLatImg_memL_iff
import Theorems.hex_79.hex_68.Thm_GlobalTheory_StdLatImg_smul_mem_lat
import Theorems.hex_fb.hex_45.Thm_GlobalTheory_StdLatInner_h_add_right
import Theorems.hex_6d.hex_b7.Thm_GlobalTheory_StdLatInner_h_smul_right
import Theorems.hex_e7.hex_1c.Thm_GlobalTheory_StdLatInner_h_sub_left
import Theorems.hex_18.hex_0f.Thm_GlobalTheory_StdLatInner_h_sub_right
import Theorems.hex_d9.hex_f3.Thm_GlobalTheory_StdLatInner_h_sum_left
import Theorems.hex_dc.hex_bd.Thm_GlobalTheory_StdLatInner_h_sum_right
import Theorems.hex_5b.hex_c8.Thm_GlobalTheory_StdLatInner_mem_perp_X
import Theorems.hex_41.hex_7f.Thm_GlobalTheory_StdLatInner_mkW_eq
import Theorems.hex_cb.hex_cd.Thm_GlobalTheory_T_exists_dual_family_in_selfDual_lattice
import Theorems.hex_f9.hex_e7.Thm_GlobalTheory_T_exists_totallyIsotropic_dual_family_in_lattice
import Theorems.hex_39.hex_27.Thm_GlobalTheory_UnramOrder_order_facts
import Theorems.hex_96.hex_ae.Thm_P2M_GlobalTheory_StdLatImg_cj_mem__91cfb98ce1ef
import Theorems.hex_c4.hex_7e.Thm_P2M_GlobalTheory_T_exists_unitary_frame_dual__b7aac57475bc
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
noncomputable section
namespace GlobalTheory.LocOver.UnipOnto
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
section Frame
variable {H} {r : ℕ} (Fr : FrameD H r)
end Frame
end GlobalTheory.LocOver.UnipOnto
end
end
section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
noncomputable section
namespace GlobalTheory.LocOver.UnipOnto
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
end GlobalTheory.LocOver.UnipOnto
end
end
section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
noncomputable section
namespace GlobalTheory.LocOver.UnipOnto
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
section Frame
variable {H} {r : ℕ} (Fr : FrameD H r)
end Frame
end GlobalTheory.LocOver.UnipOnto
end
end
section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
noncomputable section
namespace GlobalTheory.LocOver.UnipOnto
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
section Frame
variable {H} {r : ℕ} (Fr : FrameD H r)
end Frame
end GlobalTheory.LocOver.UnipOnto
end
end
section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
noncomputable section
namespace GlobalTheory.LocOver.UnipOnto
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
section Onto
variable {H} {r : ℕ} (Fr : FrameD H r)
lemma levi (u : Fin r → V) (hu : ∀ c, u c ∈ Fr.Fj c.val) :
    ∀ k, k ≤ r → ∃ n ∈ NUg Fr, (∀ c : Fin r, n (Fr.f c.castSucc) =
      Fr.f c.castSucc + if c.val < k then u c else 0) ∧ n (Fr.f (Fin.last r)) = Fr.f (Fin.last r) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨1, (NUg Fr).one_mem, fun c => by simp, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨n, hn, hne, hnz⟩ := ih (by omega)
    set kk : Fin r := ⟨k, by omega⟩ with hkk
    have hx : u kk ∈ H.X Fr.f := Fj_le_X Fr _ (hu kk)
    have hxv : H.h (u kk) (Fr.es kk) = 0 := Fj_es Fr kk.val kk le_rfl _ (hu kk)
    have hc : 2 * algebraMap F E (0 : F) + H.h (Fr.es kk) (Fr.es kk) = 0 := by
      rw [Fr.h_ss, map_zero]; ring
    have hM := eich_mem Fr hx hxv hc (fun a => by
      rw [Fr.h_es]
      by_cases hak : a = kk
      · subst hak; simpa using hu _
      · simp [hak])
    refine ⟨_ * n, mul_mem hM hn, fun c => ?_, ?_⟩
    · rw [LinearEquiv.mul_apply, hne c, eichE_apply]
      have hcx : H.h (Fr.f c.castSucc) (u kk) = 0 :=
        X_iso Fr _ (Fj_le_X Fr (c.val + 1) (e_mem Fr c)) _ hx
      by_cases hck : c.val < k
      · have hfix : eichF H (u kk) (Fr.es kk) 0 (u c) = u c :=
          eich_fix H _ _ _ _ (Fj_es Fr c.val kk (by simp [hkk]; omega) _ (hu c))
            (X_iso Fr _ (Fj_le_X Fr _ (hu c)) _ hx)
        have hne' : c ≠ kk := fun h => by subst h; simp [hkk] at hck
        have hadd : eichF H (u kk) (Fr.es kk) 0 (Fr.f c.castSucc + u c) =
            eichF H (u kk) (Fr.es kk) 0 (Fr.f c.castSucc) + eichF H (u kk) (Fr.es kk) 0 (u c) :=
          (eichL H (u kk) (Fr.es kk) 0).map_add _ _
        have hes : H.h (Fr.f c.castSucc) (Fr.es kk) = 0 := by rw [Fr.h_es, if_neg hne']
        rw [if_pos hck, if_pos (by omega), hadd, hfix]
        simp [eichF, hcx, hes]
      · rw [if_neg hck]
        by_cases hce : c = kk
        · subst hce
          have h1 : H.h (Fr.f kk.castSucc) (Fr.es kk) = 1 := by rw [Fr.h_es, if_pos rfl]
          have : kk.val < k + 1 := by simp [hkk]
          rw [if_pos this]
          simp [eichF, hcx, h1]
        · have : ¬ c.val < k + 1 := fun h => hce (Fin.ext (by simp [hkk]; omega))
          have hes : H.h (Fr.f c.castSucc) (Fr.es kk) = 0 := by rw [Fr.h_es, if_neg hce]
          rw [if_neg this]
          simp [eichF, hcx, hes]
    · rw [LinearEquiv.mul_apply, hnz, eichE_apply]
      exact eich_fix H _ _ _ _ (z_es Fr kk) (z_X Fr _ hx)
end Onto
end GlobalTheory.LocOver.UnipOnto
end
end
section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
noncomputable section
namespace GlobalTheory.LocOver.UnipOnto
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
section Final
variable {H} {r : ℕ} (Fr : FrameD H r)
lemma onto [CharZero F] (hT : Fr.T ≠ 0) (g : Fin (r + 1) → V) (hg : Tri E Fr.f g) :
    ∃ n ∈ NUg Fr, g = fun b => n (Fr.f b) := by
  have hm := mem_of_tri Fr.f g hg
  have hu : ∀ c : Fin r, g c.castSucc - Fr.f c.castSucc ∈ Fr.Fj c.val := fun c =>
    spanf_le Fr c.val c.isLt.le (by simpa using hm c.castSucc)
  obtain ⟨n0, hn0, hne, hnz⟩ := levi Fr (fun c => g c.castSucc - Fr.f c.castSucc) hu r le_rfl
  have hx0 : g (Fin.last r) - Fr.f (Fin.last r) ∈ H.X Fr.f := by
    rw [← Fj_r]; exact spanf_le Fr r le_rfl (by simpa using hm (Fin.last r))
  set x0 := g (Fin.last r) - Fr.f (Fin.last r) with hx0d
  set v0 : V := algebraMap F E (-Fr.T⁻¹) • Fr.f (Fin.last r) with hv0d
  have hvz : ∀ y ∈ H.X Fr.f, H.h y v0 = 0 := fun y hy => by
    rw [hv0d, h_smul_right, pairing_isotropicSpan_lastVector Fr y hy, mul_zero]
  have hxv : H.h x0 v0 = 0 := hvz x0 hx0
  have hc : 2 * algebraMap F E ((2 * Fr.T)⁻¹) + H.h v0 v0 = 0 := by
    have key : (2 : F) * (2 * Fr.T)⁻¹ + (-Fr.T⁻¹) * ((-Fr.T⁻¹) * -Fr.T) = 0 := by
      field_simp; ring
    have key' := congrArg (algebraMap F E) key
    simp only [map_add, map_mul, map_neg, map_ofNat, map_zero] at key'
    rw [hv0d, H.h_smul_left, h_smul_right, AlgEquiv.commutes, Fr.h_zz]
    simp only [map_neg]
    linear_combination key'
  have hE0 := eich_mem Fr hx0 hxv hc (fun a => by
    rw [hvz _ (Fj_le_X Fr _ (e_mem Fr a)), zero_smul]; exact Submodule.zero_mem _)
  refine ⟨_ * n0, mul_mem hE0 hn0, funext fun b => ?_⟩
  induction b using Fin.lastCases with
  | last =>
    rw [LinearEquiv.mul_apply, hnz, eichE_apply]
    have hzv : H.h (Fr.f (Fin.last r)) v0 = 1 := by
      rw [hv0d, h_smul_right, AlgEquiv.commutes, Fr.h_zz, ← map_neg, ← map_mul, neg_mul_neg,
        inv_mul_cancel₀ hT, map_one]
    have hz0 : H.h (Fr.f (Fin.last r)) x0 = 0 := z_X Fr _ hx0
    simp only [eichF, hzv, hz0, one_smul, zero_smul, mul_zero, sub_zero, add_zero]
    rw [hx0d]
    abel
  | cast c =>
    rw [LinearEquiv.mul_apply, hne c, if_pos c.isLt, add_sub_cancel, eichE_apply]
    have hgX : g c.castSucc ∈ H.X Fr.f := by
      have : g c.castSucc = Fr.f c.castSucc + (g c.castSucc - Fr.f c.castSucc) := by abel
      rw [this]
      exact add_mem (Fj_le_X Fr _ (e_mem Fr c)) (Fj_le_X Fr _ (hu c))
    exact (eich_fix H _ _ _ _ (hvz _ hgX) (X_iso Fr _ hgX _ hx0)).symm
end Final
end GlobalTheory.LocOver.UnipOnto
end
end
section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
noncomputable section
namespace GlobalTheory.LocOver.UnipOnto
theorem unipotent_onto : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E]
    [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Model F E), M.OK → ∀ {V : Type}
    [AddCommGroup V] [Module E V] (H : HermSp M V) (r : ℕ), ∀ Fr : FrameD H r, Fr.T ≠ 0 →
    (∀ n, n ∈ Fr.N ↔ n ∈ NU H Fr.f) ∧ (∀ n ∈ Fr.N, Tri E Fr.f fun b => n (Fr.f b)) ∧
      ∀ g : Fin (r + 1) → V, Tri E Fr.f g → ∃ n ∈ Fr.N, g = fun b => n (Fr.f b) := by
  intro F _ _ _ E _ _ _ _ M hOK V _ _ H r Fr hT
  haveI := hOK.char0
  refine ⟨fun n => by rw [N_eq]; exact Iff.rfl, fun n hn => ?_, fun g hg => ?_⟩
  · rw [N_eq] at hn
    exact tri_of_mem _ _ (NU_mem Fr hn)
  · obtain ⟨n, hn, h⟩ := onto Fr hT g hg
    exact ⟨n, by rw [N_eq]; exact hn, h⟩
end GlobalTheory.LocOver.UnipOnto
end
end
section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
noncomputable section
namespace GlobalTheory.LocOver.SameDC
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
lemma N_map_X (hM : M.OK) {r : ℕ} (Fr : FrameD H r) (hT : Fr.T ≠ 0) {u : V ≃ₗ[E] V}
    (hu : u ∈ Fr.N) : H.X (fun b => u (Fr.f b)) = H.X Fr.f := by
  have hN := (UnipOnto.unipotent_onto M hM H r Fr hT).1
  have hX := UnipOnto.X_le_perp Fr
  have g1 := good_of_NU H ((hN u).1 hu)
  have g2 := good_of_NU H ((hN u⁻¹).1 (Fr.N.inv_mem hu))
  rw [X_comp]
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact good_map_le H hX g1 x hx
  · intro x hx
    exact ⟨u.symm x, good_map_le H hX g2 x hx, u.apply_symm_apply x⟩
end GlobalTheory.LocOver.SameDC
end
end
section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical Pointwise
noncomputable section
namespace GlobalTheory.LocOver.TermLat
open GlobalTheory.HL
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r k : ℕ}
private theorem e_mem_lat_iff {P : FPair H r} {S : Frames M.L r k} (c : Coord P S) (Λ : Submodule M.L.O V) (v : V) :
    c.e v ∈ c.lat Λ ↔ v ∈ Λ := by
  constructor
  · intro h
    obtain ⟨w, hw, hwv⟩ := Submodule.mem_map.1 h
    rwa [← c.e.injective hwv]
  · intro h
    exact Submodule.mem_map.2 ⟨v, h, rfl⟩
end GlobalTheory.LocOver.TermLat
end
end
section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical Pointwise
noncomputable section
namespace GlobalTheory.LocOver.TermLat
open GlobalTheory.HL
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r k : ℕ}
section Coordinates
variable {P : FPair H r} {S : Frames M.L r k} (c : Coord P S)
private theorem lat_img_eq_grp_smul_lat (c : Coord P S) (m : V ≃ₗ[E] V) (Λ : Submodule M.L.O V) :
    c.lat (img m Λ) = c.grp m • c.lat Λ := by
  ext x
  rw [TermBasic.mem_smul]
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.1 hy
    exact ⟨c.e z, (e_mem_lat_iff c Λ z).2 hz, CoordUnip.grp_apply c m z⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.1 hy
    refine Submodule.mem_map.2 ⟨m z, Submodule.mem_map.2 ⟨z, hz, rfl⟩, ?_⟩
    exact (CoordUnip.grp_apply c m z).symm
end Coordinates
end GlobalTheory.LocOver.TermLat
end
end
section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical Pointwise
noncomputable section
namespace GlobalTheory.LocOver.TermLat
open GlobalTheory.HL
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r k : ℕ}
section Coordinates
variable {P : FPair H r} {S : Frames M.L r k} (c : Coord P S)
private theorem mem_isomG_of_mem_Nof_frames {S : Frames M.L r k} (g : Fin (r + 1) → S.V) {m : S.GLV} (hm : m ∈ S.Nof g) :
    m ∈ isomG M.L S.Hm := by
  simp only [Frames.Nof, Subgroup.mem_inf] at hm
  exact hm.1.1
end Coordinates
end GlobalTheory.LocOver.TermLat
end
end
section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical Pointwise
noncomputable section
namespace GlobalTheory.LocOver.TermLat
open GlobalTheory.HL
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r k : ℕ}
section Coordinates
variable {P : FPair H r} {S : Frames M.L r k} (c : Coord P S)
theorem term_over (hM : M.OK) (c : Coord P S) (hP : P.RelG (theta M)) (d : Datum P) (t : Term V M r)
    (ht : IsTermOver P d t) :
    H.IsTerm t ∧ (d.L : Set (H.Wb P.A.f)) = H.Lset t.abelian₂ P.A.f ∧
      (d.L' : Set (H.Wb P.B.f)) = H.Lset t.abelian₂ P.B.f := by
  haveI := hM.loc
  haveI := hM.char0
  unfold LocNG.FPair.RelG at hP
  obtain ⟨-, hD, hG, -, -, -, hN⟩ := hP
  unfold LocNG.FPair.NormsOK at hN
  obtain ⟨hTA, hA0, hTB, hB0, hNg⟩ := hN
  unfold IsTermOver at ht
  obtain ⟨hT, hT', ⟨n, hn, hfA, hLam⟩, ⟨n', hn', hfB, hLam'⟩, hgg⟩ := ht
  have tr := CoordUnip.transport M hM H r k P S c
  have trA := CoordInnerFst.transport M hM H r k P S c
  have trB := CoordInnerSnd.transport M hM H r k P S c
  have hli := (FrameBasic.main M.L r k S).1
  have hnS : c.grp n ∈ S.Nof S.f := (tr.2.1 n).1 hn
  have hnS' : c.grp n' ∈ S.Nof S.f' := (tr.2.2.1 n').1 hn'
  have hinA : S.IsInner S.f S.es (c.inn P.A.f d.L) := (trA.2.1 d.L).1 d.hL
  have hinB : S.IsInner S.f' S.es' (c.inn P.B.f d.L') := (trB.2.1 d.L').1 d.hL'
  have spA := StdLat.stdLat_spec M.L r k S S.f S.es (Or.inl ⟨rfl, rfl⟩) _ hinA
  have spB := StdLat.stdLat_spec M.L r k S S.f' S.es' (Or.inr ⟨rfl, rfl⟩) _ hinB
  have hlatA : c.lat t.abelian₂ = c.grp n • S.stdLat S.f S.es (c.inn P.A.f d.L) := by
    rw [hLam, lat_img_eq_grp_smul_lat, trA.2.2.2 d.L]
  have hlatB : c.lat t.abelian₂ = c.grp n' • S.stdLat S.f' S.es' (c.inn P.B.f d.L') := by
    rw [hLam', lat_img_eq_grp_smul_lat, trB.2.2.2 d.L']
  have hgA : ∀ a (j : Fin r), hf M.L S.Hm (S.f a) (S.f j.castSucc) = 0 := fun a j => by
    rw [S.gram]
    exact if_neg fun h => (Fin.castSucc_lt_last j).ne h.2
  have hgB : ∀ a (j : Fin r), hf M.L S.Hm (S.f' a) (S.f' j.castSucc) = 0 := fun a j => by
    rw [S.gram']
    exact if_neg fun h => (Fin.castSucc_lt_last j).ne h.2
  have hfrA : H.IsFrame t.abelian₂ r t.f t.T := by
    rw [hfA, hT]
    exact frame_of c P.A S.f c.f_eq hgA (by simpa using hli.comp Sum.inl Sum.inl_injective) n hnS t.abelian₂
      (fun x => by rw [hlatA]; exact TermBasic.trace_smul hgA hnS (spA.2.1 (r + 1) le_rfl) x) hTA hA0
  have hfrB : H.IsFrame t.abelian₂ r t.f' t.T' := by
    rw [hfB, hT']
    exact frame_of c P.B S.f' c.f'_eq hgB (by simpa using hli.comp Sum.inr Sum.inr_injective) n' hnS' t.abelian₂
      (fun x => by rw [hlatB]; exact TermBasic.trace_smul hgB hnS' (spB.2.1 (r + 1) le_rfl) x) hTB hB0
  obtain ⟨s, ⟨hs0, hs1⟩, hs⟩ := FrameOnto.exists_matrix S S.f S.T S.gram (c.grp n) hnS
  obtain ⟨s', ⟨hs0', hs1'⟩, hs'⟩ := FrameOnto.exists_matrix S S.f' S.T' S.gram' (c.grp n') hnS'
  have hDl : ∀ l, H.Dl t.f t.f' l = H.Dl P.A.f P.B.f l := fun l =>
    dl_change P.A.f P.B.f t.f t.f' s s' hs0 hs1 hs0' hs1'
      (fun j => by rw [hfA]; exact change_of c P.A S.f c.f_eq n s hs j)
      (fun j => by rw [hfB]; exact change_of c P.B S.f' c.f'_eq n' s' hs' j) l
  refine ⟨?_, ?_, ?_⟩
  · unfold HermSp.IsTerm
    refine ⟨?_, hfrA, hfrB, ?_, ?_, ?_⟩
    · exact selfDual_of c t.abelian₂ (by rw [hlatA]; exact TermBasic.isSD_smul S (mem_isomG_of_mem_Nof_frames S.f hnS) spA.1)
    · rw [hDl]
      exact hD
    · rw [show H.Gdet t.f t.f' t.T t.T' = H.Gdet P.A.f P.B.f P.A.T P.B.T by
        simp only [HermSp.Gdet, hDl, hT, hT']]
      exact hG
    · intro g hg
      obtain ⟨hu, hc⟩ := hNg g hg
      refine ⟨?_, ?_, (hgg g hg).1⟩
      · rw [hT, hT']
        exact hu
      · rw [hT, hT']
        exact hc
  · exact lset_of c P.A.f S.f S.es tr.2.2.2.2.2.1 tr.2.2.2.2.2.2.2.1 d.L t.abelian₂ n hnS hlatA spA.2.2
  · exact lset_of c P.B.f S.f' S.es' tr.2.2.2.2.2.2.1 tr.2.2.2.2.2.2.2.2 d.L' t.abelian₂ n' hnS' hlatB spB.2.2
end Coordinates
end GlobalTheory.LocOver.TermLat
end
end
section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical Pointwise
noncomputable section
namespace GlobalTheory.LocOver.TermLat
open GlobalTheory.HL
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r k : ℕ}
theorem datum_of_lattice : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Model F E), M.OK → ∀ {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) (r : ℕ), ∀ (k : ℕ) (P : FPair H r), Module.finrank E V = k + 2 * r + 1 → P.RelG (theta M) → (∀ (d : Datum P) (t : Term V M r), IsTermOver P d t → H.IsTerm t ∧ (d.L : Set (H.Wb P.A.f)) = H.Lset t.abelian₂ P.A.f ∧ (d.L' : Set (H.Wb P.B.f)) = H.Lset t.abelian₂ P.B.f) ∧ ∀ (d d' : Datum P) (t t' : Term V M r), IsTermOver P d t → IsTermOver P d' t' → H.Lset t.abelian₂ P.A.f = H.Lset t'.abelian₂ P.A.f → H.Lset t.abelian₂ P.B.f = H.Lset t'.abelian₂ P.B.f → (∀ g, M.split = some g → H.iotaGraph g ⟨t.abelian₂, P.A.f, P.B.f, t.T, t.T'⟩ = H.iotaGraph g ⟨t'.abelian₂, P.A.f, P.B.f, t'.T, t'.T'⟩) → d = d' := by
  intro F _ _ _ E _ _ _ _ M hM V _ _ H r k P hdim hP
  obtain ⟨S, ⟨c⟩⟩ := CoordExist.exists_coord M hM H r k P hdim hP
  refine ⟨fun d t ht => term_over hM c hP d t ht, ?_⟩
  intro d d' t t' ht ht' hA hB hio
  obtain ⟨-, hdA, hdB⟩ := term_over hM c hP d t ht
  obtain ⟨-, hdA', hdB'⟩ := term_over hM c hP d' t' ht'
  have h1 : d.L = d'.L := SetLike.coe_injective (by rw [hdA, hdA', hA])
  have h2 : d.L' = d'.L' := SetLike.coe_injective (by rw [hdB, hdB', hB])
  have h3 : d.io = d'.io := by
    cases hs : M.split with
    | none => rw [d.io_L hs, d'.io_L hs]
    | some g =>
      have e1 := ht
      have e2 := ht'
      unfold IsTermOver at e1 e2
      rw [← (e1.2.2.2.2 g hs).2, ← (e2.2.2.2.2 g hs).2]
      exact hio g hs
  rcases d with ⟨L1, L1', hL1, hL1', io1, hio1⟩
  rcases d' with ⟨L2, L2', hL2, hL2', io2, hio2⟩
  simp only at h1 h2 h3
  subst h1 h2 h3
  rfl
end GlobalTheory.LocOver.TermLat
end
end
section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.frameDual_unipotentGroup_acts_unitriangular_onto : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Model F E), M.OK → ∀ {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) (r : ℕ), ∀ Fr : FrameD H r, Fr.T ≠ 0 → (∀ n, n ∈ Fr.N ↔ n ∈ NU H Fr.f) ∧ (∀ n ∈ Fr.N, Tri E Fr.f fun b => n (Fr.f b)) ∧ ∀ g : Fin (r + 1) → V, Tri E Fr.f g → ∃ n ∈ Fr.N, g = fun b => n (Fr.f b) := by
  first | exact @GlobalTheory.LocOver.UnipOnto.unipotent_onto | exact GlobalTheory.LocOver.UnipOnto.unipotent_onto | (intros; apply GlobalTheory.LocOver.UnipOnto.unipotent_onto <;> assumption)
end
section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
noncomputable section
noncomputable section
namespace GlobalTheory.StdLatInner
theorem exists_inner : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Model F E), M.OK → ∀ {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) (r : ℕ) (Fr : FrameD H r) (Λ : Submodule M.L.O V), H.IsSelfDual Λ → H.IsFrame Λ r Fr.f Fr.T → ∀ y : Fin r → V, (∀ a, y a ∈ Λ) → (∀ a b, H.h (y a) (Fr.f b) = if b = a.castSucc then 1 else 0) → ∃ L : Submodule M.L.O (H.Wb Fr.f), (L : Set (H.Wb Fr.f)) = H.Lset Λ Fr.f ∧ Fr.IsInner L := by
  intro F _ _ _ E _ _ _ _ M hM V _ _ H r Fr Λ hSD hFr yv hyΛ hy
  letI := hM.loc
  haveI := hM.char0
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  haveI hPIR : IsPrincipalIdealRing M.L.O := (GlobalTheory.UnramOrder.order_facts M.L ϖ hϖ).2.2.2.1
  have hXiso : H.X Fr.f ≤ H.perp (H.X Fr.f) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, rfl⟩
    exact (mem_perp_X H Fr.f _).2 fun b =>
      Fr.h_iso _ _ (Or.inl (Fin.castSucc_ne_last a))
  have hXperp : ∀ ξ ∈ H.X Fr.f, ∀ v ∈ H.perp (H.X Fr.f), H.h ξ v = 0 := by
    intro ξ hξ v hv
    rw [H.h_herm v ξ, hv ξ hξ, map_zero]
  have heX : ∀ a : Fin r, Fr.f a.castSucc ∈ H.X Fr.f := fun a => Submodule.subset_span ⟨a, rfl⟩
  have hsX : ∀ c : Fin r → E, ∑ j, c j • Fr.f j.castSucc ∈ H.X Fr.f := fun c =>
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (heX j)
  have hyf : ∀ j b : Fin r, H.h (yv j) (Fr.f b.castSucc) = if b = j then 1 else 0 := by
    intro j b
    rw [hy j b.castSucc]
    simp [Fin.castSucc_inj]
  have hO : ∀ u ∈ Λ, ∀ v ∈ Λ, H.h u v ∈ M.L.O := fun u hu v hv => (hSD.2.2 u).1 hu v hv
  have hsmulΛ : ∀ (a : E), a ∈ M.L.O → ∀ v ∈ Λ, a • v ∈ Λ := by
    intro a ha v hv
    have := Λ.smul_mem (⟨a, ha⟩ : M.L.O) hv
    exact this
  let P : Submodule M.L.O ↥(H.perp (H.X Fr.f)) :=
    Λ.comap ((H.perp (H.X Fr.f)).subtype.restrictScalars M.L.O)
  let g := (H.mkW Fr.f).restrictScalars M.L.O
  have hmemL : ∀ w : ↥(H.perp (H.X Fr.f)), H.mkW Fr.f w ∈ P.map g ↔
      ∃ x : ↥(H.perp (H.X Fr.f)), (x : V) ∈ Λ ∧ (w : V) - x ∈ H.X Fr.f := by
    intro w
    constructor
    · rintro ⟨x, hx, he⟩
      refine ⟨x, hx, ?_⟩
      have := (mkW_eq H Fr.f x w).1 he
      have := Submodule.neg_mem _ this
      rwa [neg_sub] at this
    · rintro ⟨x, hx, he⟩
      refine ⟨x, hx, ?_⟩
      show H.mkW Fr.f x = H.mkW Fr.f w
      refine (mkW_eq H Fr.f x w).2 ?_
      have := Submodule.neg_mem _ he
      rwa [neg_sub] at this
  refine ⟨P.map g, ?_, ?_, ?_, ?_⟩
  · ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
  · refine Submodule.FG.map _ ?_
    refine Submodule.fg_of_fg_map_injective ((H.perp (H.X Fr.f)).subtype.restrictScalars M.L.O)
      Subtype.val_injective ?_
    exact Submodule.FG.of_le hSD.1 (Submodule.map_comap_le _ _)
  · intro x
    constructor
    · intro hx w hw
      obtain ⟨x', hx'Λ, hxx'⟩ := (hmemL x).1 hx
      obtain ⟨w', hw'Λ, hww'⟩ := (hmemL w).1 hw
      have hsplit : H.h x w = H.h x' w' + H.h x' ((w : V) - w') + H.h ((x : V) - x') w'
          + H.h ((x : V) - x') ((w : V) - w') := by
        simp only [h_sub_left, h_sub_right]; ring
      rw [hsplit, x'.2 _ hww', hXperp _ hxx' _ w'.2, hXperp _ hxx' _ (hXiso hww')]
      simpa using hO _ hx'Λ _ hw'Λ
    · intro hx
      set c : Fin r → E := fun j => H.h x (yv j) with hc
      set x₁ : V := (x : V) - ∑ j, c j • Fr.f j.castSucc with hx₁
      have hx₁p : x₁ ∈ H.perp (H.X Fr.f) := Submodule.sub_mem _ x.2 (hXiso (hsX c))
      have hx₁y : ∀ j, H.h x₁ (yv j) = 0 := by
        intro j
        rw [hx₁, h_sub_left, h_sum_left]
        have : ∀ i ∈ Finset.univ, H.h (c i • Fr.f i.castSucc) (yv j) = if i = j then c i else 0 := by
          intro i _
          rw [H.h_smul_left, H.h_herm (yv j), hyf j i]
          split_ifs <;> simp
        rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' Finset.univ j c]
        simp [hc]
      have hx₁Λ : x₁ ∈ Λ := by
        refine (hSD.2.2 x₁).2 fun u hu => ?_
        set a : Fin r → E := fun j => H.h u (Fr.f j.castSucc) with ha
        set u' : V := u - ∑ j, a j • yv j with hu'
        have hu'Λ : u' ∈ Λ := Λ.sub_mem hu (Λ.sum_mem fun j _ =>
          hsmulΛ _ (hO _ hu _ (hFr.1.1 _)) _ (hyΛ j))
        have hu'p : u' ∈ H.perp (H.X Fr.f) := by
          refine (mem_perp_X H Fr.f u').2 fun b => ?_
          rw [hu', h_sub_left, h_sum_left]
          have : ∀ j ∈ Finset.univ, H.h (a j • yv j) (Fr.f b.castSucc) = if b = j then a j else 0 := by
            intro j _
            rw [H.h_smul_left, hyf j b]
            split_ifs <;> simp
          rw [Finset.sum_congr rfl this, Finset.sum_ite_eq Finset.univ b a]
          simp [ha]
        have hu_eq : u = u' + ∑ j, a j • yv j := by rw [hu']; abel
        have h1 : H.h x₁ u = H.h x₁ u' := by
          rw [hu_eq, h_add_right, h_sum_right]
          simp [h_smul_right, hx₁y]
        have h2 : H.h x₁ u' = H.h x u' := by
          rw [hx₁, h_sub_left, hXperp _ (hsX c) _ hu'p, sub_zero]
        rw [h1, h2]
        refine hx ⟨u', hu'p⟩ ((hmemL _).2 ⟨⟨u', hu'p⟩, hu'Λ, by simp⟩)
      refine (hmemL x).2 ⟨⟨x₁, hx₁p⟩, hx₁Λ, ?_⟩
      show (x : V) - x₁ ∈ H.X Fr.f
      rw [hx₁, sub_sub_cancel]
      exact hsX c
  · have hzp : Fr.z ∈ H.perp (H.X Fr.f) :=
      (mem_perp_X H Fr.f _).2 fun a => Fr.h_iso _ _ (Or.inr (Fin.castSucc_ne_last a))
    refine ⟨⟨Fr.z, hzp⟩, rfl, (hmemL _).2 ⟨⟨Fr.z, hzp⟩, hFr.1.1 _, by simp⟩, ?_⟩
    intro c w hw he
    obtain ⟨w', hw'Λ, hww'⟩ := (hmemL w).1 hw
    rw [← map_smul, mkW_eq] at he
    have hξ : Fr.z - (c : E) • (w' : V) ∈ H.X Fr.f := by
      have h3 : (c : E) • ((w : V) - w') ∈ H.X Fr.f := Submodule.smul_mem _ _ hww'
      have := Submodule.add_mem _ he h3
      rw [smul_sub] at this
      simpa using this
    have hXz : ∀ ξ ∈ H.X Fr.f, H.h ξ Fr.z = 0 := fun ξ hξ => hXperp ξ hξ _ hzp
    have hzz : H.h Fr.z Fr.z = -(algebraMap F E Fr.T) := Fr.h_zz
    have hcw : (c : E) * H.h w' Fr.z = -(algebraMap F E Fr.T) := by
      have := hXz _ hξ
      rw [h_sub_left, H.h_smul_left, hzz] at this
      linear_combination -this
    have hTu : IsUnit (-(algebraMap F E Fr.T)) :=
      ((IsUnit.mk0 _ hFr.2.2.2.2).map (algebraMap F E)).neg
    have hcu : IsUnit (c : E) := isUnit_of_mul_isUnit_left (hcw ▸ hTu)
    have hspan : (w' : V) ∈ Submodule.span E (Set.range Fr.f) := by
      obtain ⟨u, hu⟩ := hcu
      have hcw' : (c : E) • (w' : V) ∈ Submodule.span E (Set.range Fr.f) := by
        have hz : Fr.z ∈ Submodule.span E (Set.range Fr.f) := Submodule.subset_span ⟨_, rfl⟩
        have hX : H.X Fr.f ≤ Submodule.span E (Set.range Fr.f) :=
          Submodule.span_mono (by rintro _ ⟨a, rfl⟩; exact ⟨_, rfl⟩)
        have := Submodule.sub_mem _ hz (hX hξ)
        simpa using this
      have := Submodule.smul_mem _ (↑u⁻¹ : E) hcw'
      rwa [smul_smul, ← hu, Units.inv_mul, one_smul] at this
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun M.L.O).1 (hFr.1.2.2 _ hw'Λ hspan)
    have hwz : H.h w' Fr.z = (d (Fin.last r) : E) * -(algebraMap F E Fr.T) := by
      rw [← hd, h_sum_left, Fin.sum_univ_castSucc]
      have : ∀ i : Fin r, H.h (d i.castSucc • Fr.f i.castSucc) Fr.z = 0 := by
        intro i
        rw [Subring.smul_def, H.h_smul_left]
        rw [show Fr.z = Fr.f (Fin.last r) from rfl, Fr.h_iso _ _ (Or.inl (Fin.castSucc_ne_last i)), mul_zero]
      simp only [this, Finset.sum_const_zero, zero_add]
      rw [Subring.smul_def, H.h_smul_left]
      exact congrArg _ Fr.h_zz
    rw [hwz, ← mul_assoc] at hcw
    have hcd : (c : E) * d (Fin.last r) = 1 := by
      exact (hTu.mul_left_inj).1 (by rw [hcw, one_mul])
    exact IsUnit.of_mul_eq_one (d (Fin.last r)) (Subtype.ext (by simpa using hcd))
end GlobalTheory.StdLatInner
end
end
end
section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_innerLattice_image_frame_quotient : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Model F E), M.OK → ∀ {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) (r : ℕ) (Fr : FrameD H r) (Λ : Submodule M.L.O V), H.IsSelfDual Λ → H.IsFrame Λ r Fr.f Fr.T → ∀ y : Fin r → V, (∀ a, y a ∈ Λ) → (∀ a b, H.h (y a) (Fr.f b) = if b = a.castSucc then 1 else 0) → ∃ L : Submodule M.L.O (H.Wb Fr.f), (L : Set (H.Wb Fr.f)) = H.Lset Λ Fr.f ∧ Fr.IsInner L := by
  first | exact @GlobalTheory.StdLatInner.exists_inner | exact GlobalTheory.StdLatInner.exists_inner | (intros; apply GlobalTheory.StdLatInner.exists_inner <;> assumption)
end
section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc GlobalTheory.HL
open scoped Pointwise ENNReal Classical
namespace GlobalTheory.HL.CoordInnerSnd
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r k : ℕ}
variable (Fr : LocNG.FrameD H r)
end GlobalTheory.HL.CoordInnerSnd
end
section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc GlobalTheory.HL
open scoped Pointwise ENNReal Classical
namespace GlobalTheory.HL.CoordInnerSnd
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r k : ℕ}
variable (Fr : LocNG.FrameD H r)
end GlobalTheory.HL.CoordInnerSnd
end
section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc GlobalTheory.HL
open scoped Pointwise ENNReal Classical
namespace GlobalTheory.HL.CoordInnerSnd
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r k : ℕ}
variable (Fr : LocNG.FrameD H r)
end GlobalTheory.HL.CoordInnerSnd
end
section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc GlobalTheory.HL
open scoped Pointwise ENNReal Classical
namespace GlobalTheory.HL.CoordInnerSnd
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r k : ℕ}
end GlobalTheory.HL.CoordInnerSnd
end
section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc GlobalTheory.HL
open scoped Pointwise ENNReal Classical
namespace GlobalTheory.HL.CoordInnerSnd
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r k : ℕ}
variable (Fr : LocNG.FrameD H r)
end GlobalTheory.HL.CoordInnerSnd
end
section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc GlobalTheory.HL
open scoped Pointwise ENNReal Classical
namespace GlobalTheory.HL.CoordInnerSnd
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r k : ℕ}
end GlobalTheory.HL.CoordInnerSnd
end
section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc GlobalTheory.HL
open scoped Pointwise ENNReal Classical
namespace GlobalTheory.HL.CoordInnerSnd
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r k : ℕ}
end GlobalTheory.HL.CoordInnerSnd
end
section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc GlobalTheory.HL
open scoped Pointwise ENNReal Classical
namespace GlobalTheory.HL.CoordInnerSnd
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r k : ℕ}
variable (Fr : LocNG.FrameD H r)
end GlobalTheory.HL.CoordInnerSnd
end
section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc GlobalTheory.HL
open scoped Pointwise ENNReal Classical
namespace GlobalTheory.HL.CoordInnerSnd
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r k : ℕ}
variable (Fr : LocNG.FrameD H r)
end GlobalTheory.HL.CoordInnerSnd
end
section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
noncomputable section
namespace GlobalTheory.StdLatImg
open GlobalTheory.HL.CoordInnerSnd
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r : ℕ}
lemma h_gen_mem (Fr : FrameD H r) (Λ : Submodule M.L.O V) (hSD : H.IsSelfDual Λ)
    (L : Submodule M.L.O (H.Wb Fr.f)) (hL : (L : Set (H.Wb Fr.f)) = H.Lset Λ Fr.f)
    {v s : V} (hv : v ∈ gen Fr L) (hs : s ∈ gen Fr L) : H.h v s ∈ M.L.O := by
  obtain ⟨hv1, hv2, wv, hwv, hwvL⟩ := hv
  obtain ⟨hs1, hs2, ws, hws, hwsL⟩ := hs
  obtain ⟨x, hxΛ, hxd⟩ := (memL_iff Fr Λ L hL wv).1 hwvL
  obtain ⟨x', hx'Λ, hx'd⟩ := (memL_iff Fr Λ L hL ws).1 hwsL
  rw [hwv] at hxd
  rw [hws] at hx'd

  have hpp : H.h (Fr.prF v) (Fr.prF s) = H.h (x : V) (x' : V) := by
    have e1 : Fr.prF v = x - ((x : V) - Fr.prF v) := by abel
    have e2 : Fr.prF s = x' - ((x' : V) - Fr.prF s) := by abel
    have k1 : H.h ((x : V) - Fr.prF v) (Fr.prF s) = 0 :=
      h_swap_zero (prF_perp Fr s _ hxd)
    have k2 : H.h (x : V) ((x' : V) - Fr.prF s) = 0 := x.2 _ hx'd
    calc H.h (Fr.prF v) (Fr.prF s)
        = H.h (x : V) (Fr.prF s) - H.h ((x : V) - Fr.prF v) (Fr.prF s) := by
          rw [← hl_apply, ← hl_apply, ← hl_apply, ← map_sub, ← e1]
      _ = H.h (x : V) (Fr.prF s) := by rw [k1, sub_zero]
      _ = H.h (x : V) (x' : V) := by
          rw [e2, ← neg_add_eq_sub, h_add_right, ← neg_one_smul E ((x' : V) - Fr.prF s),
            h_smul_right, k2, mul_zero, zero_add]
  have hpO : H.h (Fr.prF v) s ∈ M.L.O := by
    have e3 : H.h (Fr.prF v) s = M.L.cj (H.h s (Fr.prF v)) := H.h_herm _ _
    rw [e3, ← h_prF_left Fr (Fr.prF v) s (h_prF_e Fr v) (h_prF_es Fr v), H.h_herm, M.L.cj_cj, hpp]
    exact (hSD.2.2 x).1 hxΛ _ hx'Λ
  rw [decomp Fr v s]
  refine M.L.O.add_mem (M.L.O.add_mem hpO ?_) ?_
  · refine M.L.O.sum_mem fun a _ => M.L.O.mul_mem (hv1 a) ?_
    rw [H.h_herm]; exact cj_mem' (hs2 a)
  · refine M.L.O.sum_mem fun a _ => M.L.O.mul_mem (hv2 a) ?_
    rw [H.h_herm]; exact cj_mem' (hs1 a)
end GlobalTheory.StdLatImg
end
end
section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
noncomputable section
namespace GlobalTheory.StdLatImg
open GlobalTheory.HL.CoordInnerSnd
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r : ℕ}
lemma symm_mem_gen (Fr : FrameD H r) (Λ : Submodule M.L.O V) (hSD : H.IsSelfDual Λ)
    (he : ∀ a : Fin r, Fr.f a.castSucc ∈ Λ) (L : Submodule M.L.O (H.Wb Fr.f))
    (hL : (L : Set (H.Wb Fr.f)) = H.Lset Λ Fr.f) (n : V ≃ₗ[E] V) (hn : IsUnitary H n)
    (hfix : ∀ a : Fin r, n (Fr.f a.castSucc) = Fr.f a.castSucc) (hes : ∀ a, n (Fr.es a) ∈ Λ)
    (hX : ∀ v ∈ H.perp (H.X Fr.f), n v - v ∈ H.X Fr.f) {u : V} (hu : u ∈ Λ) :
    n.symm u ∈ gen Fr L := by
  set v := n.symm u with hv
  have hnv : n v = u := by simp [hv]
  have hve : ∀ a, H.h v (Fr.e a) = H.h u (Fr.e a) := fun a => by
    rw [← hn v (Fr.e a), hnv]; exact congrArg _ (hfix a)
  have hveO : ∀ a, H.h v (Fr.e a) ∈ M.L.O := fun a => by
    rw [hve]; exact (hSD.2.2 u).1 hu _ (he a)
  have hvesO : ∀ a, H.h v (Fr.es a) ∈ M.L.O := fun a => by
    rw [← hn v (Fr.es a), hnv]; exact (hSD.2.2 u).1 hu _ (hes a)
  refine ⟨hvesO, hveO, ⟨Fr.prF v, prF_perp Fr v⟩, rfl, ?_⟩
  set v' := v - ∑ a, H.h v (Fr.e a) • Fr.es a with hv'
  have hv'p : v' ∈ H.perp (H.X Fr.f) := by
    rw [mem_perpX]
    intro b
    rw [← hl_apply]
    simp only [hv', map_sub, map_sum, map_smul, hl_apply, h_es_e, smul_eq_mul]
    simp
  have hx : n v' = u - ∑ a, H.h v (Fr.e a) • n (Fr.es a) := by
    simp [hv', map_sub, map_sum, hnv]
  have hxΛ : n v' ∈ Λ := by
    rw [hx]
    exact Λ.sub_mem hu (Λ.sum_mem fun a _ => smul_mem_lat Λ (hveO a) (hes a))
  have hxv' := hX v' hv'p
  have hxp : n v' ∈ H.perp (H.X Fr.f) := by
    have := (H.perp (H.X Fr.f)).add_mem hv'p (X_le_perp Fr hxv')
    simpa using this
  rw [memL_iff Fr Λ L hL]
  refine ⟨⟨n v', hxp⟩, hxΛ, ?_⟩
  have hpr : Fr.prF v - v' = -∑ a, H.h v (Fr.es a) • Fr.e a := by
    simp only [FrameD.prF, hv']; abel
  have : (n v' : V) - Fr.prF v = (n v' - v') - (Fr.prF v - v') := by abel
  show n v' - Fr.prF v ∈ H.X Fr.f
  rw [this, hpr]
  exact (H.X Fr.f).sub_mem hxv' ((H.X Fr.f).neg_mem
    ((H.X Fr.f).sum_mem fun a _ => (H.X Fr.f).smul_mem _ (e_mem_X Fr a)))
end GlobalTheory.StdLatImg
end
end
section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
noncomputable section
namespace GlobalTheory.StdLatImg
open GlobalTheory.HL.CoordInnerSnd
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r : ℕ}
theorem eq_img_lamStd : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Model F E) {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) (r : ℕ) (Fr : FrameD H r) (Λ : Submodule M.L.O V), H.IsSelfDual Λ → (∀ a : Fin r, Fr.f a.castSucc ∈ Λ) → ∀ L : Submodule M.L.O (H.Wb Fr.f), (L : Set (H.Wb Fr.f)) = H.Lset Λ Fr.f → ∀ n : V ≃ₗ[E] V, IsUnitary H n → (∀ a : Fin r, n (Fr.f a.castSucc) = Fr.f a.castSucc) → (∀ a, n (Fr.es a) ∈ Λ) → (∀ v ∈ H.perp (H.X Fr.f), n v - v ∈ H.X Fr.f) → Λ = img n (Fr.LamStd L) := by
  intro F _ _ _ E _ _ _ _ M V _ _ H r Fr Λ hSD he L hL n hn hfix hes hX
  have hb := fun {u : V} (hu : u ∈ Λ) => symm_mem_gen Fr Λ hSD he L hL n hn hfix hes hX hu
  have hgen : FrameD.LamStd Fr L = Submodule.span M.L.O (gen Fr L) := rfl
  apply le_antisymm
  · intro u hu
    rw [hgen]
    exact ⟨n.symm u, Submodule.subset_span (hb hu), by simp⟩
  · rw [hgen, img, Submodule.map_le_iff_le_comap, Submodule.span_le]
    intro s hs
    show n s ∈ Λ
    refine (hSD.2.2 (n s)).2 fun t ht => ?_
    have ht' : n (n.symm t) = t := by simp
    rw [← ht', hn]
    exact h_gen_mem Fr Λ hSD L hL hs (hb ht)
end GlobalTheory.StdLatImg
end
end
section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.unitary_image_standardLattice_eq_selfDual_lattice : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Model F E) {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) (r : ℕ) (Fr : FrameD H r) (Λ : Submodule M.L.O V), H.IsSelfDual Λ → (∀ a : Fin r, Fr.f a.castSucc ∈ Λ) → ∀ L : Submodule M.L.O (H.Wb Fr.f), (L : Set (H.Wb Fr.f)) = H.Lset Λ Fr.f → ∀ n : V ≃ₗ[E] V, IsUnitary H n → (∀ a : Fin r, n (Fr.f a.castSucc) = Fr.f a.castSucc) → (∀ a, n (Fr.es a) ∈ Λ) → (∀ v ∈ H.perp (H.X Fr.f), n v - v ∈ H.X Fr.f) → Λ = img n (Fr.LamStd L) := by
  first | exact @GlobalTheory.StdLatImg.eq_img_lamStd | exact GlobalTheory.StdLatImg.eq_img_lamStd | (intros; apply GlobalTheory.StdLatImg.eq_img_lamStd <;> assumption)
end
section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
namespace GlobalTheory.StdLat
theorem eq_img_lamStd : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Model F E), M.OK → ∀ {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) (r : ℕ), ∀ (Fr : FrameD H r) (Λ : Submodule M.L.O V), H.IsSelfDual Λ → H.IsFrame Λ r Fr.f Fr.T → ∃ L : Submodule M.L.O (H.Wb Fr.f), Fr.IsInner L ∧ (L : Set (H.Wb Fr.f)) = H.Lset Λ Fr.f ∧ ∃ n ∈ Fr.N, (∀ b, n (Fr.f b) = Fr.f b) ∧ Λ = img n (Fr.LamStd L) := by
  intro F _ _ _ E _ _ _ _ M hM V _ _ H r Fr Λ hSD hFr
  obtain ⟨y, hyΛ, hyf⟩ := GlobalTheory.T.exists_dual_family_in_selfDual_lattice M hM H r Fr Λ hSD hFr
  have hy0 : ∀ (a : Fin r) (b : Fin (r + 1)), H.h (y a.castSucc) (Fr.f b) = if b = a.castSucc then 1 else 0 :=
    fun a b => hyf b a.castSucc
  obtain ⟨y', hy'Λ, hy'f, hy'y⟩ := GlobalTheory.T.exists_totallyIsotropic_dual_family_in_lattice M hM H r Fr Λ hSD hFr (fun a : Fin r => y a.castSucc) (fun a : Fin r => hyΛ _) hy0
  obtain ⟨n, hnU, hnf, hnes, hnX⟩ := GlobalTheory.T.exists_unitary_frame_dual' M H r Fr y' hy'f hy'y
  obtain ⟨L, hLset, hLin⟩ := GlobalTheory.T.exists_innerLattice_image_frame_quotient M hM H r Fr Λ hSD hFr y' hy'Λ hy'f
  have heΛ : ∀ a : Fin r, Fr.f a.castSucc ∈ Λ := fun a => hFr.1.1 _
  refine ⟨L, hLin, hLset, n, ?_, hnf, ?_⟩
  · apply Subgroup.subset_closure
    refine ⟨hnU, ?_, hnX⟩
    intro j _ v hv
    have hle : Fr.Fj j ≤ LinearMap.ker ((n : V →ₗ[E] V) - LinearMap.id) := by
      rw [FrameD.Fj, Submodule.span_le]
      rintro _ ⟨a, _, rfl⟩
      simp [FrameD.e, hnf]
    have h1 := hle hv
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply] at h1
    rw [show n v - v = 0 from h1]
    exact zero_mem _
  · exact GlobalTheory.T.unitary_image_standardLattice_eq_selfDual_lattice M H r Fr Λ hSD heΛ L hLset n hnU (fun a => hnf _) (fun a => by rw [hnes]; exact hy'Λ a) hnX
end GlobalTheory.StdLat
end
section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.selfDual_lattice_frame_eq_standard_translate : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Model F E), M.OK → ∀ {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) (r : ℕ), ∀ (Fr : FrameD H r) (Λ : Submodule M.L.O V), H.IsSelfDual Λ → H.IsFrame Λ r Fr.f Fr.T → ∃ L : Submodule M.L.O (H.Wb Fr.f), Fr.IsInner L ∧ (L : Set (H.Wb Fr.f)) = H.Lset Λ Fr.f ∧ ∃ n ∈ Fr.N, (∀ b, n (Fr.f b) = Fr.f b) ∧ Λ = img n (Fr.LamStd L) := by
  first | exact @GlobalTheory.StdLat.eq_img_lamStd | exact GlobalTheory.StdLat.eq_img_lamStd | (intros; apply GlobalTheory.StdLat.eq_img_lamStd <;> assumption)
end
section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
namespace GlobalTheory.LocOver.TermOver
section
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
lemma side (hM : M.OK) (H : HermSp M V) (r : ℕ) (Fr : FrameD H r) {Λ : Submodule M.L.O V}
    {f : Fin (r + 1) → V} (hΛ : H.IsSelfDual Λ) (hf : H.IsFrame Λ r f Fr.T) (hT : Tri E Fr.f f) :
    ∃ L : Submodule M.L.O (H.Wb Fr.f), Fr.IsInner L ∧
      ∃ n ∈ Fr.N, f = (fun b => n (Fr.f b)) ∧ Λ = img n (Fr.LamStd L) := by
  obtain ⟨h1, -, h3⟩ := GlobalTheory.T.frameDual_unipotentGroup_acts_unitriangular_onto M hM H r Fr hf.2.2.2.2
  obtain ⟨n, hn, hnf⟩ := h3 f hT
  have hu : IsUnitary H n⁻¹ := ((h1 _).1 (Fr.N.inv_mem hn)).1
  have hfr : H.IsFrame (img n⁻¹ Λ) r Fr.f Fr.T := by
    have := img_frame H hu hf
    have he : (fun b => n⁻¹ (f b)) = Fr.f := by
      funext b
      rw [hnf]
      exact n.symm_apply_apply _
    rwa [he] at this
  obtain ⟨L, hL, -, n0, hn0, hfix, hΛ0⟩ :=
    GlobalTheory.T.selfDual_lattice_frame_eq_standard_translate M hM H r Fr (img n⁻¹ Λ) (img_selfDual H hu hΛ) hfr
  refine ⟨L, hL, n * n0, Fr.N.mul_mem hn hn0, ?_, ?_⟩
  · rw [hnf]
    funext b
    change n (Fr.f b) = n (n0 (Fr.f b))
    rw [hfix]
  · rw [img_mul, ← hΛ0, ← img_mul, mul_inv_cancel, img_one]
end
end GlobalTheory.LocOver.TermOver
end
section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
namespace GlobalTheory.LocOver.TermOver
theorem exists_datum : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Model F E), M.OK → ∀ {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) (r : ℕ), ∀ (P : FPair H r) (t : Term V M r), H.IsTerm t → t.T = P.A.T → t.T' = P.B.T → Tri E P.A.f t.f → Tri E P.B.f t.f' → ∃ d : Datum P, IsTermOver P d t := by
  intro F _ _ _ E _ _ _ _ M hM V _ _ H r P t ht hT hT' hf hf'
  obtain ⟨hsd, hfr, hfr', -, -, hg⟩ := ht
  rw [hT] at hfr
  rw [hT'] at hfr'
  obtain ⟨L, hL, n, hn, hnf, hnΛ⟩ := side hM H r P.A hsd hfr hf
  obtain ⟨L', hL', n', hn', hnf', hnΛ'⟩ := side hM H r P.B hsd hfr' hf'
  let s : Term V M r := ⟨t.abelian₂, P.A.f, P.B.f, t.T, t.T'⟩
  refine ⟨⟨L, L', hL, hL', {p | ∃ g, M.split = some g ∧ p ∈ H.iotaGraph g s}, ?_⟩, hT, hT',
    ⟨n, hn, hnf, hnΛ⟩, ⟨n', hn', hnf', hnΛ'⟩, ?_⟩
  · intro h
    ext p
    simp [h]
  · intro g hgs
    refine ⟨(hg g hgs).2.2, ?_⟩
    ext p
    constructor
    · intro hp
      exact ⟨g, hgs, hp⟩
    · rintro ⟨g', hg', hp⟩
      obtain rfl : g = g' := Option.some.inj (hgs.symm.trans hg')
      exact hp
end GlobalTheory.LocOver.TermOver
end
section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_datum_of_two_congruent_frames : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Model F E), M.OK → ∀ {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) (r : ℕ), ∀ (P : FPair H r) (t : Term V M r), H.IsTerm t → t.T = P.A.T → t.T' = P.B.T → Tri E P.A.f t.f → Tri E P.B.f t.f' → ∃ d : Datum P, IsTermOver P d t := by
  first | exact @GlobalTheory.LocOver.TermOver.exists_datum | exact GlobalTheory.LocOver.TermOver.exists_datum | (intros; apply GlobalTheory.LocOver.TermOver.exists_datum <;> assumption)
end
section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
noncomputable section
namespace GlobalTheory.LocOver.SameDC
theorem same_datum : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Model F E), M.OK → ∀ {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) (r : ℕ), ∀ (k : ℕ) (P : FPair H r), Module.finrank E V = k + 2 * r + 1 → P.RelG (theta M) → ∀ (t₁ t₂ : Term V M r), H.IsTerm t₁ → H.IsTerm t₂ → t₂.abelian₂ = t₁.abelian₂ → t₂.T = t₁.T → t₂.T' = t₁.T' → ∀ n ∈ NU H t₁.f, ∀ m ∈ NU H t₁.f', img (n * m) t₁.abelian₂ = t₁.abelian₂ → Tri E t₁.f t₂.f → Tri E (fun b => (n * m) (t₁.f' b)) t₂.f' → (M.split ≠ none → ∀ x' ∈ t₁.abelian₂, ∀ x ∈ t₁.abelian₂, x' ∈ H.perp (H.X t₁.f') → x ∈ H.perp (H.X t₁.f) → (Cong H t₁.abelian₂ t₁.f t₁.f' (x - x') ↔ Cong H t₁.abelian₂ t₂.f t₂.f' (x - (n * m) x'))) → ∀ d : Datum P, Over P d t₁ → Over P d t₂ := by
  intro F _ _ _ E _ _ _ _ M hM V _ _ H r k P hk hP t₁ t₂ ht₁ ht₂ hΛ hT hT' n hn m hm hnm htri htri'
    hcong d hov
  obtain ⟨g, hg, d', hdd', hT1, hT1', ⟨n₁, hn₁, hf₁, hΛ₁⟩, ⟨n₁', hn₁', hf₁', hΛ₁'⟩, hsp⟩ := hov
  have hAT : P.A.T ≠ 0 := hP.2.2.2.2.2.2.2.1
  have hBT : P.B.T ≠ 0 := hP.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hNA, hTA, hOA⟩ := UnipOnto.unipotent_onto M hM H r P.A hAT
  obtain ⟨hNB, hTB, hOB⟩ := UnipOnto.unipotent_onto M hM H r P.B hBT
  have hXA := UnipOnto.X_le_perp P.A
  have hXB := UnipOnto.X_le_perp P.B
  have ef₁ : (fun b => g (t₁.f b)) = fun b => n₁ (P.A.f b) := hf₁
  have ef₁' : (fun b => g (t₁.f' b)) = fun b => n₁' (P.B.f b) := hf₁'
  have hXA1 : H.X P.A.f = (H.X t₁.f).map (g : V →ₗ[E] V) := by
    rw [← X_comp, ef₁, N_map_X H hM P.A hAT hn₁]
  have hXB1 : H.X P.B.f = (H.X t₁.f').map (g : V →ₗ[E] V) := by
    rw [← X_comp, ef₁', N_map_X H hM P.B hBT hn₁']

  have ha : g * n * g⁻¹ ∈ NU H (fun b => n₁ (P.A.f b)) := by
    rw [← ef₁]; exact NU_conj H hg hn
  have hb : g * m * g⁻¹ ∈ NU H (fun b => n₁' (P.B.f b)) := by
    rw [← ef₁']; exact NU_conj H hg hm
  have gA : Good H (H.X P.A.f) (g * n * g⁻¹) := by
    have := good_of_NU H ha; rwa [N_map_X H hM P.A hAT hn₁] at this
  have gB : Good H (H.X P.B.f) (g * m * g⁻¹) := by
    have := good_of_NU H hb; rwa [N_map_X H hM P.B hBT hn₁'] at this
  have gA' : Good H (H.X P.A.f) (g * n⁻¹ * g⁻¹) := by
    have := good_inv H hXA gA
    rwa [show (g * n * g⁻¹)⁻¹ = g * n⁻¹ * g⁻¹ by group] at this
  have gB' := good_inv H hXB gB

  have hn₁u : IsUnitary H n₁ := ((hNA n₁).1 hn₁).1
  have hn₁u' : IsUnitary H n₁' := ((hNB n₁').1 hn₁').1
  have hc : n₁⁻¹ * (g * n * g⁻¹) * n₁⁻¹⁻¹ ∈ NU H P.A.f := by
    have := NU_conj H (unitary_inv H hn₁u) ha
    have e : (fun b => n₁⁻¹ (n₁ (P.A.f b))) = P.A.f := by
      funext b; exact n₁.symm_apply_apply _
    rwa [e] at this
  have hd : n₁'⁻¹ * (g * m * g⁻¹) * n₁'⁻¹⁻¹ ∈ NU H P.B.f := by
    have := NU_conj H (unitary_inv H hn₁u') hb
    have e : (fun b => n₁'⁻¹ (n₁' (P.B.f b))) = P.B.f := by
      funext b; exact n₁'.symm_apply_apply _
    rwa [e] at this
  have hn₂ : n₁ * (n₁⁻¹ * (g * n * g⁻¹) * n₁⁻¹⁻¹)⁻¹ ∈ P.A.N :=
    P.A.N.mul_mem hn₁ (P.A.N.inv_mem ((hNA _).2 hc))
  have hn₂' : n₁' * (n₁'⁻¹ * (g * m * g⁻¹) * n₁'⁻¹⁻¹) ∈ P.B.N :=
    P.B.N.mul_mem hn₁' ((hNB _).2 hd)
  have hTri1 : Tri E P.A.f (fun b => (g * n⁻¹) (t₁.f b)) := by
    have := hTA _ hn₂
    have e : (fun b => (n₁ * (n₁⁻¹ * (g * n * g⁻¹) * n₁⁻¹⁻¹)⁻¹) (P.A.f b)) =
        fun b => (g * n⁻¹) (t₁.f b) := by
      funext b
      rw [show n₁ * (n₁⁻¹ * (g * n * g⁻¹) * n₁⁻¹⁻¹)⁻¹ = g * n⁻¹ * g⁻¹ * n₁ by group]
      change (g * n⁻¹ * g⁻¹) (n₁ (P.A.f b)) = _
      rw [← congrFun ef₁ b]
      change g (n⁻¹ (g.symm (g (t₁.f b)))) = _
      rw [LinearEquiv.symm_apply_apply]; rfl
    rwa [e] at this
  have hTri2 : Tri E P.B.f (fun b => (g * m) (t₁.f' b)) := by
    have := hTB _ hn₂'
    have e : (fun b => (n₁' * (n₁'⁻¹ * (g * m * g⁻¹) * n₁'⁻¹⁻¹)) (P.B.f b)) =
        fun b => (g * m) (t₁.f' b) := by
      funext b
      rw [show n₁' * (n₁'⁻¹ * (g * m * g⁻¹) * n₁'⁻¹⁻¹) = g * m * g⁻¹ * n₁' by group]
      change (g * m * g⁻¹) (n₁' (P.B.f b)) = _
      rw [← congrFun ef₁' b]
      change g (m (g.symm (g (t₁.f' b)))) = _
      rw [LinearEquiv.symm_apply_apply]; rfl
    rwa [e] at this
  have hTriA : Tri E P.A.f (fun b => (g * n⁻¹) (t₂.f b)) := tri_trans hTri1 (tri_map (g * n⁻¹) htri)
  have hTriB : Tri E P.B.f (fun b => (g * n⁻¹) (t₂.f' b)) := by
    refine tri_trans hTri2 ?_
    have := tri_map (g * n⁻¹) htri'
    have e : (fun b => (g * n⁻¹) ((n * m) (t₁.f' b))) = fun b => (g * m) (t₁.f' b) := by
      funext b
      rw [← LinearEquiv.mul_apply (g * n⁻¹), show g * n⁻¹ * (n * m) = g * m by group]
    rwa [e] at this

  have hg₂ : IsUnitary H (g * n⁻¹) := unitary_mul H hg (unitary_inv H hn.1)
  have htt : H.IsTerm (move (g * n⁻¹) t₂) := isTerm_move H hg₂ ht₂
  obtain ⟨d'', hd''⟩ := GlobalTheory.T.exists_datum_of_two_congruent_frames M hM H r P (move (g * n⁻¹) t₂) htt
    (by change t₂.T = P.A.T; rw [hT]; exact hT1) (by change t₂.T' = P.B.T; rw [hT']; exact hT1')
    hTriA hTriB

  have hlamA : img (g * n⁻¹) t₂.abelian₂ = img (g * n⁻¹ * g⁻¹) (img g t₁.abelian₂) := by
    rw [hΛ, ← TermOver.img_mul]; congr 1; group
  have hnm' : img n⁻¹ t₁.abelian₂ = img m t₁.abelian₂ := by
    conv_lhs => rw [← hnm]
    rw [← TermOver.img_mul]; congr 1; group
  have hlamM : img (g * n⁻¹) t₂.abelian₂ = img (g * m) t₁.abelian₂ := by
    rw [hΛ, TermOver.img_mul, hnm', ← TermOver.img_mul]
  have hlamB : img (g * n⁻¹) t₂.abelian₂ = img (g * m * g⁻¹) (img g t₁.abelian₂) := by
    rw [hlamM, ← TermOver.img_mul]; congr 1; group

  obtain ⟨n₃, hn₃m, hn₃⟩ := hOA _ hTriA
  obtain ⟨n₃', hn₃m', hn₃'⟩ := hOB _ hTriB
  have hXA2 : H.X P.A.f = (H.X t₂.f).map ((g * n⁻¹ : V ≃ₗ[E] V) : V →ₗ[E] V) := by
    rw [← X_comp, hn₃, N_map_X H hM P.A hAT hn₃m]
  have hXB2 : H.X P.B.f = (H.X t₂.f').map ((g * n⁻¹ : V ≃ₗ[E] V) : V →ₗ[E] V) := by
    rw [← X_comp, hn₃', N_map_X H hM P.B hBT hn₃m']

  have hLA : H.Lset (move (g * n⁻¹) t₂).abelian₂ P.A.f = H.Lset (move g t₁).abelian₂ P.A.f := by
    change H.Lset (img (g * n⁻¹) t₂.abelian₂) P.A.f = H.Lset (img g t₁.abelian₂) P.A.f
    rw [hlamA]; exact Lset_img H hXA gA' _
  have hLB : H.Lset (move (g * n⁻¹) t₂).abelian₂ P.B.f = H.Lset (move g t₁).abelian₂ P.B.f := by
    change H.Lset (img (g * n⁻¹) t₂.abelian₂) P.B.f = H.Lset (img g t₁.abelian₂) P.B.f
    rw [hlamB]; exact Lset_img H hXB gB _

  have hio : ∀ gs, M.split = some gs →
      H.iotaGraph gs ⟨(move (g * n⁻¹) t₂).abelian₂, P.A.f, P.B.f, (move (g * n⁻¹) t₂).T,
        (move (g * n⁻¹) t₂).T'⟩ =
      H.iotaGraph gs ⟨(move g t₁).abelian₂, P.A.f, P.B.f, (move g t₁).T, (move g t₁).T'⟩ := by
    intro gs hs
    have hc := hcong (by rw [hs]; exact Option.some_ne_none _)
    ext p
    rw [iota_char H gs hs _ _ hXA hXB, iota_char H gs hs _ _ hXA hXB]
    constructor
    · rintro ⟨y', y, hy', hy, hC, rfl⟩
      obtain ⟨x, hx, hyx⟩ := (TermOver.mem_img (g * n⁻¹) t₂.abelian₂ _).1 hy
      have hy'' : (y' : V) ∈ img (g * m) t₁.abelian₂ := by rw [← hlamM]; exact hy'
      obtain ⟨x', hx', hyx'⟩ := (TermOver.mem_img (g * m) t₁.abelian₂ _).1 hy''
      rw [hΛ] at hx
      have hgx : g x = (g * n * g⁻¹) y := by
        rw [← hyx, ← LinearEquiv.mul_apply, show g * n * g⁻¹ * (g * n⁻¹) = g by group]
      have hgx' : g x' = (g * m * g⁻¹)⁻¹ y' := by
        rw [← hyx', ← LinearEquiv.mul_apply, show (g * m * g⁻¹)⁻¹ * (g * m) = g by group]
      have hxp : x ∈ H.perp (H.X t₁.f) := by
        rw [← perp_map_iff H hg, ← hXA1, hgx]; exact good_perp H hXA gA _ y.2
      have hxp' : x' ∈ H.perp (H.X t₁.f') := by
        rw [← perp_map_iff H hg, ← hXB1, hgx']; exact good_perp H hXB gB' _ y'.2
      have e1 : (y : V) - y' = (g * n⁻¹) (x - (n * m) x') := by
        rw [map_sub, hyx, ← hyx', ← LinearEquiv.mul_apply (g * n⁻¹),
          show g * n⁻¹ * (n * m) = g * m by group]
      change Cong H (img (g * n⁻¹) t₂.abelian₂) P.A.f P.B.f _ at hC
      rw [e1, cong_img H (g * n⁻¹) hXA2 hXB2, hΛ] at hC
      have hC1 := (hc x' hx' x hx hxp' hxp).2 hC
      refine ⟨⟨g x', by rw [hXB1, perp_map_iff H hg]; exact hxp'⟩,
        ⟨g x, by rw [hXA1, perp_map_iff H hg]; exact hxp⟩,
        (TermOver.mem_img g _ _).2 ⟨x', hx', rfl⟩, (TermOver.mem_img g _ _).2 ⟨x, hx, rfl⟩, ?_, ?_⟩
      · change Cong H (img g t₁.abelian₂) P.A.f P.B.f (g x - g x')
        rw [← map_sub, cong_img H g hXA1 hXB1]; exact hC1
      · refine Prod.ext (mkW_eq H _ _ ?_) (mkW_eq H _ _ ?_)
        · change (y' : V) - g x' ∈ _
          rw [hgx', ← neg_sub]; exact Submodule.neg_mem _ (gB'.2 _ y'.2)
        · change (y : V) - g x ∈ _
          rw [hgx, ← neg_sub]; exact Submodule.neg_mem _ (gA.2 _ y.2)
    · rintro ⟨y', y, hy', hy, hC, rfl⟩
      obtain ⟨x, hx, hyx⟩ := (TermOver.mem_img g t₁.abelian₂ _).1 hy
      obtain ⟨x', hx', hyx'⟩ := (TermOver.mem_img g t₁.abelian₂ _).1 hy'
      have hxp : x ∈ H.perp (H.X t₁.f) := by
        rw [← perp_map_iff H hg, ← hXA1, hyx]; exact y.2
      have hxp' : x' ∈ H.perp (H.X t₁.f') := by
        rw [← perp_map_iff H hg, ← hXB1, hyx']; exact y'.2
      change Cong H (img g t₁.abelian₂) P.A.f P.B.f _ at hC
      rw [← hyx, ← hyx', ← map_sub, cong_img H g hXA1 hXB1] at hC
      have hC2 := (hc x' hx' x hx hxp' hxp).1 hC
      rw [← hΛ, ← cong_img H (g * n⁻¹) hXA2 hXB2] at hC2
      refine ⟨⟨(g * m * g⁻¹) y', good_perp H hXB gB _ y'.2⟩,
        ⟨(g * n⁻¹ * g⁻¹) y, good_perp H hXA gA' _ y.2⟩, ?_, ?_, ?_, ?_⟩
      · change _ ∈ img (g * n⁻¹) t₂.abelian₂
        rw [hlamM]
        exact (TermOver.mem_img _ _ _).2 ⟨x', hx', by
          change (g * m) x' = (g * m * g⁻¹) (y' : V)
          rw [← hyx', ← LinearEquiv.mul_apply, show g * m * g⁻¹ * g = g * m by group]⟩
      · change _ ∈ img (g * n⁻¹) t₂.abelian₂
        exact (TermOver.mem_img _ _ _).2 ⟨x, by rw [hΛ]; exact hx, by
          change (g * n⁻¹) x = (g * n⁻¹ * g⁻¹) (y : V)
          rw [← hyx, ← LinearEquiv.mul_apply, show g * n⁻¹ * g⁻¹ * g = g * n⁻¹ by group]⟩
      · change Cong H (img (g * n⁻¹) t₂.abelian₂) P.A.f P.B.f ((g * n⁻¹ * g⁻¹) y - (g * m * g⁻¹) y')
        have e : (g * n⁻¹ * g⁻¹) (y : V) - (g * m * g⁻¹) y' = (g * n⁻¹) (x - (n * m) x') := by
          rw [← hyx, ← hyx', map_sub, ← LinearEquiv.mul_apply (g * n⁻¹ * g⁻¹),
            ← LinearEquiv.mul_apply (g * m * g⁻¹), ← LinearEquiv.mul_apply (g * n⁻¹) (n * m),
            show g * n⁻¹ * g⁻¹ * g = g * n⁻¹ by group, show g * m * g⁻¹ * g = g * m by group,
            show g * n⁻¹ * (n * m) = g * m by group]
        rw [e]; exact hC2
      · refine Prod.ext (mkW_eq H _ _ ?_) (mkW_eq H _ _ ?_)
        · change (y' : V) - (g * m * g⁻¹) y' ∈ _
          rw [← neg_sub]; exact Submodule.neg_mem _ (gB.2 _ y'.2)
        · change (y : V) - (g * n⁻¹ * g⁻¹) y ∈ _
          rw [← neg_sub]; exact Submodule.neg_mem _ (gA'.2 _ y.2)
  have hdd : d'' = d' := (TermLat.datum_of_lattice M hM H r k P hk hP).2 d'' d' _ _ hd''
    ⟨hT1, hT1', ⟨n₁, hn₁, hf₁, hΛ₁⟩, ⟨n₁', hn₁', hf₁', hΛ₁'⟩, hsp⟩ hLA hLB hio
  subst hdd
  exact ⟨g * n⁻¹, hg₂, d'', hdd', hd''⟩
end GlobalTheory.LocOver.SameDC
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
set_option maxHeartbeats 1000000
theorem solution : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Model F E), M.OK → ∀ {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) (r : ℕ), ∀ (k : ℕ) (P : FPair H r), Module.finrank E V = k + 2 * r + 1 → P.RelG (theta M) → ∀ (t₁ t₂ : Term V M r), H.IsTerm t₁ → H.IsTerm t₂ → t₂.abelian₂ = t₁.abelian₂ → t₂.T = t₁.T → t₂.T' = t₁.T' → ∀ n ∈ NU H t₁.f, ∀ m ∈ NU H t₁.f', img (n * m) t₁.abelian₂ = t₁.abelian₂ → Tri E t₁.f t₂.f → Tri E (fun b => (n * m) (t₁.f' b)) t₂.f' → (M.split ≠ none → ∀ x' ∈ t₁.abelian₂, ∀ x ∈ t₁.abelian₂, x' ∈ H.perp (H.X t₁.f') → x ∈ H.perp (H.X t₁.f) → (Cong H t₁.abelian₂ t₁.f t₁.f' (x - x') ↔ Cong H t₁.abelian₂ t₂.f t₂.f' (x - (n * m) x'))) → ∀ d : Datum P, Over P d t₁ → Over P d t₂ := by
  first | exact @GlobalTheory.LocOver.SameDC.same_datum | exact GlobalTheory.LocOver.SameDC.same_datum | (intros; apply GlobalTheory.LocOver.SameDC.same_datum <;> assumption)
