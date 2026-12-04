-- Prove2me | solution 1 for Formalism.L2.Col.stabilizer_eq_scalar_mul_permMatrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T19:48:29.787364+00:00
-- url     : https://prove2.me/submissions/d3f22fc2-f643-43f1-9651-969fa59d35a9

import Mathlib
import Definitions.hex_ba.hex_1d.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceCoordsX
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
import Definitions.hex_26.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PDetAll
import Definitions.hex_45.hex_cc.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceNonzeroXOfRegular
import Theorems.hex_38.hex_e4.Thm_Formalism_L2_Col_perm_lt_iff_lt
import Theorems.hex_f1.hex_fe.Thm_Formalism_L2_Col_conj_nilpotent_scalar_relation
import Theorems.hex_f9.hex_8c.Thm_Formalism_L2_Col_permutation_commutes_nilpotent
import Theorems.hex_4a.hex_25.Thm_Formalism_L2_Col_normOne_mul
import Theorems.hex_9d.hex_8e.Thm_Formalism_L2_Col_normOne_conj
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_d4.hex_2c.Thm_Formalism_L2_Col_mem_btG
import Theorems.hex_8d.hex_bf.Thm_Formalism_L2_Col_mul_pM_apply
import Theorems.hex_83.hex_8f.Thm_Formalism_L2_Col_nz_exists_inv
import Theorems.hex_49.hex_4e.Thm_Formalism_L2_Col_nz_monomial
import Theorems.hex_6c.hex_19.Thm_Formalism_L2_Col_nz_perm_of_le
import Theorems.hex_eb.hex_f4.Thm_Formalism_L2_Col_nz_root_one
import Theorems.hex_6f.hex_15.Thm_Formalism_L2_Col_nz_stab
import Theorems.hex_6a.hex_d1.Thm_Formalism_L2_Col_nz_ufGL_apply
import Theorems.hex_6a.hex_8c.Thm_Formalism_L2_Col_nz_unit_notMem
import Theorems.hex_0d.hex_4e.Thm_Formalism_L2_Col_nz_unitary
import Theorems.hex_e1.hex_83.Thm_Formalism_L2_Col_pM_mul_apply
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {X : Fields} {n : ℕ} [NeZero n] {SG : Finset (HeightOneSpectrum (𝓞 X.E))}
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (pos : Equiv.Perm (Fin n)) {r : ℕ} (bl : List ℕ) (hr : 0 < r) (hn : r < n)
    (c : Fin n → 𝓞 X.E) (w1 w2 : SG) (hne : w2 ≠ w1) (hc0 : ∀ i : Fin n, i.val < r → c i ∉ w1.1.asIdeal)
    (hc : ∀ i i' : Fin n, i.val < r → i'.val < r → ∀ z : 𝓞 X.E, star ((z : 𝓞 X.E) : X.E) * ((z : 𝓞 X.E) : X.E) = 1 →
      c i' - z * c i ∈ w1.1.asIdeal → i' = i)
    {g1 : ℕ} (hg1 : g1.Prime) (hgw1 : (g1 : 𝓞 X.E) ∈ w1.1.asIdeal) (hb1 : 2 * X.f + 1 < g1)
    (γ : UF X.E n) (h : GLG X.E n SG) (h2 : h w2 ∈ blockUT n _ r bl) (h1 : h w1 ∈ blockUT n _ r bl)
    (e : (γ, h) • nzPt (v0Fr pos r c w1) = nzPt (v0Fr pos r c w1)) :
    ∃ (z : 𝓞 X.E) (s : Equiv.Perm (Fin n)), star ((z : 𝓞 X.E) : X.E) * ((z : 𝓞 X.E) : X.E) = 1 ∧
      (∀ b : Fin n, b.val < r → s b = b) ∧ (∀ b : Fin n, coarse r bl (s b).val = coarse r bl b.val) ∧
      (∀ i j : Fin n, ((ufGL X.E n γ : GL (Fin n) X.E) : Matrix (Fin n) (Fin n) X.E) i j =
        if i = (pos * s * pos⁻¹) j then algebraMap (𝓞 X.E) X.E z else 0) ∧
      ∀ (w : SG) (i j : Fin n), ((h w : GL (Fin n) _) : Matrix (Fin n) (Fin n) _) i j =
        if i = s j then Ideal.Quotient.mk w.1.asIdeal z else 0 := by
  have : w1.1.asIdeal.IsPrime := w1.1.isPrime
  obtain ⟨G, hG, hh⟩ := nz_stab _ γ h e
  obtain ⟨s0, hs1, hs2⟩ := nz_monomial hX.conjE G (nz_unitary γ G hG)
  set s : Equiv.Perm (Fin n) := pos⁻¹ * s0 * pos with hs
  have hsa : ∀ a b : Fin n, a = s b ↔ pos a = s0 (pos b) := by
    intro a b
    rw [hs, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.eq_inv_iff_eq]
  set z : Fin n → 𝓞 X.E := fun b => G (s0 (pos b)) (pos b) with hz
  have hzu : ∀ b, star ((z b : 𝓞 X.E) : X.E) * ((z b : 𝓞 X.E) : X.E) = 1 := fun b => hs1 (pos b)
  have hGz : ∀ a b, G (pos a) (pos b) = if a = s b then z b else 0 := by
    intro a b
    by_cases hab : a = s b
    · rw [if_pos hab, hz]
      show G (pos a) (pos b) = G (s0 (pos b)) (pos b)
      rw [(hsa a b).mp hab]
    · rw [if_neg hab]
      exact hs2 _ _ fun hc => hab ((hsa a b).mpr hc)
  let Gh : ∀ w : SG, GL (Fin n) (𝓞 X.E ⧸ w.1.asIdeal) := fun w =>
    permGL _ pos⁻¹ * ((v0Fr pos r c w1 w)⁻¹ * h w * v0Fr pos r c w1 w) * (permGL _ pos⁻¹)⁻¹
  have hGh : ∀ (w : SG) (a b : Fin n), (Gh w).1 a b = if a = s b then Ideal.Quotient.mk w.1.asIdeal (z b) else 0 := by
    intro w a b
    have e1 : ((v0Fr pos r c w1 w)⁻¹ * h w * v0Fr pos r c w1 w).1 = G.map (Ideal.Quotient.mk w.1.asIdeal) := by
      rw [mul_assoc, Units.val_mul, Units.val_mul, hh w, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    have e2 : (Gh w).1 = pM _ pos⁻¹ * G.map (Ideal.Quotient.mk w.1.asIdeal) * pM _ pos := by
      show (permGL _ pos⁻¹ * ((v0Fr pos r c w1 w)⁻¹ * h w * v0Fr pos r c w1 w) * (permGL _ pos⁻¹)⁻¹).1 = _
      rw [Units.val_mul, Units.val_mul, e1, ← map_inv, inv_inv]
      rfl
    rw [e2, mul_pM_apply, pM_mul_apply, inv_inv, Matrix.map_apply, hGz]
    split_ifs <;> simp
  have hGhw : ∀ w : SG, w ≠ w1 → Gh w = h w := by
    intro w hw
    show permGL _ pos⁻¹ * ((v0Fr pos r c w1 w)⁻¹ * h w * v0Fr pos r c w1 w) * (permGL _ pos⁻¹)⁻¹ = h w
    have : v0Fr (X := X) pos r c w1 w = permGL _ pos⁻¹ := if_neg hw
    rw [this]
    group
  have hne0 : ∀ (w : SG) (b : Fin n), Ideal.Quotient.mk w.1.asIdeal (z b) ≠ 0 := fun w b hc =>
    nz_unit_notMem (hzu b) w.1 (Ideal.Quotient.eq_zero_iff_mem.mp hc)
  have hco : ∀ b : Fin n, coarse r bl (s b).val = coarse r bl b.val := by
    intro b
    refine nz_perm_of_le (φ := fun b : Fin n => coarse r bl b.val) s (fun b => ?_) b
    by_contra hcon
    have h0 := mem_btG.mp h2 (s b) b (Nat.lt_of_not_le hcon)
    rw [← hGhw w2 hne, hGh, if_pos rfl] at h0
    exact hne0 w2 b h0
  have hA : v0A _ r (fun b => Ideal.Quotient.mk w1.1.asIdeal (c b)) * h w1 =
      Gh w1 * v0A _ r (fun b => Ideal.Quotient.mk w1.1.asIdeal (c b)) := by
    show _ = permGL _ pos⁻¹ * ((v0Fr pos r c w1 w1)⁻¹ * h w1 * v0Fr pos r c w1 w1) * (permGL _ pos⁻¹)⁻¹ * _
    have : v0Fr (X := X) pos r c w1 w1 =
        (v0A _ r fun b => Ideal.Quotient.mk w1.1.asIdeal (c b))⁻¹ * permGL _ pos⁻¹ := if_pos rfl
    rw [this]
    group
  set Q := Ideal.Quotient.mk w1.1.asIdeal with hQ
  have key : ∀ a i : Fin n, r ≤ a.val → i.val < r → Q (c (s i)) * Q (z i) = Q (z (s⁻¹ a)) * Q (c i) :=
    fun a i ha hi => conj_nilpotent_scalar_relation (fun b => Q (c b)) s (fun b => Q (z b)) hco (Gh w1).1 (hGh w1) (h w1) h1
      (by rw [← Units.val_mul, ← Units.val_mul, hA]) a i ha hi
  have hci : ∀ i : Fin n, i.val < r → Q (c i) ≠ 0 := fun i hi h0 => hc0 i hi (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  let i0 : Fin n := ⟨0, lt_trans hr hn⟩
  let a0 : Fin n := ⟨r, hn⟩
  have hi0 : i0.val < r := hr
  have ha0 : r ≤ a0.val := le_refl r
  have hzb : ∀ b : Fin n, r ≤ b.val → Q (z b) = Q (z (s⁻¹ a0)) := by
    intro b hb
    have hsb : r ≤ (s b).val := Nat.not_lt.mp fun hc => absurd ((perm_lt_iff_lt s hco b).mp hc) (Nat.not_lt.mpr hb)
    have k1 := key (s b) i0 hsb hi0
    have k2 := key a0 i0 ha0 hi0
    rw [show s⁻¹ (s b) = b by simp] at k1
    exact mul_right_cancel₀ (hci i0 hi0) (k1.symm.trans k2)
  have hsi : ∀ i : Fin n, i.val < r → s i = i := by
    intro i hi
    obtain ⟨zi', hzi', hzi'c⟩ := nz_exists_inv (hzu i)
    have k := key a0 i ha0 hi
    refine hc i (s i) hi ((perm_lt_iff_lt s hco i).mpr hi) (z (s⁻¹ a0) * zi')
      (normOne_mul (hzu _) (normOne_conj (hzu i) hzi'c)) ?_
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_mul]
    have hq : Q zi' * Q (z i) = 1 := by rw [← map_mul, hzi', map_one]
    linear_combination (Q zi') * k - (Q (c (s i))) * hq
  have hzi : ∀ i : Fin n, i.val < r → Q (z i) = Q (z (s⁻¹ a0)) := by
    intro i hi
    have k := key a0 i ha0 hi
    rw [hsi i hi, mul_comm (Q (z (s⁻¹ a0)))] at k
    exact mul_left_cancel₀ (hci i hi) k
  have hQall : ∀ b : Fin n, Q (z b) = Q (z (s⁻¹ a0)) := fun b =>
    if hb : b.val < r then hzi b hb else hzb b (Nat.not_lt.mp hb)
  set Z := z (s⁻¹ a0) with hZ
  have hzall : ∀ b : Fin n, z b = Z := by
    intro b
    obtain ⟨Z', hZ', hZ'c⟩ := nz_exists_inv (hzu (s⁻¹ a0))
    have h1' : z b * Z' = 1 :=
      nz_root_one hX w1.1 hg1 hgw1 hb1 (normOne_mul (hzu b) (normOne_conj (hzu _) hZ'c))
        (by rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, ← hQ, hQall b, ← map_mul, mul_comm, hZ', map_one, sub_self])
    calc z b = z b * Z' * Z := by rw [mul_assoc, hZ', mul_one]
      _ = Z := by rw [h1', one_mul]
  have hGp : ∀ (w : SG) (a b : Fin n), (Gh w).1 a b = if a = s b then Ideal.Quotient.mk w.1.asIdeal Z else 0 :=
    fun w a b => by rw [hGh, hzall]
  have hGw1 : Gh w1 = h w1 := by
    have hcm : Gh w1 * v0A _ r (fun b => Q (c b)) = v0A _ r (fun b => Q (c b)) * Gh w1 := by
      have hGm : (Gh w1).1 = Q Z • pM _ s := by
        ext a b
        rw [hGp, Matrix.smul_apply, pM_apply, smul_eq_mul]
        split_ifs <;> simp [hQ]
      apply Units.ext
      show (Gh w1).1 * (v0A _ r (fun b => Q (c b))).1 = (v0A _ r (fun b => Q (c b))).1 * (Gh w1).1
      rw [hGm]
      exact permutation_commutes_nilpotent _ s hsi _
    exact (mul_left_cancel (hA.trans hcm)).symm
  refine ⟨Z, s, hzu _, hsi, hco, fun i j => ?_, fun w i j => ?_⟩
  · rw [nz_ufGL_apply, ← hG]
    have h3 := hGz (pos⁻¹ i) (pos⁻¹ j)
    rw [show pos (pos⁻¹ i) = i by simp, show pos (pos⁻¹ j) = j by simp, hzall] at h3
    rw [h3]
    have h4 : pos⁻¹ i = s (pos⁻¹ j) ↔ i = (pos * s * pos⁻¹) j := by
      show pos⁻¹ i = s (pos⁻¹ j) ↔ i = pos (s (pos⁻¹ j))
      exact Equiv.Perm.inv_eq_iff_eq
    by_cases h5 : pos⁻¹ i = s (pos⁻¹ j)
    · rw [if_pos h5, if_pos (h4.mp h5)]
    · rw [if_neg h5, if_neg (fun hc => h5 (h4.mpr hc)), map_zero]
  · by_cases hw : w = w1
    · subst hw
      rw [← hGw1, hGp]
    · rw [← hGhw w hw, hGp]
end Formalism.L2.Col
