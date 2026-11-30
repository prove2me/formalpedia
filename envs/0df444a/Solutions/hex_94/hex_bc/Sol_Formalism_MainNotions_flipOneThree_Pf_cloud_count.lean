-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.cloud_count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:11:20.899135+00:00
-- url     : https://prove2.me/submissions/b83fcb9c-71af-416a-a51b-ebf7afca6cc9

import Definitions.hex_f0.hex_4c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorsLEOfFintype
import Definitions.hex_9b.hex_ed.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_CloudCount
import Theorems.hex_fa.hex_af.Thm_Formalism_MainNotions_flipOneThree_Pf_be_pull
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e0.hex_23.Thm_Formalism_MainNotions_flipOneThree_Pf_CCL_anti_c
import Theorems.hex_3f.hex_27.Thm_Formalism_MainNotions_flipOneThree_Pf_RS_p_ne
import Theorems.hex_55.hex_0c.Thm_Formalism_MainNotions_flipOneThree_Pf_RS_p_not_unit
import Theorems.hex_7b.hex_2b.Thm_Formalism_MainNotions_flipOneThree_Pf_RS_w_ne
import Theorems.hex_20.hex_8f.Thm_Formalism_MainNotions_flipOneThree_Pf_be_Re
import Theorems.hex_c1.hex_17.Thm_Formalism_MainNotions_flipOneThree_Pf_be_mat
import Theorems.hex_70.hex_ef.Thm_Formalism_MainNotions_flipOneThree_Pf_be_smul
import Theorems.hex_9a.hex_6a.Thm_Formalism_MainNotions_flipOneThree_Pf_be_smulK_left
import Theorems.hex_37.hex_30.Thm_Formalism_MainNotions_flipOneThree_Pf_be_sum
import Theorems.hex_21.hex_55.Thm_Formalism_MainNotions_flipOneThree_Pf_be_sum_left
import Theorems.hex_ba.hex_82.Thm_Formalism_MainNotions_flipOneThree_Pf_factorsLE_of_fintype
import Theorems.hex_2e.hex_a4.Thm_Formalism_MainNotions_flipOneThree_Pf_nLeD
import Theorems.hex_66.hex_24.Thm_Formalism_MainNotions_flipOneThree_Pf_vLEO_mul
import Theorems.hex_81.hex_69.Thm_Formalism_MainNotions_flipOneThree_Pf_vLEO_pow_mul
import Theorems.hex_2d.hex_35.Thm_Formalism_MainNotions_flipOneThree_Pf_wit_of_factors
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
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames
variable {p n' : ℕ} (R : RS p n') {m : ℕ}
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (hS : LemmaSMat) (hRet : LatRetract) (hBP : BePerfect) (hD3 : DualHeightBasis)
    (H Hp lam : Fin n' → Fin (m + 1) → ℤ) (hdH : IsDominant H) (hdHp : IsDominant Hp)
    (e : Edge R.W R.Qq (m + 1)) (he : IsEdge p n' 1 e) (t c₂ c₃ : ℕ) (hc : c₃ ≤ c₂) (D₁ : ℝ) (hD : 0 ≤ D₁)
    (hDc : 4 * D₁ < c₂) (nb kk : ℕ) (io : Vsp R.Kf H →ₗ[R.Kf] Vsp R.Kf Hp)
    (U : Fin nb → Vsp R.Kf H →ₗ[R.Kf] Vsp R.Kf lam) (L : Fin nb → Vsp R.Kf lam →ₗ[R.Kf] Vsp R.Kf Hp)
    (ka : Fin nb → ℕ) (hka : ∀ b, ka b ≤ kk)
    (h24 : ∀ a b F, L a (U b F) = if a = b then ((p : R.Kf) ^ ka b) • io F else 0)
    (hiso : ∀ F, io F ∈ Re p R.ι R.σ R.w 1 Hp e ↔ F ∈ Re p R.ι R.σ R.w 1 H e)
    (hio : ∀ F ∈ CCL R H t c₂ e, io F ∈ CCL R Hp t c₂ e)
    (hU : ∀ b, ∀ F ∈ CCL R H t c₂ e, U b F ∈ CCL R lam t c₂ e)
    (hL : ∀ a, ∀ g ∈ CCL' R Hp t c₂ e, ((p : R.Kf) ^ (Ar 1 Hp - Ar 1 lam)) • (g ∘ₗ L a) ∈ CCL' R lam t c₃ e)
    (n1 n2 : ℕ) (f1 : FacL R H t c₂ e n1 D₁) (f2 : FacL R Hp t c₂ e n2 D₁) :
    ∃ r : ℕ, (n1 : ℝ) + n2 - dL R Hp ≤ r ∧ FacL R lam t c₃ e (nb * r) (2 * D₁ + kk) := by
  classical
  have : IsFractionRing R.O R.Kf := R.std.1.frac_O
  obtain ⟨x1, y1, z1, hx1, hy1, hz1, hv1, hG1⟩ := wit_of_factors R H hD f1
  obtain ⟨x2, y2, z2, hx2, hy2, hz2, hv2, hG2⟩ := wit_of_factors R Hp hD f2
  have hw0 := R.w_ne

  obtain ⟨bH, πH, -, -, -, -, hReH, -⟩ :=
    hD3 p n' R.W R.Qq R.O R.Kf R.ι R.σ R.jO R.w R.std.1 m 1 H hdH e he
  obtain ⟨bP, πP, -, -, -, -, hReP, -⟩ :=
    hD3 p n' R.W R.Qq R.O R.Kf R.ι R.σ R.jO R.w R.std.1 m 1 Hp hdHp e he
  let cH := bH.isUnitSMul (w := fun i => algebraMap R.O R.Kf R.w ^ (-order 1 H (πH i)))
    (fun i => (zpow_ne_zero _ hw0).isUnit)
  let cP := bP.isUnitSMul (w := fun i => algebraMap R.O R.Kf R.w ^ (-order 1 Hp (πP i)))
    (fun i => (zpow_ne_zero _ hw0).isUnit)
  have hcH : Submodule.span R.O (Set.range cH) = Re p R.ι R.σ R.w 1 H e := by
    rw [← hReH]
    congr 2
    funext i
    exact Module.Basis.isUnitSMul_apply _ _
  have hcP : Submodule.span R.O (Set.range cP) = Re p R.ι R.σ R.w 1 Hp e := by
    rw [← hReP]
    congr 2
    funext i
    exact Module.Basis.isUnitSMul_apply _ _
  obtain ⟨ret, hret1, hret2⟩ := hRet R.O R.Kf _ _ _ _ cH cP io (by intro F; rw [hcH, hcP]; exact hiso F)
  rw [hcH, hcP] at hret2

  let tt : Fin n1 → Module.Dual R.Kf (Vsp R.Kf Hp) := fun l => ((p : R.Kf) ^ (Ar 1 H - Ar 1 Hp)) • (y1 l ∘ₗ ret)
  have htt : ∀ F l, be p 1 Hp F (tt l) = be p 1 H (ret F) (y1 l) := fun F l => be_pull R Hp H ret (y1 l) F
  have httm : ∀ l, tt l ∈ Re' p R.ι R.σ R.w 1 Hp e := fun l =>
    ((hBP p n' R.W R.Qq R.O R.Kf R.ι R.σ R.jO R.w R.std.1 m 1 Hp hdHp e he).1 (tt l)).2 fun F hF => by
      rw [htt]
      obtain ⟨b, hb⟩ := be_Re R H e (hret2 F hF) (hy1 l).1.2
      exact ⟨b, hb.symm⟩
  have hGt : ∀ k k', be p 1 Hp (io (x1 k)) (tt k') =
      algebraMap R.O R.Kf ((z1 • (1 : Matrix (Fin n1) (Fin n1) R.O)) k k') := by
    intro k k'
    rw [htt, hret1, hG1, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  have hNint : ∀ i b, ∃ g : R.O, be p 1 Hp (io (x1 i)) (y2 b) = algebraMap R.O R.Kf g :=
    fun i b => be_Re R Hp e (hio _ (hx1 i)).1.2 (hy2 b).1.2
  choose Nm hNm using hNint
  have hBint : ∀ a l, ∃ g : R.O, be p 1 Hp (x2 a) (tt l) = algebraMap R.O R.Kf g :=
    fun a l => be_Re R Hp e (hx2 a).1.2 (httm l)
  choose Bm hBm using hBint
  obtain ⟨r, s, hrs, ⟨P, Q, hPQ⟩, ⟨P', P'', M, hPP, hblk⟩⟩ :=
    hS R.O n1 n2 z1 z2 hz1 hz2 (Matrix.of Nm) (Matrix.of Bm)
  have hz12 : z1 * z2 ≠ 0 := mul_ne_zero hz1 hz2
  have hv12 : vLEO p (z1 * z2) (2 * D₁) := by
    have := vLEO_mul hz1 hz2 hv1 hv2
    rwa [← two_mul] at this

  let Xb : Fin s ⊕ Fin n2 → Vsp R.Kf Hp :=
    Sum.elim (fun i => ∑ k, algebraMap R.O R.Kf (P' i k) • io (x1 k)) x2
  let Yb : Fin s ⊕ Fin n2 → Module.Dual R.Kf (Vsp R.Kf Hp) := Sum.elim (fun l => ∑ k, P'' k l • tt k) y2
  have hXb : ∀ i, Xb i ∈ CCL R Hp t c₂ e := by
    rintro (i | a)
    · refine Submodule.sum_mem _ fun k _ => ?_
      rw [algebraMap_smul]
      exact Submodule.smul_mem _ _ (hio _ (hx1 k))
    · exact hx2 a
  have hYb : ∀ i, Yb i ∈ Re' p R.ι R.σ R.w 1 Hp e := by
    rintro (l | b)
    · exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (httm k)
    · exact (hy2 b).1.2
  have hGb : ∀ i j, be p 1 Hp (Xb i) (Yb j) = algebraMap R.O R.Kf
      (Matrix.fromBlocks (z1 • (1 : Matrix (Fin s) (Fin s) R.O)) (P' * Matrix.of Nm) (Matrix.of Bm * P'')
        (z2 • (1 : Matrix (Fin n2) (Fin n2) R.O)) i j) := by
    rintro (i | a) (l | b)
    · show be p 1 Hp (∑ k, algebraMap R.O R.Kf (P' i k) • io (x1 k)) (∑ k, P'' k l • tt k) = _
      rw [be_mat R Hp (fun k => io (x1 k)) tt _ hGt P' P'' i l, Matrix.fromBlocks_apply₁₁]
      congr 1
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hPP]
    · show be p 1 Hp (∑ k, algebraMap R.O R.Kf (P' i k) • io (x1 k)) (y2 b) = _
      rw [be_sum_left, Matrix.fromBlocks_apply₁₂, Matrix.mul_apply, map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [hNm, map_mul, Matrix.of_apply]
    · show be p 1 Hp (x2 a) (∑ k, P'' k l • tt k) = _
      rw [be_sum, Matrix.fromBlocks_apply₂₁, Matrix.mul_apply, map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [hBm, map_mul, Matrix.of_apply]
    · show be p 1 Hp (x2 a) (y2 b) = _
      rw [hG2, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> simp
  have hbadF : FactorsLE p (be (Kf := R.Kf) p 1 Hp) (CCL R Hp t c₂ e) (Re' p R.ι R.σ R.w 1 Hp e)
      (Fintype.card (Fin s ⊕ Fin n2)) (2 * D₁) := by
    refine factorsLE_of_fintype p _ _ _ Xb (fun j => ∑ l, M l j • Yb l) hXb
      (fun j => Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hYb l)) (z1 * z2) hz12 hv12 fun i j => ?_
    rw [be_sum]
    have : ∑ l, be p 1 Hp (Xb i) (Yb l) * algebraMap R.O R.Kf (M l j) = algebraMap R.O R.Kf
        ((Matrix.fromBlocks (z1 • (1 : Matrix (Fin s) (Fin s) R.O)) (P' * Matrix.of Nm) (Matrix.of Bm * P'')
          (z2 • (1 : Matrix (Fin n2) (Fin n2) R.O)) * M) i j) := by
      rw [Matrix.mul_apply, map_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [hGb, map_mul]
    rw [this, hblk, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  have hbad : ((s + n2 : ℕ) : ℝ) ≤ dL R Hp := by
    have hcard : Fintype.card (Fin s ⊕ Fin n2) = s + n2 := by simp
    rw [hcard] at hbadF
    exact nLeD R Hp hdHp t c₂ (s + n2) (2 * D₁) (by linarith) (by linarith) e he hbadF

  refine ⟨r, ?_, ?_⟩
  · have h1 : ((r + s : ℕ) : ℝ) = n1 := by exact_mod_cast hrs
    push_cast at h1 hbad
    linarith
  let Fg : Fin r → Vsp R.Kf H := fun i => ∑ k, algebraMap R.O R.Kf (P i k) • x1 k
  let gg : Fin r → Module.Dual R.Kf (Vsp R.Kf Hp) := fun j => ∑ b, Q b j • y2 b
  have hFg : ∀ i, Fg i ∈ CCL R H t c₂ e := fun i => by
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [algebraMap_smul]
    exact Submodule.smul_mem _ _ (hx1 k)
  have hgg : ∀ j, gg j ∈ CCL' R Hp t c₂ e := fun j =>
    Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hy2 b)
  have hFgg : ∀ i j, be p 1 Hp (io (Fg i)) (gg j) = if i = j then algebraMap R.O R.Kf (z1 * z2) else 0 := by
    intro i j
    have e1 : io (Fg i) = ∑ k, algebraMap R.O R.Kf (P i k) • io (x1 k) := by
      simp only [Fg, map_sum, map_smul]
    rw [e1, be_mat R Hp (fun k => io (x1 k)) y2 (Matrix.of Nm) (fun k k' => hNm k k') P Q i j, hPQ,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  have hcardg : Fintype.card (Fin nb × Fin r) = nb * r := by simp
  rw [← hcardg]
  refine factorsLE_of_fintype p _ _ _ (fun x : Fin nb × Fin r => U x.1 (Fg x.2))
    (fun y : Fin nb × Fin r => ((p : R.O) ^ (kk - ka y.1)) •
      (((p : R.Kf) ^ (Ar 1 Hp - Ar 1 lam)) • (gg y.2 ∘ₗ L y.1)))
    (fun x => CCL_anti_c R lam hc t e (hU x.1 _ (hFg x.2)))
    (fun y => Submodule.smul_mem _ _ (hL y.1 _ (hgg y.2)))
    ((p : R.O) ^ kk * (z1 * z2)) (mul_ne_zero (pow_ne_zero _ R.p_ne) hz12)
    (vLEO_pow_mul R.p_ne R.p_not_unit hz12 kk hv12) ?_
  rintro ⟨b, i⟩ ⟨a, j⟩
  show be p 1 lam (U b (Fg i)) (((p : R.O) ^ (kk - ka a)) •
      (((p : R.Kf) ^ (Ar 1 Hp - Ar 1 lam)) • (gg j ∘ₗ L a))) = _
  rw [be_smul, be_pull, h24]
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, be_smulK_left, hFgg]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, if_pos rfl]
      simp only [map_mul, map_pow, map_natCast]
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (hka a)]
    · have : ((a, i) : Fin nb × Fin r) ≠ (a, j) := fun h => hij (Prod.mk.inj h).2
      rw [if_neg hij, if_neg this, mul_zero, mul_zero]
  · have : ((b, i) : Fin nb × Fin r) ≠ (a, j) := fun h => hab (Prod.mk.inj h).1.symm
    rw [if_neg hab, if_neg this]
    simp [be]
end Formalism.MainNotions.flipOneThree.Pf
