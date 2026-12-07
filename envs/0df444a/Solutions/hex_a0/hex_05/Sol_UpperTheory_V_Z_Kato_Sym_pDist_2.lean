-- Prove2me | solution 2 for UpperTheory.V.Z.Kato.Sym.pDist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:51:05.016843+00:00
-- url     : https://prove2.me/submissions/1a4ac539-d7a9-4710-912d-858356c7548d

import Definitions.hex_ff.hex_df.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_SymExOf
import Definitions.hex_c7.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_ExistsAlgebraicClosureLift
import Definitions.hex_2b.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_PtOfDif
import Definitions.hex_3a.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_KumCongr
import Definitions.hex_52.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_SiegelAdmissibleToRat
import Definitions.hex_aa.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_CycSpecAlt
import Definitions.hex_a9.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_SgDist
import Definitions.hex_95.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_Square
import Definitions.hex_0d.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_RtRt
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_dc.hex_75.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_apply
import Theorems.hex_e2.hex_74.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_symm_zeroOver
import Theorems.hex_4f.hex_1f.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_some
import Theorems.hex_cf.hex_a0.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_toAffineLift
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_zero
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_75.hex_29.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_apply
import Theorems.hex_cc.hex_23.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_symm_zeroOver
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
import Theorems.hex_9c.hex_95.Thm_UpperTheory_V_Z_Kato_Sym_admB
import Theorems.hex_60.hex_63.Thm_UpperTheory_V_Z_Kato_Sym_cmp
import Theorems.hex_43.hex_73.Thm_UpperTheory_V_Z_Kato_Sym_rowB
import Theorems.hex_57.hex_b9.Thm_UpperTheory_V_Z_Kato_Sym_sgB
import Theorems.hex_19.hex_13.Thm_UpperTheory_V_Z_Kato_Sym_sgDist
import Theorems.hex_a9.hex_15.Thm_UpperTheory_V_Z_Kato_Sym_sumB
import Theorems.hex_dd.hex_38.Thm_UpperTheory_V_Z_Kato_Sym_sumMv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_some
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_toAffineLift
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_zero
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt


section
noncomputable section
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4
namespace UpperTheory.V.Z.Kato.Sym
private theorem rt_rt {M : ℕ} (x : Row M) (γ δ : SL(2, ℤ)) (h : γ * δ = 1) : rt (rt x γ) δ = x := by
  unfold rt
  rw [Matrix.vecMul_vecMul, ← Matrix.map_mul, ← Matrix.SpecialLinearGroup.coe_mul, h]
  simp
end UpperTheory.V.Z.Kato.Sym
end
end

set_option autoImplicit false
noncomputable section
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Kato UpperTheory.V.Z.Kato.Sym
namespace UpperTheory.V.Z.Kato.Sym
theorem _root_.solution : PDist := by
  unfold PDist
  intro Ω _ _ _ ε X m c d k M _ _ hm hc hd hc6 hd6 hLv t w' w hsec hsym' hsym
  obtain ⟨hL, hcL, hdL⟩ := hLv
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  haveI : NeZero (k * M) := ⟨hL.ne'⟩
  have hcM : c.Coprime M := (Nat.coprime_mul_iff_right.mp hcL).2
  have hdM : d.Coprime M := (Nat.coprime_mul_iff_right.mp hdL).2
  obtain ⟨hAslR, hAgal, -⟩ := admB Ω ε X
  obtain ⟨hgrM, hokM, -, hup⟩ := rowB Ω M hM
  obtain ⟨-, -, -, hokdn, hgrdn, hrtdn, hsurj⟩ := hup k hk
  obtain ⟨hgrL, hokL, -⟩ := rowB Ω (k * M) hL
  have hinvM : ∀ (s : Gal(Ω/ℚ)) (x : Row M), gr M s (gr M s⁻¹ x) = x := by
    intro s x
    rw [← (hgrM s s⁻¹ x).1, mul_inv_cancel, (hgrM 1 1 x).2]
  have hinvL : ∀ (s : Gal(Ω/ℚ)) (x : Row (k * M)), gr (k * M) s (gr (k * M) s⁻¹ x) = x := by
    intro s x
    rw [← (hgrL s s⁻¹ x).1, mul_inv_cancel, (hgrL 1 1 x).2]
  have hnz : ∀ (x' : Row (k * M)) (x : Row M), dn k M x' = x → x ≠ 0 → x' ≠ 0 := by
    rintro x' x rfl hx rfl
    apply hx
    funext i
    simp [dn]
  have sgc := sgB Ω ε X c (k * M) hc hc6 hL hcL
  have sgd := sgB Ω ε X d (k * M) hd hd6 hL hdL
  have sgcM := sgB Ω ε X c M hc hc6 hM hcM
  have sgdM := sgB Ω ε X d M hd hd6 hM hdM
  have key : ∀ x y : Row M, Ok x y →
      (Finset.univ.filter (fun x' => dn k M x' = x)).Nonempty ∧
      (Finset.univ.filter (fun y' => dn k M y' = y)).Nonempty ∧
      ∀ x' ∈ Finset.univ.filter (fun x' => dn k M x' = x),
        ∀ y' ∈ Finset.univ.filter (fun y' => dn k M y' = y),
          IsPt X m (sg X c (k * M) x') (sg X d (k * M) y')
            (t (sg X c (k * M) x') (sg X d (k * M) y')) := by
    intro x y h
    obtain ⟨x₀, hx₀⟩ := hsurj x
    obtain ⟨y₀, hy₀⟩ := hsurj y
    refine ⟨⟨x₀, by simp [hx₀]⟩, ⟨y₀, by simp [hy₀]⟩, ?_⟩
    intro x' hx' y' hy'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx' hy'
    obtain ⟨hx0, hy0, -⟩ := hokL x' y' (hokdn x' y' (by rw [hx', hy']; exact h))
    exact (hsec _ _ (sgc x' hx0).1 (sgd y' hy0).1).1
  have hex : ∀ x y : Row M, ∃ R : Pt X m, Ok x y →
      IsSum X m (Finset.univ.filter (fun x' => dn k M x' = x))
        (Finset.univ.filter (fun y' => dn k M y' = y))
        (fun x' y' => t (sg X c (k * M) x') (sg X d (k * M) y')) R := by
    intro x y
    by_cases h : Ok x y
    · obtain ⟨R, hR⟩ := (sumB Ω ε X m hm _ _ _ _ (sg X c (k * M)) (sg X d (k * M)) _
        (key x y h).1 (key x y h).2.1 (key x y h).2.2).1
      exact ⟨R, fun _ => hR⟩
    · exact ⟨t (sg X c M x) (sg X d M y), fun h' => absurd h' h⟩
  choose Qs hQs using hex
  have hQpt : ∀ x y : Row M, Ok x y → IsPt X m (sg X c M x) (sg X d M y) (Qs x y) := by
    intro x y h
    obtain ⟨hx0, hy0, -⟩ := hokM x y h
    have hp := (sumB Ω ε X m hm _ _ _ _ (sg X c (k * M)) (sg X d (k * M)) _
      (key x y h).1 (key x y h).2.1 (key x y h).2.2).2 _ (hQs x y h)
    rwa [sgDist Ω ε X c k M hc hc6 hcL x hx0, sgDist Ω ε X d k M hd hd6 hdL y hy0] at hp
  have hfibgr : ∀ (s : Gal(Ω/ℚ)) (z : Row M),
      Set.BijOn (gr (k * M) s⁻¹) ↑(Finset.univ.filter (fun x' => dn k M x' = z))
        ↑(Finset.univ.filter (fun x' => dn k M x' = gr M s⁻¹ z)) := by
    intro s z
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hi ⊢
      rw [hgrdn, hi]
    · intro i _ j _ hij
      rw [← hinvL s i, hij, hinvL]
    · intro j hj
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hj
      refine ⟨gr (k * M) s j, ?_, ?_⟩
      · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
        rw [hgrdn, hj, hinvM]
      · have h1 := hinvL s⁻¹ j
        rwa [inv_inv] at h1
  have hQmv : ∀ (s : Gal(Ω/ℚ)) (x y : Row M), Ok x y →
      Mv X m (X.gal s) s (Qs (gr M s⁻¹ x) (gr M s⁻¹ y)) (Qs x y) (pushD X k M (w' s) x y) := by
    intro s x y h
    have h1 : Ok (gr M s⁻¹ x) (gr M s⁻¹ y) := (hokM x y h).2.2.1 s⁻¹
    obtain ⟨hx1, hy1, -⟩ := hokM _ _ h1
    have hu : ∀ i ∈ Finset.univ.filter (fun x' => dn k M x' = x),
        sg X c (k * M) i = X.gal s (sg X c (k * M) (gr (k * M) s⁻¹ i)) := by
      intro i hi
      have hm' := (hfibgr s x).1 hi
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hm'
      rw [(sgc _ (hnz _ _ hm' hx1)).2.2.1 s, hinvL]
    have hv : ∀ j ∈ Finset.univ.filter (fun y' => dn k M y' = y),
        sg X d (k * M) j = X.gal s (sg X d (k * M) (gr (k * M) s⁻¹ j)) := by
      intro j hj
      have hm' := (hfibgr s y).1 hj
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hm'
      rw [(sgd _ (hnz _ _ hm' hy1)).2.2.1 s, hinvL]
    have hf : ∀ i ∈ Finset.univ.filter (fun x' => dn k M x' = x),
        ∀ j ∈ Finset.univ.filter (fun y' => dn k M y' = y),
          Mv X m (X.gal s) s (t (sg X c (k * M) (gr (k * M) s⁻¹ i)) (sg X d (k * M) (gr (k * M) s⁻¹ j)))
            (t (sg X c (k * M) i) (sg X d (k * M) j)) (w' s i j) := by
      intro i hi j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact (hsym' s i j (hokdn i j (by rw [hi, hj]; exact h))).2
    exact sumMv Ω ε X m hm _ _ _ _ _ _ _ _ _ _ _ _ _ _ (gr (k * M) s⁻¹) (gr (k * M) s⁻¹)
      (X.gal s) s (hAgal s) (key _ _ h1).1 (key _ _ h1).2.1 (hfibgr s x) (hfibgr s y)
      (key _ _ h1).2.2 (key x y h).2.2 hu hv (hQs _ _ h1) (hQs x y h) (fun i j => w' s i j) hf
  have hfibrt : ∀ (γ : SL(2, ℤ)) (z : Row M),
      Set.BijOn (fun i : Row (k * M) => rt i γ⁻¹) ↑(Finset.univ.filter (fun x' => dn k M x' = rt z γ))
        ↑(Finset.univ.filter (fun x' => dn k M x' = z)) := by
    intro γ z
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hi ⊢
      rw [hrtdn, hi, rt_rt _ _ _ (mul_inv_cancel γ)]
    · intro i _ j _ hij
      have hij' : rt (rt i γ⁻¹) γ = rt (rt j γ⁻¹) γ := by
        simp only at hij
        rw [hij]
      rwa [rt_rt _ _ _ (inv_mul_cancel γ), rt_rt _ _ _ (inv_mul_cancel γ)] at hij'
    · intro j hj
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hj
      refine ⟨rt j γ, ?_, ?_⟩
      · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
        rw [hrtdn, hj]
      · exact rt_rt _ _ _ (mul_inv_cancel γ)
  have hQsl : ∀ (γ : SL(2, ℤ)) (x y : Row M), Ok x y →
      Mv X m (slR X (ofSL γ)) 1 (Qs x y) (Qs (rt x γ) (rt y γ)) 1 := by
    intro γ x y h
    have h1 : Ok (rt x γ) (rt y γ) := (hokM x y h).2.2.2 γ
    obtain ⟨hx0, hy0, -⟩ := hokM _ _ h
    have hu : ∀ i ∈ Finset.univ.filter (fun x' => dn k M x' = rt x γ),
        sg X c (k * M) i = slR X (ofSL γ) (sg X c (k * M) (rt i γ⁻¹)) := by
      intro i hi
      have hm' := (hfibrt γ x).1 hi
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hm'
      have e1 := (sgc _ (hnz _ _ hm' hx0)).2.1 γ
      rw [rt_rt _ _ _ (inv_mul_cancel γ)] at e1
      exact e1.symm
    have hv : ∀ j ∈ Finset.univ.filter (fun y' => dn k M y' = rt y γ),
        sg X d (k * M) j = slR X (ofSL γ) (sg X d (k * M) (rt j γ⁻¹)) := by
      intro j hj
      have hm' := (hfibrt γ y).1 hj
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hm'
      have e1 := (sgd _ (hnz _ _ hm' hy0)).2.1 γ
      rw [rt_rt _ _ _ (inv_mul_cancel γ)] at e1
      exact e1.symm
    have hf : ∀ i ∈ Finset.univ.filter (fun x' => dn k M x' = rt x γ),
        ∀ j ∈ Finset.univ.filter (fun y' => dn k M y' = rt y γ),
          Mv X m (slR X (ofSL γ)) 1 (t (sg X c (k * M) (rt i γ⁻¹)) (sg X d (k * M) (rt j γ⁻¹)))
            (t (sg X c (k * M) i) (sg X d (k * M) j)) ((fun _ _ => (1 : X.Kˣ)) i j) := by
      intro i hi j hj
      have hi' := (hfibrt γ x).1 hi
      have hj' := (hfibrt γ y).1 hj
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hi' hj'
      have hi0 := hnz _ _ hi' hx0
      have hj0 := hnz _ _ hj' hy0
      have e := ((hsec _ _ (sgc _ hi0).1 (sgd _ hj0).1).2 γ)
      rw [(sgc _ hi0).2.1 γ, (sgd _ hj0).2.1 γ, rt_rt _ _ _ (inv_mul_cancel γ),
        rt_rt _ _ _ (inv_mul_cancel γ)] at e
      exact e
    have e := sumMv Ω ε X m hm _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun i : Row (k * M) => rt i γ⁻¹) (fun i : Row (k * M) => rt i γ⁻¹)
      (slR X (ofSL γ)) 1 (hAslR _) (key x y h).1 (key x y h).2.1 (hfibrt γ x) (hfibrt γ y)
      (key x y h).2.2 (key _ _ h1).2.2 hu hv (hQs x y h) (hQs _ _ h1) (fun _ _ => (1 : X.Kˣ)) hf
    simpa only [Finset.prod_const_one] using e
  obtain ⟨a, hcob, ha⟩ := cmp Ω ε X m M hm hM (sg X c M) (sg X d M) Qs
    (fun x y => t (sg X c M x) (sg X d M y)) (fun s => pushD X k M (w' s)) w
    (fun x y h => by
      obtain ⟨hx0, hy0, -⟩ := hokM x y h
      exact ⟨hQpt x y h, (hsec _ _ (sgcM x hx0).1 (sgdM y hy0).1).1⟩)
    (fun s x y h => by
      have h1 : Ok (gr M s⁻¹ x) (gr M s⁻¹ y) := (hokM x y h).2.2.1 s⁻¹
      obtain ⟨hx1, hy1, -⟩ := hokM _ _ h1
      refine ⟨?_, ?_, hQmv s x y h, (hsym s x y h).2⟩
      · rw [(sgcM _ hx1).2.2.1 s, hinvM]
      · rw [(sgdM _ hy1).2.2.1 s, hinvM])
  refine ⟨a, fun x y h => ⟨(ha x y h).1, fun γ => ?_⟩, hcob⟩
  obtain ⟨hx0, hy0, -⟩ := hokM x y h
  have hT : Mv X m (slR X (ofSL γ)) 1 (t (sg X c M x) (sg X d M y))
      (t (sg X c M (rt x γ)) (sg X d M (rt y γ))) 1 := by
    have e := (hsec _ _ (sgcM x hx0).1 (sgdM y hy0).1).2 γ
    rwa [(sgcM x hx0).2.1 γ, (sgdM y hy0).2.1 γ] at e
  exact (ha x y h).2 (slR X (ofSL γ)) (rt x γ) (rt y γ) (hAslR _) ((hokM x y h).2.2.2 γ)
    ((sgcM x hx0).2.1 γ) ((sgdM y hy0).2.1 γ) (hQsl γ x y h) hT
end UpperTheory.V.Z.Kato.Sym
