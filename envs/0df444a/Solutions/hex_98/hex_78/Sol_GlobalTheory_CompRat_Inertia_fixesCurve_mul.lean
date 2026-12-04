-- Prove2me | solution 1 for GlobalTheory.CompRat.Inertia.fixesCurve_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T16:20:43.442578+00:00
-- url     : https://prove2.me/submissions/3e5f0583-77a2-4f56-ac19-8af9c574da8e

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_d3.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsGrpPullbackOfLattice
import Definitions.hex_af.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRingEquiv
import Definitions.hex_52.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixesCurveMulCoprime
import Theorems.hex_7f.hex_f9.Thm_GlobalTheory_CompRat_Inertia_affine_sub_mem
import Theorems.hex_90.hex_b4.Thm_GlobalTheory_CompRat_Inertia_dvd_of_div_mem
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_41.hex_21.Thm_GlobalTheory_CompRat_Inertia_exists_coord
import Theorems.hex_59.hex_e1.Thm_GlobalTheory_CompRat_Inertia_exists_multiplier
import Theorems.hex_18.hex_da.Thm_GlobalTheory_CompRat_Weber_conj_add
import Theorems.hex_b7.hex_55.Thm_GlobalTheory_CompRat_Weber_conj_inj
import Theorems.hex_5e.hex_ca.Thm_GlobalTheory_CompRat_Weber_exists_conj_pt
import Theorems.hex_47.hex_41.Thm_GlobalTheory_CompRat_Weber_exists_wC_iff
import Theorems.hex_72.hex_58.Thm_GlobalTheory_CompRat_Weber_pt_eq_iff
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_c4.hex_40.Thm_GlobalTheory_EllipticHom_exists_coord
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_b8.hex_ba.Thm_GlobalTheory_MomOne_Basic_isOK_okPair
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_36.hex_37.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineX
import Theorems.hex_d6.hex_3c.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineY
import Theorems.hex_02.hex_14.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_algebraMap
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_dc.hex_75.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_apply
import Theorems.hex_e2.hex_74.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_symm_zeroOver
import Theorems.hex_4f.hex_1f.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_some
import Theorems.hex_cf.hex_a0.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_toAffineLift
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_zero
import Theorems.hex_b8.hex_fe.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_algebraMap
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_originW
import Theorems.hex_4c.hex_dc.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_originZ
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_75.hex_29.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_apply
import Theorems.hex_cc.hex_23.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_symm_zeroOver
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_some
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_toAffineLift
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_zero
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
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
open CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompRat PeriodPair
open GlobalTheory GlobalTheory.CompRat GlobalTheory.CompRat.Inertia
open GlobalTheory.CompRat.Weber
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.CompRat.Inertia
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (m n p : ℕ) (A : ValuationSubring ℂ) (τ : ℂ ≃+* ℂ), p.Prime → (p : ℂ) ∈ A.nonunits → ¬ p ∣ n → Nat.Coprime m n → 3 ≤ m / p ^ m.factorization p → FixesCurve H τ m → (∀ x : ℂ, IsAlgebraic ℚ x → x ∈ A → τ x - x ∈ A.nonunits) → FixesCurve H τ (m * n) := by
  rintro E _ _ _ H m n p A τ hp hA hn hmn h3 ⟨C, io, h, hfix⟩ hτ
  have hm0 : m ≠ 0 := by rintro rfl; simp at h3
  have hn0 : n ≠ 0 := by rintro rfl; exact hn (dvd_zero _)
  have hk : ¬ p ∣ m / p ^ m.factorization p := Nat.not_dvd_ordCompl hp hm0
  have hqk : p ^ m.factorization p * (m / p ^ m.factorization p) = m := Nat.ordProj_mul_ordCompl_eq_self m p
  generalize m / p ^ m.factorization p = k at h3 hk hqk
  generalize p ^ m.factorization p = q at hqk
  have hk0 : k ≠ 0 := by omega
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm0
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk0
  have hqk' : (q : ℂ) * k = m := by exact_mod_cast hqk
  have hOK := GlobalTheory.MomOne.Basic.isOK_okPair H.d H.d_prime.pos
  generalize GlobalTheory.MomOne.Basic.okPair H.d H.d_prime.pos = L at hOK
  have hL : ∀ x, x ∈ L.lattice ↔ ∃ s, x = wC H s := fun x => (hOK x).trans (exists_wC_iff H x).symm
  obtain ⟨c, hc⟩ := exists_multiplier C hL h
  obtain ⟨x, α, β, hα, hx, hint, hsep⟩ := exists_coord H.d_prime H.d_mod hOK hp A hA (N := k * n)
    fun hd => ((Nat.Prime.dvd_mul hp).1 hd).elim hk hn
  have hpt : ∀ z z', C.pt z = C.pt z' ↔ z - z' ∈ L.lattice := fun z z' => by rw [pt_eq_iff, hL]
  let T : ℂ → ℂ → Prop := fun z z' => C.pt z ≫ io = spMap (τ : ℂ →+* ℂ) ≫ C.pt z'
  have hm : ∀ a, T (wC H a / m) (wC H a / m) := fun a => by simpa [wC] using hfix a
  have h0 : T 0 0 := by simpa [wC] using hm 0
  have huniq : ∀ {z w z' w'}, T z z' → T w w' → z' - w' ∈ L.lattice → z - w ∈ L.lattice := fun {z w z' w'} a b e =>
    (hpt _ _).1 (conj_inj h (a.trans ((congrArg _ ((hpt _ _).2 e)).trans b.symm)))
  have hmul : ∀ {z z'}, T z z' → ∀ j : ℕ, T (j * z) (j * z') := fun {z z'} a j => by
    induction j with
    | zero => simpa using h0
    | succ j ih => simpa only [Nat.cast_succ, add_mul, one_mul] using conj_add h ih a
  have hkT : ∀ a, T (wC H a / k) (wC H a / k) := fun a => by
    have e : wC H ((q : ℤ) • a) / m = wC H a / k := by
      rw [← hqk'] at hm' ⊢
      have := left_ne_zero_of_mul hm'
      simp only [wC, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      push_cast
      field_simp
    exact e ▸ hm _
  have hkN : ∀ a, ((k * n : ℕ) : ℂ) * (wC H a / k) ∈ L.lattice := fun a => (hL _).2 ⟨(n : ℤ) • a, by
    simp only [wC, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    push_cast
    field_simp⟩
  have hnN : ∀ a, ((k * n : ℕ) : ℂ) * (wC H a / n) ∈ L.lattice := fun a => (hL _).2 ⟨(k : ℤ) • a, by
    simp only [wC, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    push_cast
    field_simp⟩
  have hnot : ∀ (j : ℤ) (z : ℂ) (b : ℤ), j = 1 ∨ j = 2 → z = wC H (j, b) / k → z ∉ L.lattice := by
    rintro j _ b hj rfl hz
    have := Int.le_of_dvd (by omega) (dvd_of_div_mem hL hk0 hz).1
    simp only at this
    omega
  have haff : ∀ z z', T z z' → z' ∉ L.lattice →
      τ (x z') = τ α * c / α * x z + (τ β - τ α * c / α * β) := fun z z' a b => by
    rw [hx, hx, map_add, map_mul, (hc z z' a b).2]
    field_simp
    ring
  generalize τ α * c / α = a at haff
  generalize τ β - a * β = b at haff
  have n₁ : wC H (1, 0) / k ∉ L.lattice := hnot 1 _ 0 (.inl rfl) rfl
  have n₂ : wC H (1, 1) / k ∉ L.lattice := hnot 1 _ 1 (.inl rfl) rfl
  have key : ∀ z z', T z z' → ((k * n : ℕ) : ℂ) * z' ∈ L.lattice → z - z' ∈ L.lattice ∨ z + z' ∈ L.lattice := by
    intro z z' t hz'
    by_cases hl : z' ∈ L.lattice
    · exact .inl (sub_mem (by simpa using huniq t h0 (by simpa using hl)) hl)
    have hz : ((k * n : ℕ) : ℂ) * z ∈ L.lattice := by simpa using huniq (hmul t (k * n)) h0 (by simpa using hz')
    have hl' := (hc z z' t hl).1
    refine hsep z z' hz hz' hl' hl ?_
    have i₁ := hint _ (hkN _) n₁
    have i₂ := hint _ (hkN _) n₂
    have e₁ := affine_sub_mem A (a := a) (b := b) (x₂ := x (wC H (1, 1) / k)) i₁.2 (hint z hz hl').2
      (fun e => (hsep _ _ (hkN _) (hkN _) n₁ n₂ e).elim (fun e' => ?_)
        (hnot 2 _ 1 (.inr rfl) (by simp only [wC]; push_cast; ring)))
      (haff _ _ (hkT _) n₁ ▸ hτ _ i₁.1 i₁.2) (haff _ _ (hkT _) n₂ ▸ hτ _ i₂.1 i₂.2)
    · have e₂ := hτ _ (hint z' hz' hl).1 (hint z' hz' hl).2
      rw [haff z z' t hl] at e₂
      rw [ValuationSubring.mem_nonunits_iff] at e₁ e₂ ⊢
      rw [show x z - x z' = (a * x z + b - x z') - (a * x z + b - x z) by ring]
      exact Valuation.map_sub_lt _ e₂ e₁
    · have e₂ : wC H (1, 0) / k - wC H (1, 1) / k = wC H (0, -1) / k := by simp only [wC]; push_cast; ring
      have := Int.le_of_dvd (by omega) (Int.dvd_neg.1 (dvd_of_div_mem hL hk0 (e₂ ▸ e')).2)
      omega
  have hnT : ∀ s, T (wC H s / n) (wC H s / n) := fun s => by
    obtain ⟨z, t⟩ := exists_conj_pt h (wC H s / n)
    suffices e : z - wC H s / n ∈ L.lattice from (congrArg (· ≫ io) ((hpt _ _).2 e)).symm.trans t
    refine (key _ _ t (hnN s)).elim id fun e => ?_
    refine (key _ _ (conj_add h t (hkT (1, 0))) (by rw [mul_add]; exact add_mem (hnN _) (hkN _))).elim
      (fun e' => by simpa using e') fun e' => ?_
    exact absurd (sub_mem e' e) (hnot 2 _ 0 (.inr rfl) (by simp only [wC]; push_cast; ring))
  refine ⟨C, io, h, fun s => ?_⟩
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 hmn
  have huv' : (u : ℂ) * m + v * n = 1 := by exact_mod_cast huv
  have e : wC H s / (m * n : ℕ) = wC H (v • s) / m + wC H (u • s) / n := by
    simp only [wC, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    push_cast
    field_simp
    linear_combination -(s.1 * 2 + s.2 * (1 + H.rt0)) * huv'
  rw [show wC H (1, 0) = 1 by simp [wC], one_mul, e]
  exact conj_add h (hm _) (hnT _)
end GlobalTheory.CompRat.Inertia
