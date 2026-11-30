-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HT.dlog_lagrangian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:21:49.470993+00:00
-- url     : https://prove2.me/submissions/54736b96-d4b8-4a07-a3bb-cf57bc4f8f9d

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_bc.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DvdMulOfGroupLikeVal
import Definitions.hex_64.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TateMapDualHomBidual
import Theorems.hex_d3.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_HT_Lagr_finrank_range_add_ker
import Theorems.hex_14.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_HT_Lagr_le_of_finrank
import Theorems.hex_c3.hex_f9.Thm_GlobalTheory_CompanionTheory_Ar_HT_Lagr_tateMap_dualHom_bidual
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_42.hex_b0.Thm_GlobalTheory_CompanionTheory_Ar_HT_coker_dlog_killed
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange
import Theorems.hex_b9.hex_dd.Thm_GlobalTheory_PDivGroup_dlog_tateMap
import Theorems.hex_8b.hex_2a.Thm_GlobalTheory_PDivGroup_finite_tate
import Theorems.hex_22.hex_6e.Thm_GlobalTheory_PDivGroup_finrank_tate
import Theorems.hex_64.hex_aa.Thm_GlobalTheory_PDivGroup_free_tate
import Theorems.hex_92.hex_49.Thm_GlobalTheory_PDivGroup_hodgeTate_apply
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_db.hex_61.Thm_GlobalTheory_PDivGroup_tateLevel_apply
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PDivGroup.tateLevel_apply
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt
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
open CategoryTheory TensorProduct GlobalTheory GlobalTheory.PDivGroup WithConv
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT
open AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField GlobalTheory.CompanionTheory.Ar
  GlobalTheory.CompanionTheory.Ar.BT ReciprocityTheory.ChartRestriction.G.Semi Lagr
namespace GlobalTheory.CompanionTheory.Ar.HT
theorem _root_.solution : FarguesHodgeTate → ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [IsDomain O] [Algebra O C] (hv : v.Integers O) (hp : v (p : C) < 1) (hO : IsAdicComplete (Ideal.span {(p : O)}) O) [Algebra ℤ_[p] O] (G : PDivGroup p O) [Module.Free O G.omega] [Module.Finite O G.omega] (lam : G ⟶ G.dual) (ζ : ℕ → O) (h0 : ζ 0 = 1) (h : ∀ n, ζ (n + 1) ^ p = ζ n) (B : O ⊗[ℤ_[p]] G.Tate →ₗ[O] O ⊗[ℤ_[p]] G.Tate →ₗ[O] O) (κ : O), ζ 1 ≠ 1 → IsHTConst v p κ → Function.Bijective (tateMap G G.dual O lam) → 2 * Module.finrank O G.omega = G.height → (∀ x y : G.Tate, ∃ a : ℤ_[p], pairing G O y (tateMap G G.dual O lam x) = a • muTate O ζ h0 h ∧ B (1 ⊗ₜ x) (1 ⊗ₜ y) = algebraMap ℤ_[p] O a) → (∀ x, B x x = 0) → (∀ w : G.omega, κ • w ∈ LinearMap.range (dlogLinear G ∘ₗ (tateMap G G.dual O lam).baseChange O)) ∧ ∀ x, (dlogLinear G ∘ₗ (tateMap G G.dual O lam).baseChange O) x = 0 ↔ ∀ y, (dlogLinear G ∘ₗ (tateMap G G.dual O lam).baseChange O) y = 0 → B x y = 0 := by
  intro hF p _ C _ _ _ v O _ _ _ hv hp hO _ G _ _ lam ζ h0 h B κ hζ hκ hbij hdim hB halt
  have hpp : p.Prime := Fact.out
  have : IsIntegrallyClosedIn O C := isIntegrallyClosedIn_iff.2
    ⟨hv.hom_inj, fun hx => hv.exists_of_le_one (hv.mem_of_integral hx)⟩
  have := G.finite_tate C
  have := G.free_tate C
  have hp0 : (p : O) ≠ 0 := fun h => by
    have h5 : algebraMap O C (p : O) = 0 := by rw [h, map_zero]
    rw [map_natCast] at h5
    exact Nat.cast_ne_zero.2 hpp.ne_zero h5
  have hκ0 : κ ≠ 0 := fun h => hκ.1 (by rw [h, map_zero])
  have hskew : ∀ x y, B x y = - B y x := fun x y => by
    have h1 := halt (x + y)
    simp only [map_add, LinearMap.add_apply, halt, zero_add, add_zero] at h1
    exact eq_neg_of_add_eq_zero_right h1
  let e : G.Tate ≃ₗ[ℤ_[p]] G.dual.Tate := LinearEquiv.ofBijective _ hbij
  let L : O ⊗[ℤ_[p]] G.Tate ≃ₗ[O] O ⊗[ℤ_[p]] G.dual.Tate := e.baseChange ℤ_[p] O _ _
  have hL : ∀ x, (tateMap G G.dual O lam).baseChange O x = L x := fun _ => rfl
  set f := dlogLinear G ∘ₗ (tateMap G G.dual O lam).baseChange O with hf
  have hfL : ∀ x, f x = dlogLinear G (L x) := fun _ => rfl
  have hcoker : ∀ w : G.omega, κ • w ∈ LinearMap.range f := fun w => by
    obtain ⟨u, hu⟩ := coker_dlog_killed p C v O hv hp hO G κ hκ.2 w
    exact ⟨L.symm u, by rw [hfL, L.apply_symm_apply, hu]⟩
  refine ⟨hcoker, ?_⟩

  let B' : O ⊗[ℤ_[p]] G.Tate →ₗ[O] O ⊗[ℤ_[p]] G.dual.Tate →ₗ[O] O :=
    (B ∘ₗ L.symm.toLinearMap).flip
  have hB' : ∀ (x : G.Tate) (χ : G.dual.Tate), ∃ a : ℤ_[p],
      pairing G O x χ = a • muTate O ζ h0 h ∧ B' (1 ⊗ₜ x) (1 ⊗ₜ χ) = algebraMap ℤ_[p] O a := by
    intro x χ
    obtain ⟨z, rfl⟩ := hbij.2 χ
    obtain ⟨a, ha, hb⟩ := hB z x
    refine ⟨a, ha, ?_⟩
    have h1 : L.symm (1 ⊗ₜ tateMap G G.dual O lam z) = 1 ⊗ₜ z := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    change B (L.symm _) _ = _
    rw [h1, hb]
  have hN : ∀ x, x ∈ LinearMap.ker (hodgeTateLinear G) ↔
      ∀ y ∈ LinearMap.ker f, B x y = 0 := by
    intro x
    rw [LinearMap.mem_ker, (hF p C v O hv hp hO G).2 ζ h0 h hζ B' hB' x]
    constructor
    · intro hx y hy
      have h1 := hx (L y) hy
      have h2 : B y x = 0 := by
        have : B' x (L y) = B y x := by
          change B (L.symm (L y)) x = _
          rw [L.symm_apply_apply]
        rwa [this] at h1
      rw [hskew, h2, neg_zero]
    · intro hx y hy
      have h1 := hx (L.symm y) (by
        rw [LinearMap.mem_ker, hfL, L.apply_symm_apply]
        exact hy)
      change B (L.symm y) x = 0
      rw [hskew, h1, neg_zero]

  have hkey : ∀ x, omegaMap G G.dual lam (hodgeTateLinear G x) = - f x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, neg_add]
    | tmul c t =>
      have h1 : omegaMap G G.dual lam (hodgeTate G t) = - dlog G (tateMap G G.dual O lam t) := by
        rw [hodgeTate_apply, ← dlog_tateMap,
          tateMap_dualHom_bidual C hp0 G lam (muTate O ζ h0 h) B hB hskew, map_neg]
      have h2 : f (c ⊗ₜ t) = c • dlog G (tateMap G G.dual O lam t) := rfl
      rw [hodgeTateLinear_tmul, map_smul, h1, h2, smul_neg]
  have hNW : LinearMap.ker (hodgeTateLinear G) ≤ LinearMap.ker f := fun x hx => by
    have h1 := hkey x
    rw [LinearMap.mem_ker.1 hx, map_zero] at h1
    exact LinearMap.mem_ker.2 (neg_eq_zero.1 h1.symm)

  have hM : Module.finrank O (O ⊗[ℤ_[p]] G.Tate) = G.height := by
    rw [Module.finrank_baseChange, G.finrank_tate C]
  let g : G.omega →ₗ[O] LinearMap.range f :=
    LinearMap.codRestrict _ (κ • LinearMap.id) hcoker
  have hg : Function.Injective g := fun a b hab => by
    have h1 : κ • a = κ • b := congrArg Subtype.val hab
    exact smul_right_injective _ hκ0 h1
  have h1 := LinearMap.finrank_le_finrank_of_injective hg
  have h2 := (finrank_range_add_ker f).trans hM
  have h3 : 2 * Module.finrank O (LinearMap.ker f) ≤ G.height := by
    omega
  have hWN := le_of_finrank B (LinearMap.ker f) _ hN hNW (h3.trans_eq hM.symm)
  intro x
  constructor
  · intro hx y hy
    exact (hN x).1 (hWN hx) y hy
  · intro hx
    exact hNW ((hN x).2 hx)
end GlobalTheory.CompanionTheory.Ar.HT
