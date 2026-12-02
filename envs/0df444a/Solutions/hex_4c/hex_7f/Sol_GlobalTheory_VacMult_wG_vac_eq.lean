-- Prove2me | solution 1 for GlobalTheory.VacMult.wG_vac_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T12:14:49.76254+00:00
-- url     : https://prove2.me/submissions/a14cf933-b3c5-4858-a66d-6ec930845207

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_75.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PeriodCoordinateThetaOfSignedHeisenbergVacuumStatement
import Definitions.hex_b3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilActionPreservesThetaAndInnerProduct
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_be.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariant
import Definitions.hex_65.hex_31.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdmissibleIndicatorFunctions
import Definitions.hex_50.hex_85.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeDatumOfSelfDualLattice
import Definitions.hex_9a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HostGeneratorPowFourTraceNormModEight
import Definitions.hex_d4.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CmUnitPowFourIdempotentModEight
import Definitions.hex_df.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ThetaSqTransformLevelEight
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RatioSqEqDetJAut
import Definitions.hex_11.hex_47.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ChangeOfNormalisation
import Definitions.hex_cb.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_RealPlaceEmbeddings
import Definitions.hex_a4.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_VacuumMultiplierTrivialPrincipalCongruence
import Theorems.hex_6a.hex_47.Thm_GlobalTheory_VacMult_scalar_eq_one
import Theorems.hex_5f.hex_cc.Thm_GlobalTheory_VacMult_hostHalfRoot_add_conj_eq_one
import Theorems.hex_f4.hex_0b.Thm_GlobalTheory_AdaptedDet_blocks_det_mod_eight
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_61.hex_ba.Thm_GlobalTheory_LatticeDatum_exists_datum_of_selfDual
import Theorems.hex_f4.hex_09.Thm_GlobalTheory_PeriodChange_period_change
import Theorems.hex_d9.hex_c8.Thm_GlobalTheory_SW_Base_stdL_mem_Vset
import Theorems.hex_b5.hex_75.Thm_GlobalTheory_SW_IsUn_lact_mem
import Theorems.hex_58.hex_38.Thm_GlobalTheory_SW_RecSum_inv_mulVec
import Theorems.hex_b8.hex_51.Thm_GlobalTheory_SW_RecSum_isVac_wG
import Theorems.hex_27.hex_94.Thm_GlobalTheory_SW_TensLat_span_of_selfD
import Theorems.hex_b8.hex_64.Thm_GlobalTheory_SW_TensVac_vacua
import Theorems.hex_dc.hex_6d.Thm_GlobalTheory_SW_UnAct_exists_mem_dom
import Theorems.hex_f5.hex_0e.Thm_GlobalTheory_SW_UnAct_thA_smul
import Theorems.hex_0b.hex_81.Thm_GlobalTheory_SW_gl_mulVec_inv_mulVec
import Theorems.hex_c5.hex_3b.Thm_GlobalTheory_SW_stdL_mem_Vset
import Theorems.hex_1c.hex_f0.Thm_GlobalTheory_SW_wG_laws
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_ab.hex_42.Thm_GlobalTheory_T_periodCoordinateTheta_of_signedHeisenbergVacuum
import Theorems.hex_7d.hex_7b.Thm_GlobalTheory_ThFr_per_lact
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_cd.hex_03.Thm_GlobalTheory_exists_symplectic_basis_adapted_mod_eight
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_f0.hex_46.Thm_GlobalTheory_mem_siegelUpperCoords
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_11.hex_ec.Thm_GlobalTheory_riemannThetaJointForm_apply
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_f7.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_FD_RealPlaceEmbeddings_two_card_Psi
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.mem_siegelUpperCoords
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.riemannThetaJointForm_apply
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero



set_option autoImplicit false
open GlobalTheory GlobalTheory.VacMult
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
namespace GlobalTheory.VacMult
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (g : ℕ) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (n : ℕ), IsSympl X bas → Even n → ∀ (H : Host E) (Dw : Datum H) (φ : Dw.La →ₗ[𝓞 E] (Fin r → E)), r = Dw.p + Dw.q → Function.Injective φ → Submodule.span E (Set.range φ) = ⊤ → (∀ a b, ((Dw.EF a b : ℤ) : ℚ) = EF X (φ a) (φ b)) → ∀ L : Lt E r, SelfD X L → ∀ (M : ℕ), 3 ≤ M → ∀ ga : GL (Fin r) E, IsUn X ga → mapL ga L = L → (∀ u ∈ L, ∃ u' ∈ L, (ga : Matrix (Fin r) (Fin r) E) *ᵥ u = u + M • u') → ∀ v : TF n g, IsVac X bas (H.w0 : E) (tens (stdL E n) L) v → wG X bas idx ga v = v := by
  intro E _ _ _ r X g bas idx n hs hn H Dw φ hr hφi hφs hφE L hL M hM ga hga hgL hgM v hv
  have hw : IsIntegral ℤ (H.w0 : E) := H.w0.isIntegral_coe
  have hw' := hostHalfRoot_add_conj_eq_one H
  have hξ : cc (-(X.κ0 / 2)) = -(-(X.κ0 / 2)) := by
    have h1 : IsCMField.complexConj E X.ξ0 = -X.ξ0 := X.ξ0_im
    rcases X.κ0_xi with h | h <;> simp [cc, h, h1, neg_div]
  obtain ⟨D, ψ, hp, hq, hψL, hψi, -, -, -, hψE⟩ := LatticeDatum.exists_datum_of_selfDual E H Dw r
    (-(X.κ0 / 2)) X.Gm φ L hξ ⟨hφi, hφs, X.Gm_herm, X.Gm_det, hφE⟩ hL.1 (TensLat.span_of_selfD X hL)
    (fun u => (hL.2 u).symm)
  replace hψE : ∀ a b, ((D.EF a b : ℤ) : ℚ) = EF X (ψ a) (ψ b) := hψE
  have hg : g = Module.finrank ℚ E / 2 * (D.p + D.q) := by
    have h1 := Fintype.card_congr idx
    have h2 := RealPlaceEmbeddings.two_card_Psi X
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h1
    rw [hp, hq, ← hr, ← h2, h1, Nat.mul_div_cancel_left _ two_pos]
  obtain ⟨bs, hbs, hb8⟩ := exists_symplectic_basis_adapted_mod_eight E H D g hg
  have hmem : ∀ u, u ∈ L ↔ ∃ a, ψ a = u := fun u => by rw [← hψL]; rfl
  let gi : Matrix (Fin r) (Fin r) E := ((ga⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E)
  have hgi : ∀ u, (ga : Matrix (Fin r) (Fin r) E) *ᵥ gi *ᵥ u = u := gl_mulVec_inv_mulVec ga
  have hig : ∀ u, gi *ᵥ (ga : Matrix (Fin r) (Fin r) E) *ᵥ u = u := RecSum.inv_mulVec ga
  have hgaL : ∀ u ∈ L, (ga : Matrix (Fin r) (Fin r) E) *ᵥ u ∈ L := fun u hu => by
    rw [← hgL]
    exact ⟨u, hu, rfl⟩
  have hgiL : ∀ u ∈ L, gi *ᵥ u ∈ L := fun u hu => by
    rw [← hgL] at hu
    obtain ⟨u', hu', rfl⟩ := hu
    exact (hig u').symm ▸ hu'
  obtain ⟨gam, hgam⟩ : ∃ gam : D.La ≃ₗ[𝓞 E] D.La, ∀ a, ψ (gam a) = gi *ᵥ ψ a := by
    choose f hf using fun a => (hmem _).1 (hgiL _ ((hmem _).2 ⟨a, rfl⟩))
    choose f' hf' using fun a => (hmem _).1 (hgaL _ ((hmem _).2 ⟨a, rfl⟩))
    exact ⟨{ toFun := f
             invFun := f'
             map_add' := fun a b => hψi (by rw [map_add, hf, hf, hf, map_add, mulVec_add])
             map_smul' := fun c a => hψi (by
               rw [map_smul, hf, hf, map_smul, RingHom.id_apply, mulVec_smul])
             left_inv := fun a => hψi (by rw [hf', hf, hgi])
             right_inv := fun a => hψi (by rw [hf, hf', hig]) }, hf⟩
  have hiso : ∀ a b, D.EF (gam a) (gam b) = D.EF a b := fun a b => by
    refine Int.cast_injective (α := ℚ) ?_
    rw [hψE, hψE, hgam, hgam, EF_def, ← hga, hgi, hgi, EF_def]
  have hfull : ∀ a, ∃ e, gam a = a + M • e := fun a => by
    obtain ⟨u, hu, he⟩ := hgM _ ((hmem _).2 ⟨gam a, rfl⟩)
    obtain ⟨e, rfl⟩ := (hmem _).1 hu
    refine ⟨-e, hψi ?_⟩
    rw [hgam, hgi, ← hgam] at he
    rw [map_add, map_nsmul, map_neg, he, smul_neg, add_neg_cancel_right]
  let N : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
    Matrix.of fun u v => bs.symm (gam (bs (Pi.single v 1))) u
  obtain ⟨h8, hdet⟩ := AdaptedDet.blocks_det_mod_eight E H D g M bs gam N hb8 hM hiso hfull
    (fun _ _ => rfl)
  have hsum : ∀ m : Fin g ⊕ Fin g → ℤ, ψ (bs m) = ∑ j, m j • ψ (bs (Pi.single j 1)) := fun m => by
    have hm : m = ∑ j, m j • Pi.single j (1 : ℤ) := by
      funext j; simp [Pi.single_apply]
    conv_lhs => rw [hm]
    simp only [map_sum, map_zsmul]
  obtain ⟨c₁, c₂, C, hC, h₁, h₂, hth⟩ := GlobalTheory.T.periodCoordinateTheta_of_signedHeisenbergVacuum E r X g bas idx n hs hn _ hw hw' L hL v hv
    (fun j => ψ (bs (Pi.single j 1)))
    (fun u => by
      rw [hmem]
      exact ⟨fun ⟨a, ha⟩ => ⟨bs.symm a, by rw [← hsum, bs.apply_symm_apply, ha]⟩,
        fun ⟨m, hm⟩ => ⟨bs m, by rw [hsum, hm]⟩⟩)
    (fun i j => by rw [← hψE, hbs, Int.cast_neg])
  obtain ⟨x, hx⟩ := UnAct.exists_mem_dom X
  have hx' := hga.lact_mem hx
  obtain ⟨hu, hτ, -, -, hz⟩ := hth x hx _ _ rfl rfl
  obtain ⟨hu', hτ', -, -, hz'⟩ := hth _ hx' _ _ rfl rfl
  let P : Frame X.Ψ r → D.La →+ (Fin g → ℂ) := fun y =>
    { toFun := fun a => pv X idx y (ψ a)
      map_zero' := by rw [map_zero, pv, per_zero]; rfl
      map_add' := fun a b => by rw [map_add, pv, per_add]; rfl }
  have hnorm : ∀ y : Frame X.Ψ r,
      IsUnit (Matrix.of fun i k => pv X idx y (ψ (bs (Pi.single (Sum.inl k) 1))) i)⁻¹.det → ∀ k,
      (Matrix.of fun i k => pv X idx y (ψ (bs (Pi.single (Sum.inl k) 1))) i)⁻¹ *ᵥ
        P y (bs (Pi.single (Sum.inl k) 1)) = Pi.single k 1 ∧
      (Matrix.of fun i k => pv X idx y (ψ (bs (Pi.single (Sum.inl k) 1))) i)⁻¹ *ᵥ
        P y (bs (Pi.single (Sum.inr k) 1)) =
      ((Matrix.of fun i k => pv X idx y (ψ (bs (Pi.single (Sum.inl k) 1))) i)⁻¹ *
        Matrix.of fun i k => pv X idx y (ψ (bs (Pi.single (Sum.inr k) 1))) i) *ᵥ Pi.single k 1 := by
    intro y hy k
    have e : ∀ s : Fin g → Fin g ⊕ Fin g, P y (bs (Pi.single (s k) 1)) =
        (Matrix.of fun i k => pv X idx y (ψ (bs (Pi.single (s k) 1))) i) *ᵥ Pi.single k 1 := fun s => by
      funext i
      simp [P]
    rw [e Sum.inl, e Sum.inr, mulVec_mulVec, mulVec_mulVec, nonsing_inv_mul _
      (isUnit_nonsing_inv_det_iff.1 hy), one_mulVec]
    exact ⟨rfl, rfl⟩
  obtain ⟨σ, hσ, hσe, e₁, e₂, e₃⟩ := PeriodChange.period_change E H D g bs gam N (P x)
    (P (lact ga x)) _ _ _ _ hbs hiso (fun _ _ => rfl)
    (fun a => by
      change pv X idx _ _ = pv X idx _ _
      rw [hgam, pv, pv, ← per_lact x hga, hgi])
    (hnorm x hu) (hnorm _ hu') hτ hτ' hu
  have hv' := RecSum.isVac_wG (idx := idx) hs hn hga hv
  rw [hgL] at hv'
  have ha := (TensVac.vacua E r X g bas idx n hs hn _ hw hw' L hL 1 _ (stdL_mem_Vset 1)).2.1
    _ _ hv hv'.1 hv'.2.2
  have h1 := (wG_laws E r X g bas idx n hs hn ga hga v hv.1).2.1 x hx
  rw [ha, UnAct.thA_smul] at h1
  have h2 := scalar_eq_one hn σ hσ (fun i j => by rw [hσe]; exact h8 j i)
    (by rw [hσe, Matrix.toBlocks_fromBlocks₂₂, Matrix.det_transpose]; exact hdet)
    c₁ c₂ h₁ h₂ _ _ _ _ _ _ hτ hu e₁ e₂ e₃ C (ip (wG X bas idx ga v) v) hC
    (fun z => by rw [← hz z, ← hz' z, ← h1]; rfl)
  rw [ha, h2, one_smul]
end GlobalTheory.VacMult
