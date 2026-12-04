-- Prove2me | solution 1 for GlobalTheory.SW.phi_overlap_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:07:46.10538+00:00
-- url     : https://prove2.me/submissions/46e7462b-8599-4367-a675-5340260baece

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_b3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilActionPreservesThetaAndInnerProduct
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_62.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariantStatement
import Definitions.hex_a9.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaTestFunctionOverlapEqZeroOutsideLevel
import Theorems.hex_de.hex_8a.Thm_GlobalTheory_SW_Supp_row_mul
import Theorems.hex_3d.hex_a3.Thm_GlobalTheory_SW_Supp_tens_mapL
import Theorems.hex_41.hex_44.Thm_GlobalTheory_SW_Supp_row_mem
import Theorems.hex_ad.hex_95.Thm_GlobalTheory_SW_Supp_red_of_red
import Theorems.hex_18.hex_26.Thm_GlobalTheory_SW_Supp_red_of_dat
import Theorems.hex_0d.hex_74.Thm_GlobalTheory_SW_Supp_ip_heis_heis
import Theorems.hex_b5.hex_4b.Thm_GlobalTheory_SW_Supp_isVac_wG
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_67.hex_ce.Thm_GlobalTheory_SW_Lev_cong_iff
import Theorems.hex_db.hex_14.Thm_GlobalTheory_SW_Lev_mem_grp
import Theorems.hex_fb.hex_d5.Thm_GlobalTheory_SW_Lev_red_congr
import Theorems.hex_67.hex_cd.Thm_GlobalTheory_SW_Lev_selfD_idq
import Theorems.hex_15.hex_5e.Thm_GlobalTheory_SW_Lev_selfD_mapL
import Theorems.hex_b8.hex_51.Thm_GlobalTheory_SW_RecSum_isVac_wG
import Theorems.hex_9c.hex_07.Thm_GlobalTheory_SW_RecSum_red_congr
import Theorems.hex_80.hex_e2.Thm_GlobalTheory_SW_RecSum_row_mul
import Theorems.hex_04.hex_08.Thm_GlobalTheory_SW_TensVac_ip_add_left
import Theorems.hex_75.hex_25.Thm_GlobalTheory_SW_TensVac_ip_conj
import Theorems.hex_4e.hex_e5.Thm_GlobalTheory_SW_TensVac_ip_smul_left
import Theorems.hex_c6.hex_c1.Thm_GlobalTheory_SW_TensVac_laws
import Theorems.hex_72.hex_fa.Thm_GlobalTheory_SW_TensVac_sb_smul
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_a1.hex_11.Thm_GlobalTheory_SW_isSB_zero
import Theorems.hex_1c.hex_f0.Thm_GlobalTheory_SW_wG_laws
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_af.hex_00.Thm_GlobalTheory_T_levelTestFunction_finite_sum_equivariant
import Theorems.hex_66.hex_28.Thm_GlobalTheory_T_rationalSchwartzBruhat_algebra_integral_linear
import Theorems.hex_64.hex_4e.Thm_GlobalTheory_T_tensorLattice_selfDual_semicharacter_index
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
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
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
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
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero



set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW
open Lev TensVac Supp
namespace GlobalTheory.SW
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (g : ℕ) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (n : ℕ), IsSympl X bas → Even n → ∀ (D : Level X) (hn : r ≤ n) (M : ℕ), 0 < M → (M : 𝓞 E) ∈ D.𝔪 → ∀ v₀ : Lt E r → TF n g, (∀ L ∈ D.lats, IsVac X bas D.w (tens (stdL E n) (D.sh L)) (v₀ L)) → ∀ γ, IsUn X γ → γ ∉ D.grp → ∀ L ∈ D.lats, ∀ L' ∈ D.lats, ∀ Λ ∈ Vset E n M, ip (D.phi bas hn v₀ L Λ) (wG X bas idx γ (D.phi bas hn v₀ L' Λ)) = 0 := by
  intro E _ _ _ r X g bas idx n hs he D hn M hM0 hM v₀ hv₀ γ hγ hγ' L hL L' hL' Λ hΛ
  obtain ⟨hsb, hv, H, -⟩ := GlobalTheory.T.levelTestFunction_finite_sum_equivariant E r X g bas idx n hs he D hn M hM0 hM v₀ hv₀ L hL Λ hΛ
  obtain ⟨hsb', hv', -⟩ := GlobalTheory.T.levelTestFunction_finite_sum_equivariant E r X g bas idx n hs he D hn M hM0 hM v₀ hv₀ L' hL' Λ hΛ
  obtain ⟨s, -, hs1, e, e'⟩ := H L' hL'
  generalize unitv (projA X bas D.w (tens Λ (D.sh L)) (v₀ L)) = v at hv e
  generalize unitv (projA X bas D.w (tens Λ (D.sh L')) (v₀ L')) = v' at hv' e'
  have good (L) (hL : SelfD X L) : Good X D.w (tens Λ L) := by
    obtain ⟨h1, h2, h3, -⟩ :=
      GlobalTheory.T.tensorLattice_selfDual_semicharacter_index E r X g bas idx n hs he D.w D.w_int D.w_tr L hL M Λ hΛ
    exact ⟨h1, h2, h3⟩
  have hA := good _ (selfD_idq D.ne_bot D.proper D.cop hL.1)
  have hA' := good _ (selfD_mapL hγ (selfD_idq D.ne_bot D.proper D.cop hL'.1))
  have hw := isVac_wG idx hs he hγ hv'
  have W := wG_laws E r X g bas idx n hs he γ hγ
  have key : ∀ y ∈ s, ∀ y' ∈ s, SW.ip (heisG X bas y v)
      (heisG X bas (y' * (γ : Matrix (Fin r) (Fin r) E)ᵀ) (wG X bas idx γ v')) = 0 := by
    intro y hy y' hy'
    rw [ip_conj (laws idx hs he _ hw.1).1 (laws idx hs he _ hv.1).1,
      ip_heis_heis idx hs he hA hA' hv hw, map_zero]
    intro a ha h
    obtain ⟨a', ha', h⟩ := tens_mapL h
    obtain ⟨k, hk⟩ := red_of_dat hn (hs1 y hy).2.1
    obtain ⟨k', hk'⟩ := red_of_dat hn (hs1 y' hy').2.1
    have h1 : (y' - a') * (γ : Matrix (Fin r) (Fin r) E)ᵀ = y - a := by
      rw [Matrix.sub_mul, ← h]; abel
    have hsub (p q : Matrix (Fin n) (Fin r) E) (j) : (p - q) j - p j = -q j :=
      sub_sub_cancel_left (p j) (q j)
    have h2 : D.Red (fun i => (y' - a') (Fin.castLE hn i)) k' := red_congr (fun i => by
      rw [cong_iff, hsub]
      exact neg_mem (row_mem hM hΛ hL' ha' _)) hk'
    have h3 : D.Red (fun i => lin γ ((y' - a') (Fin.castLE hn i))) k := red_congr (fun i => by
      rw [cong_iff, ← row_mul, h1, hsub]
      exact neg_mem (row_mem hM hΛ hL ha _)) hk
    exact hγ' ((mem_grp γ).2 ⟨hγ, _, mul_mem k.2 (inv_mem k'.2), red_of_red h2 h3⟩)
  have add {φ ψ : TF n g} (h : IsSB φ) (h' : IsSB ψ) : IsSB (φ + ψ) :=
    (GlobalTheory.T.rationalSchwartzBruhat_algebra_integral_linear ℚ _ _ _ _ h h').1
  have zero {ψ : TF n g} (h : IsSB ψ) : SW.ip 0 ψ = 0 := by simpa using ip_smul_left 0 h h
  have key2 : ∀ y ∈ s, SW.ip (wG X bas idx γ (D.phi bas hn v₀ L' Λ)) (heisG X bas y v) = 0 := by
    intro y hy
    have hy1 := (laws idx hs he y hv.1).1
    rw [e']
    refine (Finset.sum_induction _ (fun φ => IsSB φ ∧ SW.ip (wG X bas idx γ φ) (heisG X bas y v) = 0)
      (fun φ ψ hφ hψ => ⟨add hφ.1 hψ.1, ?_⟩) ⟨isSB_zero, ?_⟩ fun y' hy' => ?_).2
    · rw [((W φ hφ.1).2.2.1 ψ hψ.1).2.1, ip_add_left (W φ hφ.1).1 (W ψ hψ.1).1 hy1, hφ.2, hψ.2,
        add_zero]
    · have := (W 0 isSB_zero).2.2.2.1 0
      rw [zero_smul, zero_smul] at this
      rw [this, zero hy1]
    · have h1 := (laws idx hs he y' hv'.1).1
      refine ⟨sb_smul _ h1, ?_⟩
      rw [(W _ h1).2.2.2.1, ip_smul_left _ (W _ h1).1 hy1, (W _ hv'.1).2.2.2.2.2.2,
        ip_conj hy1 (laws idx hs he _ hw.1).1, key y hy y' hy', map_zero, mul_zero]
  have hW := (W _ hsb').1
  rw [e]
  refine (Finset.sum_induction _ (fun φ => IsSB φ ∧
      SW.ip φ (wG X bas idx γ (D.phi bas hn v₀ L' Λ)) = 0)
    (fun φ ψ hφ hψ => ⟨add hφ.1 hψ.1, ?_⟩) ⟨isSB_zero, zero hW⟩ fun y hy => ?_).2
  · rw [ip_add_left hφ.1 hψ.1 hW, hφ.2, hψ.2, add_zero]
  · have h1 := (laws idx hs he y hv.1).1
    refine ⟨sb_smul _ h1, ?_⟩
    rw [ip_smul_left _ h1 hW, ip_conj hW h1, key2 y hy, map_zero, mul_zero]
end GlobalTheory.SW
