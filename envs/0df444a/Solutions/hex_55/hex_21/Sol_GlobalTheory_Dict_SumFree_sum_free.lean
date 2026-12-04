-- Prove2me | solution 1 for GlobalTheory.Dict.SumFree.sum_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:39:27.537343+00:00
-- url     : https://prove2.me/submissions/f40fc965-1d44-43ea-b5da-3ae018801a9e

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_be.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariant
import Definitions.hex_6b.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ProjProjOfGood
import Definitions.hex_52.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SumMovedVacuumTranslatesEqFreeRowTestFunction
import Theorems.hex_e6.hex_6b.Thm_GlobalTheory_Dict_SumFree_cong_zero
import Theorems.hex_b1.hex_55.Thm_GlobalTheory_Dict_SumFree_lowD_row
import Theorems.hex_20.hex_2d.Thm_GlobalTheory_Dict_SumFree_nat_mem_conjI
import Theorems.hex_21.hex_2c.Thm_GlobalTheory_Dict_SumFree_tens_le_sh
import Theorems.hex_b8.hex_74.Thm_GlobalTheory_Dict_SumFree_cong_of_sh
import Theorems.hex_a4.hex_7b.Thm_GlobalTheory_Dict_SumFree_moved_mem
import Theorems.hex_e9.hex_3f.Thm_GlobalTheory_Dict_SumFree_mem_moved
import Theorems.hex_d6.hex_56.Thm_GlobalTheory_Dict_SumFree_exists_low
import Theorems.hex_93.hex_65.Thm_GlobalTheory_Dict_SumFree_low_laws
import Theorems.hex_0f.hex_20.Thm_GlobalTheory_Dict_SumFree_datF_eq
import Theorems.hex_f5.hex_94.Thm_GlobalTheory_Dict_SumFree_of_datF_ne
import Theorems.hex_33.hex_0b.Thm_GlobalTheory_Dict_SumFree_dat_eq
import Theorems.hex_30.hex_dc.Thm_GlobalTheory_Dict_SumFree_cong_add
import Theorems.hex_c8.hex_17.Thm_GlobalTheory_Dict_SumFree_cong_sub
import Theorems.hex_2b.hex_a1.Thm_P2M_GlobalTheory_Dict_SumFree_heisG_sum__94846112b73c
import Theorems.hex_a6.hex_cf.Thm_GlobalTheory_Dict_SumFree_sum_classes
import Theorems.hex_44.hex_85.Thm_GlobalTheory_Dict_SumFree_heis_heis
import Theorems.hex_5a.hex_89.Thm_GlobalTheory_Dict_SumFree_phiF_eq_sum
import Theorems.hex_ad.hex_59.Thm_GlobalTheory_Dict_SumFree_ip_pos
import Theorems.hex_e0.hex_fb.Thm_GlobalTheory_Dict_SumFree_mem_Vset_one
import Theorems.hex_af.hex_a2.Thm_GlobalTheory_Dict_SumFree_le_sup_inf
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_67.hex_ce.Thm_GlobalTheory_SW_Lev_cong_iff
import Theorems.hex_a4.hex_41.Thm_GlobalTheory_SW_Lev_cong_refl
import Theorems.hex_c5.hex_0b.Thm_GlobalTheory_SW_Lev_cong_symm
import Theorems.hex_f8.hex_c9.Thm_GlobalTheory_SW_Lev_cong_trans
import Theorems.hex_fb.hex_d5.Thm_GlobalTheory_SW_Lev_red_congr
import Theorems.hex_c3.hex_e8.Thm_GlobalTheory_SW_RecSum_cong_refl
import Theorems.hex_ad.hex_46.Thm_GlobalTheory_SW_RecSum_cong_symm
import Theorems.hex_c2.hex_87.Thm_GlobalTheory_SW_RecSum_cong_trans
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_SW_RecSum_cop_level
import Theorems.hex_f3.hex_3f.Thm_GlobalTheory_SW_RecSum_exists_reps
import Theorems.hex_d5.hex_a6.Thm_GlobalTheory_SW_RecSum_finite_J
import Theorems.hex_4f.hex_f7.Thm_GlobalTheory_SW_RecSum_half_mem
import Theorems.hex_c5.hex_b3.Thm_GlobalTheory_SW_RecSum_isVac_unitv
import Theorems.hex_e3.hex_86.Thm_GlobalTheory_SW_RecSum_mem_of_cong
import Theorems.hex_56.hex_29.Thm_GlobalTheory_SW_RecSum_near_of_mem
import Theorems.hex_4c.hex_c9.Thm_GlobalTheory_SW_RecSum_phi_eq_sum
import Theorems.hex_9c.hex_07.Thm_GlobalTheory_SW_RecSum_red_congr
import Theorems.hex_30.hex_cb.Thm_GlobalTheory_SW_RecSum_tens_mono
import Theorems.hex_81.hex_2a.Thm_GlobalTheory_SW_TensLat_epsW_semichar
import Theorems.hex_d2.hex_7d.Thm_GlobalTheory_SW_TensLat_tens_fg
import Theorems.hex_5e.hex_a7.Thm_GlobalTheory_SW_TensLat_tens_selfDual
import Theorems.hex_52.hex_db.Thm_GlobalTheory_SW_TensLat_tens_selfDual_semichar_index
import Theorems.hex_9d.hex_2c.Thm_GlobalTheory_SW_TensVac_Good_eps_two
import Theorems.hex_73.hex_4e.Thm_GlobalTheory_SW_TensVac_Good_overlap
import Theorems.hex_cb.hex_be.Thm_GlobalTheory_SW_TensVac_heisG_smul
import Theorems.hex_f8.hex_a6.Thm_GlobalTheory_SW_level_laws
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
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
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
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
open Matrix Complex NumberField GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.Dict
open scoped ComplexConjugate Real Classical
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.SumFree
open GlobalTheory.SW.TensLat GlobalTheory.SW.RecSum
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} {X : Data E r}
namespace GlobalTheory.Dict.SumFree
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (g : ℕ) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (n : ℕ), IsSympl X bas → Even n → ∀ (D : SW.Level X) (hn : r ≤ n) (M : ℕ) (𝔐 𝔍 𝔞 : Ideal (𝓞 E)) (α : 𝓞 E), 0 < M → (M : 𝓞 E) ∈ D.𝔪 → D.𝔪 = 𝔐 * 𝔍 → IsCoprime 𝔐 𝔍 → α ≠ 0 → Ideal.span {α} = 𝔍 * 𝔞 → IsCoprime 𝔞 (Ideal.span {(M : 𝓞 E)}) → ∀ v₀ : Lt E r → TF n g, (∀ L ∈ D.lats, IsVac X bas D.w (tens (stdL E n) (D.sh L)) (v₀ L)) → ∀ h : Matrix (Fin n) (Fin n) E, h = Matrix.diagonal (fun k : Fin n => if (k : ℕ) < r then 1 else cc (α : E) / (α : E)) → ∀ Λ ∈ Vset E n M, ∀ Λ' ∈ Vset E n M, ∀ Λ'' ∈ Vset E n 1, Moves h Λ Λ'' → (𝔍 * conjI 𝔍) • Λ'' ≤ Λ' → (𝔍 * conjI 𝔍) • Λ' ≤ Λ'' → ∃ t : ℂ, t ≠ 0 ∧ ∀ L ∈ D.lats, ∃ s : Finset (Matrix (Fin n) (Fin r) E), D.phi bas hn v₀ L Λ = ∑ y ∈ s, D.dat hn y • heisG X bas y (unitv (projA X bas D.w (tens Λ (D.sh L)) (v₀ L))) ∧ ∑ y ∈ s, D.dat hn y • heisG X bas (h * y) (unitv (projA X bas D.w (tens Λ'' (D.sh L)) (v₀ L))) = t • phiF bas D 𝔐 hn v₀ L Λ' := by
  intro E _ _ _ r X g bas idx n hs he D hn M 𝔐 𝔍 𝔞 α _ hM h𝔪 hc h0 hα h𝔞 v₀ hv₀ h hh Λ hΛ Λ' hΛ'
    Λ'' hΛ'' hm h1 h2
  obtain rfl : h = lowD r n (cc (α : E) / (α : E)) := hh
  obtain ⟨hX, -, -, hl, -⟩ := level_laws E r X g bas idx n hs he D hn
  haveI := finite_J D
  haveI : Fintype D.J := Fintype.ofFinite _
  have hJ : D.𝔪 ≤ 𝔍 := h𝔪 ▸ Ideal.mul_le_right
  have hΛ₁ := mem_Vset_one hΛ'
  let c : ℂ := ((Λ'.toAddSubgroup.relIndex Λ''.toAddSubgroup ^ r : ℕ) : ℂ) *
    (Real.sqrt (((Λ''.toAddSubgroup.relIndex Λ'.toAddSubgroup ^ r : ℕ) : ℝ)⁻¹) : ℝ)
  suffices H : ∀ L ∈ D.lats, c ≠ 0 ∧ ∃ s : Finset (Matrix (Fin n) (Fin r) E),
      D.phi bas hn v₀ L Λ = ∑ y ∈ s, D.dat hn y • heisG X bas y
        (unitv (projA X bas D.w (tens Λ (D.sh L)) (v₀ L))) ∧
      phiF bas D 𝔐 hn v₀ L Λ' = c • ∑ y ∈ s, D.dat hn y •
        heisG X bas (lowD r n (cc (α : E) / (α : E)) * y)
          (unitv (projA X bas D.w (tens Λ'' (D.sh L)) (v₀ L))) by
    refine ⟨c⁻¹, inv_ne_zero (H _ hX).1, fun L hL => ?_⟩
    obtain ⟨hc0, s, e1, e2⟩ := H L hL
    exact ⟨s, e1, by rw [e2, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩
  intro L hL
  have hS := (hl L hL).1
  have hv := isVac_unitv idx hs he hΛ hS (hv₀ L hL)
  have hv' := isVac_unitv idx hs he hΛ' hS (hv₀ L hL)
  have hv'' := isVac_unitv idx hs he hΛ'' hS (hv₀ L hL)
  have good : ∀ N, SelfD X N → ∀ Λ ∈ Vset E n 1, TensVac.Good X D.w (tens Λ N) :=
    fun N hN Λ hΛ => ⟨tens_fg hΛ hN.1, tens_selfDual hΛ hN,
      fun y hy => epsW_semichar hΛ hN D.w_int D.w_tr hy⟩
  have ind := fun Λ₁ hΛ₁ => (tens_selfDual_semichar_index E r X g bas idx n hs he D.w D.w_int D.w_tr
    _ hS 1 Λ₁ hΛ₁).2.2.2.2.2
  obtain ⟨i1, i2⟩ := ip_pos idx hs he hΛ₁ hΛ'' hS (hv₀ L hL) (le_sup_inf hΛ'
    (Ideal.mul_mem_mul (hJ hM) (nat_mem_conjI (hJ hM))) h2 _)
  have i3 : (tens Λ' (D.sh L)).relIndex (tens Λ'' (D.sh L)) ≠ 0 := fun h => by
    have := (good _ hS _ hΛ'').overlap idx hs he (good _ hS _ hΛ₁) hv'' hv'
    simp [h] at this
  have hc0 : c ≠ 0 := by
    rw [ind _ hΛ₁ _ hΛ''] at i1
    rw [ind _ hΛ'' _ hΛ₁] at i3
    refine mul_ne_zero (Nat.cast_ne_zero.2 i3) ?_
    exact_mod_cast (Real.sqrt_pos.2 (inv_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero i1)))).ne'
  refine ⟨hc0, ?_⟩
  haveI : Finite (tens Λ'' (D.sh L) ⧸ (tens Λ' (D.sh L)).addSubgroupOf (tens Λ'' (D.sh L))) :=
    Nat.finite_of_card_ne_zero i3
  haveI := Fintype.ofFinite
    (tens Λ'' (D.sh L) ⧸ (tens Λ' (D.sh L)).addSubgroupOf (tens Λ'' (D.sh L)))
  have hsh : ∀ Λ : Lt E n, tens Λ ((Ideal.span {2} * conjI D.𝔪 * D.𝔪) • L) ≤ tens Λ (D.sh L) :=
    fun Λ => (tens_mono Λ (Submodule.smul_mono_left Ideal.mul_le_right)).trans (tens_le_sh Λ)
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ : tens Λ'' (D.sh L) ⧸
      (tens Λ' (D.sh L)).addSubgroupOf (tens Λ'' (D.sh L)) → tens Λ'' (D.sh L),
      (∀ q, QuotientAddGroup.mk (δ q) = q) ∧ ∀ q, (δ q : Matrix (Fin n) (Fin r) E) ∈
        tens Λ'' ((Ideal.span {2} * conjI D.𝔪 * D.𝔪) • L) := by
    have : ∀ q : tens Λ'' (D.sh L) ⧸ (tens Λ' (D.sh L)).addSubgroupOf (tens Λ'' (D.sh L)),
        ∃ d : tens Λ'' (D.sh L), QuotientAddGroup.mk d = q ∧ (d : Matrix (Fin n) (Fin r) E) ∈
          tens Λ'' ((Ideal.span {2} * conjI D.𝔪 * D.𝔪) • L) := by
      intro q
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
      obtain ⟨d, hd, hd'⟩ := exists_low hM h𝔪 h0 hα h𝔞 hΛ hΛ' hΛ'' hm h1 a.2
      refine ⟨⟨d, hsh _ hd⟩, QuotientAddGroup.eq.2 ?_, hd⟩
      rw [neg_add_eq_sub]
      exact hd'
    choose δ hδ hδ' using this
    exact ⟨δ, hδ, hδ'⟩
  have hlow := fun q => low_laws hM h𝔪 h0 hα h𝔞 hΛ hΛ' hΛ'' hm h1 hL (hδ' q)
  have hsum := sum_classes idx hs he (good _ hS _ hΛ'') hv'' hv' δ hδ
  rw [i2, ind _ hΛ₁ _ hΛ'', ind _ hΛ'' _ hΛ₁, Finset.sum_congr rfl
    (g := fun q => heisG X bas (δ q) (unitv (projA X bas D.w (tens Λ' (D.sh L)) (v₀ L))))
    (fun q _ => by
      obtain ⟨z, hz, e⟩ := half_mem hΛ' (hlow q).1
      rw [e, (good _ hL.1 _ hΛ₁).eps_two hs (tens_mono _ Submodule.smul_le_right hz), one_smul])]
    at hsum
  obtain ⟨f, f1, f2, f3, f4⟩ := exists_reps idx hs he hn hM hΛ (near_of_mem hL)
  have hinj : Function.Injective f := fun i j e => f2 i j fun k => e ▸ cong_refl _
  have f5 := fun i => of_datF_ne (D := D) (𝔐 := D.𝔪) (hn := hn) (y := f i) fun h => by
    have := f4 i
    rw [dat_eq, h, norm_zero] at this
    exact zero_ne_one this
  have f6 := fun i => moved_mem hM h𝔪 h0 hα h𝔞 hΛ hΛ' hΛ'' hm h1 hL (f1 i) (f5 i).2
  have up : ∀ (y : Matrix (Fin n) (Fin r) E) q (k : Fin n), (k : ℕ) < r →
      Cong X D.𝔪 ((lowD r n (cc (α : E) / (α : E)) * y + (δ q).1) k) (y k) := fun y q k hk => by
    have := cong_add (cong_refl (X := X) (𝔪 := D.𝔪) (y k)) ((hlow q).2.1 k hk)
    rw [add_zero] at this
    change Cong X D.𝔪 ((lowD r n (cc (α : E) / (α : E)) * y) k + _) _
    rwa [lowD_row, if_pos hk, one_smul]
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · rw [Finset.sum_image hinj.injOn]
    exact phi_eq_sum idx hs he hn hM hΛ hL v₀ hv f f1 f2 f3
  rw [Finset.sum_image hinj.injOn, phiF_eq_sum idx hs he h𝔪 hn hM hΛ' hL hS v₀ hv'
    (fun p : D.J × _ => lowD r n (cc (α : E) / (α : E)) * f p.1 + (δ p.2).1)
    (fun p => add_mem (f6 p.1).1 (hlow p.2).1), Fintype.sum_prod_type, Finset.smul_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_comm, ← TensVac.heisG_smul, ← hsum, heisG_sum', Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    obtain ⟨⟨κ, hκ⟩, h5⟩ := f5 i
    rw [heis_heis idx hs he hΛ' hL.1 (f6 i).1 (hlow q).1 hv'.1, dat_eq, datF_eq hκ h5,
      datF_eq (red_congr (fun a => up _ _ _ a.2) hκ) fun k hk => ?_]
    have := cong_add ((f6 i).2 k hk) ((hlow q).2.2 k)
    rw [add_zero] at this
    exact this
  · rintro ⟨i, q⟩ ⟨j, q'⟩ h
    obtain rfl : i = j := f2 i j fun k => by
      by_cases hk : (k : ℕ) < r
      · exact cong_trans (cong_symm (up _ q k hk)) (cong_trans (h k) (up _ q' k hk))
      · exact cong_trans ((f5 i).2 k (not_lt.1 hk)) (cong_symm ((f5 j).2 k (not_lt.1 hk)))
    have h3 := mem_of_cong hΛ' hM (near_of_mem hL) (cop_level D)
      (sub_mem (add_mem (f6 i).1 (hlow q).1) (add_mem (f6 i).1 (hlow q').1)) h
    rw [add_sub_add_left_eq_sub] at h3
    refine Prod.ext rfl ?_
    change q = q'
    rw [← hδ q, ← hδ q', eq_comm, QuotientAddGroup.eq, neg_add_eq_sub]
    exact hsh _ h3
  · intro x hx hx0
    obtain ⟨⟨κ, hκ⟩, h5⟩ := of_datF_ne hx0
    obtain ⟨i, hi⟩ := f3 (Matrix.of fun k => if (k : ℕ) < r then x k else 0) (by
      rw [dat_eq, datF_eq (κ := κ)]
      · exact (D.lam κ).ne_zero
      · refine red_congr (fun a => ?_) hκ
        change Cong X D.𝔪 (if _ then _ else _) _
        rw [if_pos (show ((Fin.castLE hn a : Fin n) : ℕ) < r from a.2)]
        exact cong_refl _
      · intro k hk
        change Cong X D.𝔪 (if _ then _ else _) _
        rw [if_neg (not_lt.2 hk)]
        exact cong_refl _)
    have h3 : x - lowD r n (cc (α : E) / (α : E)) * f i ∈ tens Λ'' (D.sh L) := by
      refine mem_moved hM h𝔪 hc h0 hα h𝔞 hΛ hΛ' hΛ'' hm h2 hL (sub_mem hx (f6 i).1)
        (fun k hk => ?_) fun k hk => ?_
      · have h4 := hi k
        change Cong X D.𝔪 (if _ then _ else _) _ at h4
        rw [if_pos hk] at h4
        change Cong X D.𝔪 (x k - (lowD r n (cc (α : E) / (α : E)) * f i) k) 0
        rw [lowD_row, if_pos hk, one_smul, cong_zero]
        exact h4
      · have := cong_sub (h5 k hk) ((f6 i).2 k hk)
        rw [sub_zero] at this
        exact this
    refine ⟨(i, QuotientAddGroup.mk ⟨_, h3⟩), fun k => ?_⟩
    have h4 := QuotientAddGroup.eq.1 (hδ (QuotientAddGroup.mk ⟨_, h3⟩))
    rw [neg_add_eq_sub] at h4
    have h6 := cong_zero.1 (cong_of_sh hM hΛ' hL h4 k)
    rw [Lev.cong_iff]
    convert h6 using 1
    change x k - (_ + _) = x k - _ - _
    rw [sub_add_eq_sub_sub]
end GlobalTheory.Dict.SumFree
