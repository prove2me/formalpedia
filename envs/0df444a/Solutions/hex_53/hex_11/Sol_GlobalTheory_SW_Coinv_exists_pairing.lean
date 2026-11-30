-- Prove2me | solution 1 for GlobalTheory.SW.Coinv.exists_pairing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:07:42.284569+00:00
-- url     : https://prove2.me/submissions/a3b8a9a6-58c7-4813-a579-5cf0d5d40f57

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_83.hex_59.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_NeBotOfNorm
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_09.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructurePropertiesStatement
import Definitions.hex_62.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariantStatement
import Definitions.hex_11.hex_82.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaTestFunctionNoCoinvariantsIsotropic
import Theorems.hex_8e.hex_ea.Thm_GlobalTheory_SW_Coinv_gen_of_red
import Theorems.hex_0f.hex_0c.Thm_GlobalTheory_SW_Coinv_not_smul_idq
import Theorems.hex_35.hex_6d.Thm_GlobalTheory_SW_Coinv_row_vecMulVec
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_df.hex_8e.Thm_GlobalTheory_SW_Lev_EF_smul
import Theorems.hex_a0.hex_97.Thm_GlobalTheory_SW_Lev_mem_conjI
import Theorems.hex_20.hex_ae.Thm_GlobalTheory_SW_Nbr_cc_cc
import Theorems.hex_7f.hex_a8.Thm_GlobalTheory_SW_Nbr_co_co
import Theorems.hex_60.hex_de.Thm_GlobalTheory_SW_Nbr_conjI_conjI
import Theorems.hex_32.hex_0e.Thm_GlobalTheory_SW_Nbr_conjI_eq
import Theorems.hex_66.hex_9c.Thm_GlobalTheory_SW_Nbr_mem_conjI
import Theorems.hex_58.hex_18.Thm_GlobalTheory_SW_TensLat_EF_smul
import Theorems.hex_bc.hex_22.Thm_GlobalTheory_SW_TensLat_exists_mul_le
import Theorems.hex_76.hex_12.Thm_GlobalTheory_SW_TensLat_pure_mem
import Theorems.hex_27.hex_94.Thm_GlobalTheory_SW_TensLat_span_of_selfD
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_c4.hex_7f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianPairingAlgebra_cc_cc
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
open scoped ComplexConjugate ComplexOrder Real Classical nonZeroDivisors
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.Coinv
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r n g : ℕ} {X : Data E r}
namespace GlobalTheory.SW.Coinv
theorem _root_.solution (D : Level X) (hn : r ≤ n) (hX : SelfD X X.Λ) {M : ℕ}
    (hM : (M : 𝓞 E) ∈ D.𝔪) {ξ : Fin r → E} (hξ : ξ ≠ 0) {L : Lt E r} (hL : L ∈ D.lats)
    {Λ : Lt E n} (hΛ : Λ ∈ Vset E n M) {y : Matrix (Fin n) (Fin r) E} (hy : D.dat hn y ≠ 0) :
    ∃ v : Fin n → E, vecMulVec v ξ ∈ tens Λ (D.sh L) ∧
      ¬∃ m : ℤ, ∑ k, EF X (vecMulVec v ξ k) (y k) = m := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ : ∃ k : D.J, D.Red (fun i => y (Fin.castLE hn i)) k := by
    by_contra h
    exact hy (by rw [Level.dat, dif_neg fun h' => h h'.1])
  obtain ⟨s₁, hs₁, hgen⟩ := gen_of_red D hk
  obtain ⟨hLs, s₂, hs₂, -, hs₂'⟩ := hL
  obtain ⟨-, -, t, -, ht, -, ht'⟩ := hΛ
  obtain ⟨c, hc, hcξ⟩ : ∃ c : E, c ≠ 0 ∧ c • ξ ∈ L := by
    obtain ⟨N, hN, h⟩ := TensLat.exists_mul_le (B := Submodule.span (𝓞 E) {ξ})
      (Submodule.fg_span_singleton ξ) (TensLat.span_of_selfD X hLs)
    exact ⟨N, by simpa using hN, h ξ (Submodule.mem_span_singleton_self ξ)⟩
  have h0 : conjI D.𝔪 ≠ ⊥ := fun h => D.ne_bot (by
    rw [← Nbr.conjI_conjI D.𝔪, h, Nbr.conjI_eq, Ideal.map_bot])
  have h1 : conjI D.𝔪 ≠ ⊤ := fun h => D.proper (by
    rw [← Nbr.conjI_conjI D.𝔪, h, Nbr.conjI_eq, Ideal.map_top])
  have hu : IsCoprime (Ideal.span {s₂ * (Nbr.co s₁ * t)}) (conjI D.𝔪) := by
    rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton]
    refine hs₂.of_mul_right_right.mul_left (IsCoprime.mul_left ?_ ?_)
    · refine Ideal.isCoprime_iff_exists.2 ⟨_, Ideal.mem_span_singleton_self _, -(Nbr.co s₁ - 1),
        neg_mem (Nbr.mem_conjI.2 ?_), by ring⟩
      rwa [map_sub, Nbr.co_co, map_one]
    · obtain ⟨a, b, hab⟩ : IsCoprime (t : 𝓞 E) (M : 𝓞 E) := ht.cast
      refine Ideal.isCoprime_iff_exists.2 ⟨_, Ideal.mul_mem_left _ a
        (Ideal.mem_span_singleton_self _), _, Ideal.mul_mem_left _ b (Nbr.mem_conjI.2 ?_), hab⟩
      rwa [map_natCast]
  refine not_smul_idq h0 h1 D.cop hLs.1 (smul_ne_zero hc hξ) hcξ hu fun α hα => ?_
  have hrow (α : E) (hα : α • ξ ∈ D.sh L) (i : Fin n) :
      ∃ m : ℤ, EF X ((t : E) • α • ξ) (y i) = m := by
    obtain ⟨m, hm⟩ := hcon (α • (t : E) • Pi.single i 1) (by
      rw [smul_vecMulVec, ← vecMulVec_smul]
      exact TensLat.pure_mem (ht' _ (Submodule.subset_span ⟨i, rfl⟩)) hα)
    refine ⟨m, hm ▸ ?_⟩
    rw [Finset.sum_eq_single i (fun j _ hj => ?_) (by simp), row_vecMulVec]
    · simp [smul_smul, mul_comm]
    · rw [row_vecMulVec]
      change EFBil X _ _ = 0
      simp [hj]
  have hspan (x) (hx : x ∈ Submodule.span (𝓞 E) (Set.range fun i => y (Fin.castLE hn i))) :
      ∀ α : E, α • ξ ∈ D.sh L → ∃ m : ℤ, EF X ((t : E) • α • ξ) x = m := by
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact fun α hα => hrow α hα _
    | zero => exact fun α _ => ⟨0, by change EFBil X _ _ = _; simp⟩
    | add a b _ _ ha hb =>
      intro α hα
      obtain ⟨m, hm⟩ := ha α hα
      obtain ⟨m', hm'⟩ := hb α hα
      refine ⟨m + m', ?_⟩
      rw [Int.cast_add, ← hm, ← hm']
      exact (EFBil X _).map_add _ _
    | smul a x _ hx =>
      intro α hα
      obtain ⟨m, hm⟩ := hx (cc (a : E) * α) (by
        rw [mul_smul]; exact (D.sh L).smul_mem (Nbr.co a) hα)
      refine ⟨m, hm ▸ ?_⟩
      rw [mul_smul, smul_comm (t : E) (cc (a : E)), TensLat.EF_smul X (cc (a : E)), Nbr.cc_cc]
      rfl
  rw [smul_smul] at hα
  rw [smul_smul α, mul_smul]
  refine hs₂' _ ((hX.2 _).2 fun x hx => ?_)
  obtain ⟨m, hm⟩ := hspan _ (hgen x hx) _ hα
  refine ⟨m, hm ▸ ?_⟩
  rw [mul_smul]
  change EF X (cc (s₁ : E) • (t : E) • (_ : Fin r → E)) x = _
  rw [TensLat.EF_smul, Nbr.cc_cc]
  rfl
end GlobalTheory.SW.Coinv
