-- Prove2me | solution 1 for GlobalTheory.SW.DblAdm.adm_dbl_phi_of_isVac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:39:13.239152+00:00
-- url     : https://prove2.me/submissions/5a96df54-7a21-49c0-8732-63ed04f9cc81

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_ea.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledThetaTestFunctionSesquilinearHeisenbergStatement
import Definitions.hex_5b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledVacuumEqHermitianCharacterStatement
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_62.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariantStatement
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_3c.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdmissibleDoubledHermitianThetaFamily
import Theorems.hex_dd.hex_81.Thm_GlobalTheory_SW_DblAdm_admissible_of_sum_translates_quadraticCharacter
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_SW_DblAdm_red_rows
import Theorems.hex_ac.hex_c4.Thm_GlobalTheory_SW_DblAdm_heisG_congr
import Theorems.hex_f5.hex_99.Thm_GlobalTheory_SW_DblAdm_finite_J
import Theorems.hex_09.hex_b8.Thm_GlobalTheory_SW_DblAdm_exists_index
import Theorems.hex_ca.hex_27.Thm_GlobalTheory_SW_DblAdm_dbl_sum
import Theorems.hex_90.hex_c0.Thm_GlobalTheory_SW_DblAdm_fromCols_mul_dblT
import Theorems.hex_96.hex_92.Thm_GlobalTheory_SW_DblAdm_fg_of_le
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_b0.hex_a2.Thm_GlobalTheory_SW_DblVac_sb_smul
import Theorems.hex_d5.hex_a6.Thm_GlobalTheory_SW_RecSum_finite_J
import Theorems.hex_76.hex_12.Thm_GlobalTheory_SW_TensLat_pure_mem
import Theorems.hex_27.hex_94.Thm_GlobalTheory_SW_TensLat_span_of_selfD
import Theorems.hex_51.hex_13.Thm_GlobalTheory_SW_TensLat_tens_le
import Theorems.hex_c6.hex_c1.Thm_GlobalTheory_SW_TensVac_laws
import Theorems.hex_72.hex_fa.Thm_GlobalTheory_SW_TensVac_sb_smul
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_f8.hex_a6.Thm_GlobalTheory_SW_level_laws
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_3a.hex_0f.Thm_GlobalTheory_T_doubledThetaTestFunction_sesquilinear_heisenberg
import Theorems.hex_bb.hex_61.Thm_GlobalTheory_T_doubledVacuum_eq_hermitian_character
import Theorems.hex_af.hex_00.Thm_GlobalTheory_T_levelTestFunction_finite_sum_equivariant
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
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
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
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.DblAdm
variable {E : Type} [Field E] [NumberField E] {n r : ℕ}
variable [IsCMField E]
variable {g : ℕ} {X : Data E r}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} (idx : Fin g ≃ X.Ψ × Fin r)
namespace GlobalTheory.SW.DblAdm
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (g : ℕ) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (n : ℕ), IsSympl X bas → Even n → ∀ (D : Level X) (hn : r ≤ n) (M : ℕ), 0 < M → (M : 𝓞 E) ∈ D.𝔪 → ∀ v₀ : Lt E r → TF n g, (∀ L ∈ D.lats, IsVac X bas D.w (tens (stdL E n) (D.sh L)) (v₀ L)) → ∀ L ∈ D.lats, ∀ L' ∈ D.lats, ∃ R, admitted M R fun Λ => dbl X bas idx (D.phi bas hn v₀ L Λ) (D.phi bas hn v₀ L' Λ) := by
  intro E _ _ _ r X g bas idx n hs hev D hn M hM hMm v₀ hv₀ L hL L' hL'
  haveI := finite_J D
  haveI := Fintype.ofFinite D.J
  have lev := (level_laws E r X g bas idx n hs hev D hn).2.2.2.1
  have phi := GlobalTheory.T.levelTestFunction_finite_sum_equivariant E r X g bas idx n hs hev D hn M hM hMm v₀ hv₀
  obtain ⟨β, t, -, hu⟩ := GlobalTheory.T.doubledVacuum_eq_hermitian_character E r X g bas idx n hs hev D.w D.w_int D.w_tr _ _ (lev L hL).1
    (lev L' hL').1 M hM _ _ (hv₀ L hL) (hv₀ L' hL')
  have mono : ∀ (Λ : Lt E n) {K K' : Lt E r}, K ≤ K' → tens Λ K ≤ tens Λ K' := fun Λ K K' h =>
    TensLat.tens_le fun v hv u hu => TensLat.pure_mem hv (h hu)
  have key : ∀ L₁ ∈ D.lats, ∀ Λ ∈ Vset E n M, ∀ c : D.J → Matrix (Fin n) (Fin r) E,
      (∀ k, c k ∈ tens Λ ((Ideal.span {2} * conjI D.𝔪) • L₁) ∧ Rep D hn k (c k)) →
      D.phi bas hn v₀ L₁ Λ = ∑ k, ((D.lam k : ℂˣ) : ℂ) • heisG X bas (c k)
        (unitv (projA X bas D.w (tens Λ (D.sh L₁)) (v₀ L₁))) := by
    intro L₁ h₁ Λ hΛ c hc
    obtain ⟨-, hvac, h3, -⟩ := phi L₁ h₁ Λ hΛ
    obtain ⟨s, hcard, hy, hsum, -⟩ := h3 L₁ h₁
    obtain ⟨e, he⟩ := exists_index hcard (fun y h => (hy y h).2.1) fun y h => (hy y h).2.2
    rw [hsum, ← Finset.sum_coe_sort, ← e.sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(he k).2]
    congr 1
    refine heisG_congr E r X g bas idx n hs hev D M hMm L₁ h₁ Λ hΛ _ hvac _ ?_ _ (hc k).1
      ((red_rows E r X n D hn k _ (he k).1).1 _ (hc k).2)
    simpa using (hy _ (e k).2).1
  refine admissible_of_sum_translates_quadraticCharacter E n r M hM (D.sh L ⊔ D.sh L') ((Ideal.span {2} * conjI D.𝔪) • (L ⊓ L'))
    ((lev L hL).1.1.sup (lev L' hL').1.1) ?_
    (fg_of_le (Submodule.smul_le_right.trans inf_le_left) hL.1.1) ((X.κ0 / 4) • X.Gm) β t D.J
    (fun k k' => ((D.lam k : ℂˣ) : ℂ) * conj ((D.lam k' : ℂˣ) : ℂ)) (Rep D hn) _
    (fun h hh k y hy => (red_rows E r X n D hn k y hy).2 M hMm h hh) (fun Λ hΛ => ?_)
    fun Λ hΛ c hc x => ?_
  · rw [eq_top_iff, ← TensLat.span_of_selfD X (lev L hL).1]
    exact Submodule.span_mono (le_sup_left (a := D.sh L))
  · obtain ⟨s, hcard, hy, -⟩ := (phi L hL Λ hΛ).2.2.1 L' hL'
    obtain ⟨e, he⟩ := exists_index hcard (fun y h => (hy y h).2.1) fun y h => (hy y h).2.2
    exact ⟨fun k => e k, fun k => ⟨(hy _ (e k).2).1, (he k).1⟩⟩
  · have sb := (phi L hL Λ hΛ).2.1.1
    have sb' := (phi L' hL' Λ hΛ).2.1.1
    have hb := fun y => (TensVac.laws idx hs hev y sb).1
    have hb' := fun y => (TensVac.laws idx hs hev y sb').1
    rw [key L hL Λ hΛ c fun k => ⟨mono Λ (smul_mono_right _ inf_le_left) (hc k).1, (hc k).2⟩,
      key L' hL' Λ hΛ c fun k =>
        ⟨mono Λ (smul_mono_right _ inf_le_right) (hc k).1, (hc k).2⟩,
      dbl_sum idx hs hev _ _ (fun k => TensVac.sb_smul _ (hb _)) fun k => TensVac.sb_smul _ (hb' _)]
    simp only [Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
    rw [(GlobalTheory.T.doubledThetaTestFunction_sesquilinear_heisenberg E r X g bas idx n hs hev _ _ (hb _) (hb' _)).2.1,
      (GlobalTheory.T.doubledThetaTestFunction_sesquilinear_heisenberg E r X g bas idx n hs hev _ _ sb sb').2.2, (fromCols_mul_dblT _ _).1,
      (fromCols_mul_dblT _ _).2, funext (hu Λ hΛ)]
    rfl
end GlobalTheory.SW.DblAdm
