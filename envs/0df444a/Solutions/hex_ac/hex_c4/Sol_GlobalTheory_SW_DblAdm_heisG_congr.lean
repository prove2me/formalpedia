-- Prove2me | solution 1 for GlobalTheory.SW.DblAdm.heisG_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T12:33:56.684219+00:00
-- url     : https://prove2.me/submissions/0baacd09-143c-4dfb-b4c0-642e4ffb3570

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_ea.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledThetaTestFunctionSesquilinearHeisenbergStatement
import Definitions.hex_5b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledVacuumEqHermitianCharacterStatement
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_62.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariantStatement
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_3c.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdmissibleDoubledHermitianThetaFamily
import Theorems.hex_9f.hex_12.Thm_GlobalTheory_SW_DblAdm_cop_nat
import Theorems.hex_80.hex_12.Thm_GlobalTheory_SW_DblAdm_smul_mem_tens
import Theorems.hex_24.hex_92.Thm_GlobalTheory_DualFamily_isIntegral_cc
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_7a.hex_06.Thm_GlobalTheory_SW_Base_isIntegral_cc
import Theorems.hex_b9.hex_ac.Thm_GlobalTheory_SW_Base_mem_stdL
import Theorems.hex_7f.hex_10.Thm_GlobalTheory_SW_Lev_EF_add_left
import Theorems.hex_9d.hex_5c.Thm_GlobalTheory_SW_Lev_O_smul
import Theorems.hex_23.hex_78.Thm_GlobalTheory_SW_Lev_loc_loc
import Theorems.hex_9f.hex_c7.Thm_GlobalTheory_SW_Lev_mem_of_loc
import Theorems.hex_67.hex_cd.Thm_GlobalTheory_SW_Lev_selfD_idq
import Theorems.hex_c4.hex_d7.Thm_GlobalTheory_SW_Lev_smul_le_idq
import Theorems.hex_85.hex_50.Thm_GlobalTheory_SW_Lev_smul_map_mem
import Theorems.hex_da.hex_bc.Thm_GlobalTheory_SW_RecSum_cop_mul
import Theorems.hex_54.hex_29.Thm_GlobalTheory_SW_RecSum_cop_nat
import Theorems.hex_91.hex_1d.Thm_GlobalTheory_SW_TensLat_int_smul_mem
import Theorems.hex_88.hex_78.Thm_GlobalTheory_SW_TensLat_mem_tens_iff
import Theorems.hex_38.hex_a3.Thm_GlobalTheory_SW_TensLat_smul_mem_tens
import Theorems.hex_5e.hex_a7.Thm_GlobalTheory_SW_TensLat_tens_selfDual
import Theorems.hex_52.hex_db.Thm_GlobalTheory_SW_TensLat_tens_selfDual_semichar_index
import Theorems.hex_9d.hex_2c.Thm_GlobalTheory_SW_TensVac_Good_eps_two
import Theorems.hex_c6.hex_c1.Thm_GlobalTheory_SW_TensVac_laws
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_0a.hex_0e.Thm_GlobalTheory_TraceDualMin_isIntegral_cc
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
import Theorems.hex_1b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_add_mem
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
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
namespace GlobalTheory.SW.DblAdm
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (g : ℕ) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (n : ℕ), IsSympl X bas → Even n → ∀ (D : Level X) (M : ℕ), (M : 𝓞 E) ∈ D.𝔪 → ∀ L ∈ D.lats, ∀ Λ ∈ Vset E n M, ∀ u : TF n g, IsVac X bas D.w (tens Λ (D.sh L)) u → ∀ y ∈ tens Λ ((Ideal.span {2} * conjI D.𝔪) • L), ∀ y' ∈ tens Λ ((Ideal.span {2} * conjI D.𝔪) • L), (∀ k, Cong X D.𝔪 (y k) (y' k)) → heisG X bas y u = heisG X bas y' u := by
  intro E _ _ _ r X g bas idx n hs hev D M hM L hL Λ hΛ u hu y hy y' hy' hc
  have half : ∀ v ∈ (Ideal.span {2} * conjI D.𝔪) • L, (2⁻¹ : E) • v ∈ L := fun v hv => by
    rw [Submodule.mul_smul] at hv
    refine Submodule.smul_induction_on hv (fun a ha x hx => ?_) fun x x' hx hx' => ?_
    · obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      have : (2⁻¹ : E) • (b * 2) • x = b • x := by
        rw [Lev.O_smul, Lev.O_smul, smul_smul]
        congr 1
        rw [show ((b * 2 : 𝓞 E) : E) = b * 2 from by push_cast; rfl]
        field_simp
      rw [this]
      exact L.smul_mem _ (Submodule.smul_le_right hx)
    · rw [smul_add]; exact add_mem hx hx'
  have hsh : SelfD X (D.sh L) := Lev.selfD_idq D.ne_bot D.proper D.cop hL.1
  have h2 : ∀ w : Matrix (Fin n) (Fin r) E, w = (2⁻¹ : E) • w + (2⁻¹ : E) • w := fun w => by
    rw [← add_smul]; norm_num
  have hzL : y - y' ∈ tens Λ L := by
    simpa using smul_mem_tens (a := 1) (K' := L)
      (fun v hv => by simpa using Submodule.smul_le_right hv) (sub_mem hy hy')
  have hz : (2⁻¹ : E) • (y - y') ∈ tens Λ (D.sh L) := by
    refine (TensLat.mem_tens_iff hΛ _ _).2 fun w hw => Lev.smul_le_idq _ _ _ ?_
    refine Lev.mem_of_loc ((TensLat.mem_tens_iff hΛ _ _).1
      (smul_mem_tens half (sub_mem hy hy')) w hw) le_rfl ?_
    obtain ⟨s, -, hsM, hsw, -⟩ := hΛ.2.2
    obtain ⟨t, ht, -, htL⟩ := hL.2
    refine Lev.loc_loc D.odd.symm (Lev.loc_loc (cop_nat hsM hM) ?_)
    have : (s : 𝓞 E) • (2 : 𝓞 E) • TensLat.ctr ((2⁻¹ : E) • (y - y')) w =
        ∑ k, cc (((s : E) • w) k) • (y k - y' k) := by
      funext a
      change (s : E) * (2 * TensLat.ctr ((2⁻¹ : E) • (y - y')) w a) = _
      simp only [TensLat.ctr, Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      change (s : E) * (2 * (cc (w k) * (2⁻¹ * (y k a - y' k a)))) =
        cc ((s : E) * w k) * (y k a - y' k a)
      simp only [cc, map_mul, map_natCast]
      field_simp
    rw [this]
    refine Submodule.sum_mem _ fun k _ => TensLat.int_smul_mem
      (Base.isIntegral_cc ((Base.mem_stdL _).1 (hsw w hw) k)) ?_
    obtain ⟨t', ht', h⟩ := hc k
    exact ⟨t * t', Lev.cop_mul ht.of_mul_right_left ht', by
      rw [mul_smul]; exact Lev.smul_map_mem LinearMap.id htL h⟩
  obtain ⟨g1, g2, g3, -⟩ := TensLat.tens_selfDual_semichar_index E r X g bas idx n hs hev D.w
    D.w_int D.w_tr _ hsh M Λ hΛ
  have e1 := TensVac.Good.eps_two (A := tens Λ (D.sh L)) hs ⟨g1, g2, g3⟩ hz
  rw [two_smul, ← h2] at e1
  have e2 := hu.2.2 _ (add_mem hz hz)
  rw [← h2, e1, one_smul] at e2
  obtain ⟨m, hm⟩ := (TensLat.tens_selfDual hΛ hL.1 _).1 (smul_mem_tens half hy') _ hzL
  have e3 : ∑ k, EF X (y' k) ((y - y') k) = 2 * m := by
    rw [two_mul, ← hm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Lev.EF_add_left]
    exact congrArg (EF X · _) (congrFun (h2 y') k)
  have e4 := (TensVac.laws idx hs hev y' hu.1).2.2.1 (y - y')
  rw [e2, e3, add_sub_cancel] at e4
  rw [e4, show -(π * I * ((2 * m : ℚ) : ℂ)) = ((-m : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I, one_smul]
end GlobalTheory.SW.DblAdm
