-- Prove2me | solution 1 for GlobalTheory.SW.DblAdm.red_rows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:25:20.243488+00:00
-- url     : https://prove2.me/submissions/23e5ee15-aed2-43ab-8edf-924df6a3c7fc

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
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_67.hex_ce.Thm_GlobalTheory_SW_Lev_cong_iff
import Theorems.hex_91.hex_16.Thm_GlobalTheory_SW_Lev_cong_of_red
import Theorems.hex_c5.hex_0b.Thm_GlobalTheory_SW_Lev_cong_symm
import Theorems.hex_f8.hex_c9.Thm_GlobalTheory_SW_Lev_cong_trans
import Theorems.hex_2d.hex_cd.Thm_GlobalTheory_SW_Lev_le_loc
import Theorems.hex_23.hex_78.Thm_GlobalTheory_SW_Lev_loc_loc
import Theorems.hex_30.hex_b0.Thm_GlobalTheory_SW_Lev_loc_mono
import Theorems.hex_fb.hex_d5.Thm_GlobalTheory_SW_Lev_red_congr
import Theorems.hex_ad.hex_46.Thm_GlobalTheory_SW_RecSum_cong_symm
import Theorems.hex_c2.hex_87.Thm_GlobalTheory_SW_RecSum_cong_trans
import Theorems.hex_54.hex_29.Thm_GlobalTheory_SW_RecSum_cop_nat
import Theorems.hex_9c.hex_07.Thm_GlobalTheory_SW_RecSum_red_congr
import Theorems.hex_91.hex_1d.Thm_GlobalTheory_SW_TensLat_int_smul_mem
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
import Theorems.hex_1b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_add_mem
import Theorems.hex_68.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_zero_mem
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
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
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (n : ℕ) (D : Level X) (hn : r ≤ n) (k : GL (Fin r) (𝓞 E ⧸ D.𝔪)) (y : Matrix (Fin n) (Fin r) E), (D.Red (fun i => y (Fin.castLE hn i)) k ∧ ∀ j : Fin n, r ≤ (j : ℕ) → Cong X D.𝔪 (y j) 0) → (∀ y' : Matrix (Fin n) (Fin r) E, (D.Red (fun i => y' (Fin.castLE hn i)) k ∧ ∀ j : Fin n, r ≤ (j : ℕ) → Cong X D.𝔪 (y' j) 0) → ∀ j, Cong X D.𝔪 (y j) (y' j)) ∧ ∀ M : ℕ, (M : 𝓞 E) ∈ D.𝔪 → ∀ h : Matrix (Fin n) (Fin n) E, (∃ s : ℕ, 0 < s ∧ s.Coprime M ∧ ∃ z : Matrix (Fin n) (Fin n) E, IntM z ∧ (s : E) • (h - 1) = (M : E) • z) → (D.Red (fun i => (h * y) (Fin.castLE hn i)) k ∧ ∀ j : Fin n, r ≤ (j : ℕ) → Cong X D.𝔪 ((h * y) j) 0) := by
  intro E _ _ _ r X n D hn k y hy
  refine ⟨fun y' hy' j => ?_, fun M hM h ⟨s, _, hs, z, hz, e⟩ => ?_⟩
  · rcases lt_or_ge (j : ℕ) r with hj | hj
    · exact Lev.cong_of_red hy.1 hy'.1 ⟨j, hj⟩
    · exact Lev.cong_trans (hy.2 j hj) (Lev.cong_symm (hy'.2 j hj))
  have h0 : ∀ u v, Cong X D.𝔪 u v → v ∈ X.Λ → u ∈ Lev.loc D.𝔪 X.Λ := fun u v huv hv => by
    simpa using add_mem (Lev.loc_mono Submodule.smul_le_right (Lev.cong_iff.1 huv))
      (Lev.le_loc _ hv)
  have h1 : ∀ j, y j ∈ Lev.loc D.𝔪 X.Λ := fun j => by
    rcases lt_or_ge (j : ℕ) r with hj | hj
    · obtain ⟨k', -, hk'⟩ := hy.1
      exact h0 _ _ (hk' ⟨j, hj⟩) (Submodule.sum_mem _ fun i _ => X.Λ.smul_mem _ (D.β_mem i))
    · exact h0 _ _ (hy.2 j hj) (zero_mem _)
  have h2 : ∀ j, Cong X D.𝔪 ((h * y) j) (y j) := fun j => by
    refine Lev.cong_iff.2 (Lev.loc_loc (cop_nat hs hM) ?_)
    have : (s : 𝓞 E) • ((h * y) j - y j) = ∑ i, z j i • (M : 𝓞 E) • y i := by
      have e' : (s : E) • (h * y - y) = (M : E) • (z * y) := by
        rw [← Matrix.smul_mul, ← e, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul]
      funext a
      have : (s : E) * ((h * y) j a - y j a) = (M : E) * (z * y) j a := congrFun (congrFun e' j) a
      change (s : E) * ((h * y) j a - y j a) = (∑ i, z j i • (M : E) • y i) a
      rw [this, Matrix.mul_apply, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    rw [this]
    refine Submodule.sum_mem _ fun i _ => TensLat.int_smul_mem (hz j i) ?_
    obtain ⟨t, ht, hy⟩ := h1 i
    exact ⟨t, ht, by rw [smul_comm]; exact Submodule.smul_mem_smul hM hy⟩
  exact ⟨Lev.red_congr (fun i => h2 _) hy.1, fun j hj => Lev.cong_trans (h2 j) (hy.2 j hj)⟩
end GlobalTheory.SW.DblAdm
