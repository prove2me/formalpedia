-- Prove2me | solution 1 for GlobalTheory.MainTermWeight.weight_gauge_sub_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:06:30.110525+00:00
-- url     : https://prove2.me/submissions/187c2a88-a644-4faa-8dfb-2c722948b9a2

import Mathlib
import Definitions.hex_46.hex_01.Def_Formalism_LocalToGlobal_CharacterGerms_LatticeInclusionFormsInjective
import Definitions.hex_7e.hex_fb.Def_Formalism_LocalToGlobal_CharacterGerms_CartesianBoundOnCurves
import Definitions.hex_4f.hex_de.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffIterateZero
import Definitions.hex_c0.hex_95.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_TwoMulChainStartIndexAddOneOfOdd
import Definitions.hex_fe.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_FactorizationLeFourFifteenths
import Definitions.hex_35.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_WeightSubstNonneg
import Definitions.hex_16.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CoeffLeafGaugeSubMainTermEqZeroOnFirstAxisStatement
import Definitions.hex_d1.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_PderivLeafGaugeEqPairingAddIntegralStatement
import Definitions.hex_25.hex_32.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_HPullWUpGTwoGroupEmbeddingEqRenameStatement
import Definitions.hex_a8.hex_90.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LinearSubstCoordinateWeightNonnegRadiusStatement
import Definitions.hex_e6.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_WeightGaugeSubMainTermLeaf
import Theorems.hex_3f.hex_bd.Thm_GlobalTheory_MainTermWeight_wtNonneg_rename
import Theorems.hex_74.hex_8f.Thm_GlobalTheory_MainTermWeight_wtNonneg_add
import Theorems.hex_34.hex_71.Thm_GlobalTheory_MainTermWeight_wtNonneg_sum
import Theorems.hex_34.hex_1c.Thm_GlobalTheory_MainTermWeight_wtNonneg_smul
import Theorems.hex_e0.hex_57.Thm_GlobalTheory_MainTermWeight_le_add_coe_iff
import Theorems.hex_dc.hex_34.Thm_GlobalTheory_MainTermWeight_radius_one
import Theorems.hex_de.hex_2e.Thm_GlobalTheory_MainTermWeight_radius_two
import Theorems.hex_e6.hex_ca.Thm_GlobalTheory_MainTermWeight_constantCoeff_linPull
import Theorems.hex_ce.hex_b4.Thm_GlobalTheory_MainTermWeight_pderiv_mainM
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_fc.hex_59.Thm_Formalism_BaseCaseIdentities_OrdGE_sum
import Theorems.hex_a3.hex_ad.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul_int
import Theorems.hex_2c.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sum
import Theorems.hex_b2.hex_1b.Thm_GlobalTheory_MainTerm_Axis_VanishesOnFirstAxis_sum
import Theorems.hex_7f.hex_b9.Thm_GlobalTheory_T_coeff_leafGauge_sub_mainTerm_eq_zero_on_first_axis
import Theorems.hex_f7.hex_d8.Thm_GlobalTheory_T_hPullW_upG_twoGroupEmbedding_eq_rename
import Theorems.hex_9a.hex_e5.Thm_GlobalTheory_T_linearSubst_coordinate_weight_nonneg_radius
import Theorems.hex_ea.hex_06.Thm_GlobalTheory_T_pderiv_leafGauge_eq_pairing_add_integral
import Theorems.hex_4a.hex_0c.Thm_GlobalTheory_WeightSubst_weight_subst_nonneg
import Theorems.hex_0c.hex_65.Thm_GlobalTheory_weight_of_weight_pderiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds GlobalTheory.MainTerm Classical
open GlobalTheory GlobalTheory.MainTermWeight
open GlobalTheory.WeightSubst
variable {C : Type} [Field C]
namespace GlobalTheory.MainTermWeight
theorem _root_.solution : ∀ (C : Type) [Field C] (V : VF C) (d : ℕ) [NeZero d] (I J : Fin 2 → Type) [∀ g, Fintype (I g)] [∀ g, Fintype (J g)] (X : RowData C V d I J), X.Alt → 5 ≤ V.l → ∀ (g : Fin 2) (a : ZMod d) (i : ℕ), Odd i → i < d → ∀ (S : ∀ g, Sys (X.G g)) (t : ∀ g, I g → MvPowerSeries (I g) C), (∀ g, (S g).IsT (t g)) → ∀ (N M : ℕ) (e : Fin N → I g → C) (v' : Fin M → I (1 - g) → C) (Φt : Fin N → J g → C), (∀ c x, (X.G g).ty (Sum.inl x) ≠ a → e c x = 0) → (∀ b k, V.Ge 0 (v' b k)) → (∀ b k, (X.G (1 - g)).ty (Sum.inl k) ≠ a + (i : ZMod d) → v' b k = 0) → (∀ c, WtGe1 V i 0 (linPull e (t g c))) → (∀ κ : J g, (X.G g).ty (Sum.inr κ) = a + (i : ZMod d) → WtGe1 V i 0 (linPull e ((S g).ze (t g) κ) - ((V.l : C) ^ expE V.l i)⁻¹ • ∑ δ : Fin N, Φt δ κ • (MvPowerSeries.X δ : MvPowerSeries (Fin N) C) ^ (V.l ^ i))) → WtGe2 V i (1 / ((V.l : ℝ) - 1)) (X.hM g a i e v' - mainM V i (fun b c => ∑ κ : J g, ∑ k : I (1 - g), Φt c κ * X.pair g κ k * v' b k)) := by
  intro C _ V d _ I J _ _ X hA hl g a i hi hid S t ht N M e v' Φt he hv hv' hT hZ
  haveI := X.charZero
  have hl0 : V.l ≠ 0 := V.l_prime.ne_zero
  have hpull := GlobalTheory.T.hPullW_upG_twoGroupEmbedding_eq_rename C I g (Fin N) (Fin M) e v'
  have key := GlobalTheory.weight_of_weight_pderiv C V.v V.l V.l_prime V.v_l hl i (Fin N) (Fin M)
    (X.hM g a i e v' - mainM V i (fun b c => ∑ κ : J g, ∑ k : I (1 - g), Φt c κ * X.pair g κ k * v' b k))
    hi.pos ?_ ?_
  · intro μ
    rw [le_add_coe_iff]
    convert key μ using 3
    rw [Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type, radius_one _ _ hl0, radius_two]
    simp only [Sum.elim_inl, Sum.elim_inr]
    push_cast
    rw [Finset.sum_mul, Finset.sum_mul]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · intro α hα
    by_contra hn
    push Not at hn
    exact hα (GlobalTheory.T.coeff_leafGauge_sub_mainTerm_eq_zero_on_first_axis C V d I J X g a i _ _ e v' _ α hn)
  · intro b
    set ρ : Fin N ⊕ Fin M → ℝ := Sum.elim (fun _ => 1 / ((V.l : ℝ) ^ 2 - 1) + 3 / (8 * (V.l : ℝ) ^ i))
      (fun _ => 1 / ((V.l : ℝ) - 1)) with hρ
    have hinl : ∀ F : MvPowerSeries (Fin N) C, WtGe1 V i 0 F →
        WtNonneg V.v ρ (MvPowerSeries.rename (Sum.inl : Fin N → Fin N ⊕ Fin M) F) := by
      intro F hF
      refine wtNonneg_rename V.v Function.Embedding.inl ρ
        (1 / ((V.l : ℝ) ^ 2 - 1) + 3 / (8 * (V.l : ℝ) ^ i)) (fun _ => rfl) F fun μ => ?_
      have := hF μ
      rw [le_add_coe_iff, radius_one _ _ hl0, zero_sub] at this
      exact this
    obtain ⟨γ, hγ, hd⟩ := GlobalTheory.T.pderiv_leafGauge_eq_pairing_add_integral C V d I J X hA g a i hi hid S t ht (Fin N) (Fin M) e v' he hv hv' b
    have hE : MvPowerSeries.pderiv C (Sum.inr b)
        (X.hM g a i e v' - mainM V i (fun b c => ∑ κ : J g, ∑ k : I (1 - g), Φt c κ * X.pair g κ k * v' b k)) =
        MvPowerSeries.subst (fun w : WV I => hPullW (upG w.1 (t w.1 w.2)) (fun c => toW g (e c))
          (fun b => toW (1 - g) (v' b))) γ + ∑ κ : J g, (∑ k, X.pair g κ k * v' b k) •
          MvPowerSeries.rename (Sum.inl : Fin N → Fin N ⊕ Fin M) (linPull e ((S g).ze (t g) κ) -
            ((V.l : C) ^ expE V.l i)⁻¹ • ∑ δ : Fin N,
              Φt δ κ • (MvPowerSeries.X δ : MvPowerSeries (Fin N) C) ^ (V.l ^ i)) := by
      rw [map_sub, hd, pderiv_mainM, add_sub_assoc]
      congr 1
      simp only [hpull.1, map_sub, smul_sub, Finset.sum_sub_distrib, map_smul, map_sum, map_pow,
        MvPowerSeries.rename_X]
      congr 1
      simp only [Finset.smul_sum, smul_smul]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_smul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun κ _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    change WtNonneg V.v ρ _
    rw [hE]
    have hw : ∀ g' : Fin 2, g' = g ∨ g' = 1 - g := by
      have : ∀ g g' : Fin 2, g' = g ∨ g' = 1 - g := by decide
      exact this g
    refine wtNonneg_add _ _ ?_ (wtNonneg_sum _ _ _ fun κ _ => ?_)
    · refine weight_subst_nonneg C V.v _ _ ρ γ _ hγ ?_ ?_
      · rintro ⟨g', x⟩
        rcases hw g' with rfl | rfl
        · simp only [hpull.1, MvPowerSeries.constantCoeff_rename]
          exact constantCoeff_linPull _ _ ((ht _).1 x)
        · simp only [hpull.2, MvPowerSeries.constantCoeff_rename]
          exact constantCoeff_linPull _ _ ((ht _).1 x)
      · rintro ⟨g', x⟩
        rcases hw g' with rfl | rfl
        · simp only [hpull.1]
          exact hinl _ (hT x)
        · simp only [hpull.2]
          refine wtNonneg_rename V.v Function.Embedding.inr ρ (1 / ((V.l : ℝ) - 1)) (fun _ => rfl) _ fun μ => ?_
          have := GlobalTheory.T.linearSubst_coordinate_weight_nonneg_radius C V d _ _ (X.G (1 - g)) (S _) (t _) (ht _) M v' hv x μ
          unfold VF.Ge at this
          rw [mul_one_div]
          exact this
    · by_cases hκ : (X.G g).ty (Sum.inr κ) = a + (i : ZMod d)
      · exact wtNonneg_smul V ρ (VF.Ge.sum fun k _ => (X.pair_int g κ k).mul_int (hv b k))
          (hinl _ (hZ κ hκ))
      · have : ∑ k, X.pair g κ k * v' b k = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hk : (X.G (1 - g)).ty (Sum.inl k) = a + (i : ZMod d)
          · rw [X.pair_type g κ k (by rw [hk]; exact hκ), zero_mul]
          · rw [hv' b k hk, mul_zero]
        rw [this, zero_smul]
        intro α
        simp
end GlobalTheory.MainTermWeight
