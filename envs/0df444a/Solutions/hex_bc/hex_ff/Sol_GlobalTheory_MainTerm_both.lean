-- Prove2me | solution 1 for GlobalTheory.MainTerm.both
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:32:08.707481+00:00
-- url     : https://prove2.me/submissions/64abd014-6672-44ca-bfab-b7356bcc92cf

import Mathlib
import Definitions.hex_46.hex_01.Def_Formalism_LocalToGlobal_CharacterGerms_LatticeInclusionFormsInjective
import Definitions.hex_7e.hex_fb.Def_Formalism_LocalToGlobal_CharacterGerms_CartesianBoundOnCurves
import Definitions.hex_4f.hex_de.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffIterateZero
import Definitions.hex_c0.hex_95.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_TwoMulChainStartIndexAddOneOfOdd
import Definitions.hex_61.hex_03.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_PowerSemilinearRankNullityModMaxIdealStatement
import Definitions.hex_f7.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ChainStepKernelRankLeModMaxIdealStatement
import Definitions.hex_8c.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IndependentModFirstCoeffChainLastStepStatement
import Definitions.hex_6a.hex_20.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_PairingKernelLeOfSaturatedSubmoduleStatement
import Definitions.hex_9d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsUnimodularMulEqNegOfIndependentModMaximalStatement
import Definitions.hex_16.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CoeffLeafGaugeSubMainTermEqZeroOnFirstAxisStatement
import Definitions.hex_5d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LeafCoordinateWeightNonnegOfAdaptedChainDataStatement
import Definitions.hex_4b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ZetaSeriesLeafMainTermCurveSystemStatement
import Definitions.hex_58.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_WeightGaugeSubMainTermLeafStatement
import Definitions.hex_14.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GaugeSubMainTermIntegralLowBidegreeStatement
import Definitions.hex_d9.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_RowDataAdaptedChainDataStatement
import Definitions.hex_f0.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_RowDataMainTermNormalFormAndLevelOne
import Theorems.hex_ac.hex_46.Thm_GlobalTheory_MainTerm_mainVec_rank
import Theorems.hex_f7.hex_ec.Thm_GlobalTheory_MainTerm_not_big_add_odd
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_fc.hex_59.Thm_Formalism_BaseCaseIdentities_OrdGE_sum
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_02.hex_10.Thm_Formalism_L2_FormalSeriesBounds_Sys_cur_zero_inl
import Theorems.hex_a3.hex_ad.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul_int
import Theorems.hex_45.hex_6b.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_one
import Theorems.hex_2c.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sum
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero
import Theorems.hex_12.hex_0b.Thm_Formalism_L2_FormalSeriesBounds_sysExists
import Theorems.hex_a5.hex_25.Thm_Formalism_L2_FormalSeriesBounds_tExistsUnique
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_82.hex_b4.Thm_GlobalTheory_AdaptedChain_tan_pure
import Theorems.hex_ae.hex_ca.Thm_GlobalTheory_MainTerm_Adapted_mainVec_int
import Theorems.hex_6b.hex_94.Thm_GlobalTheory_MainTerm_Adapted_mainVec_level_one
import Theorems.hex_f4.hex_9b.Thm_GlobalTheory_MainTerm_Adapted_mainVec_pure
import Theorems.hex_b2.hex_1b.Thm_GlobalTheory_MainTerm_Axis_VanishesOnFirstAxis_sum
import Theorems.hex_51.hex_39.Thm_GlobalTheory_MainTerm_Kn_eq
import Theorems.hex_51.hex_88.Thm_GlobalTheory_MainTerm_isSat_tan
import Theorems.hex_44.hex_b8.Thm_GlobalTheory_MainTerm_tan_pure
import Theorems.hex_6c.hex_7e.Thm_GlobalTheory_MainTerm_two_mul_chainStartIndex_add_one_of_odd
import Theorems.hex_35.hex_08.Thm_GlobalTheory_RowLaw_GoodPair_ee_one
import Theorems.hex_90.hex_88.Thm_GlobalTheory_RowLaw_GoodPair_ee_zero
import Theorems.hex_7f.hex_b9.Thm_GlobalTheory_T_coeff_leafGauge_sub_mainTerm_eq_zero_on_first_axis
import Theorems.hex_1d.hex_7e.Thm_GlobalTheory_T_exists_unimodular_mul_eq_neg_of_independent_mod_maximal
import Theorems.hex_85.hex_a8.Thm_GlobalTheory_T_gauge_sub_mainTerm_integral_lowBidegree
import Theorems.hex_01.hex_ca.Thm_GlobalTheory_T_leafCoordinate_weight_nonneg_of_adaptedChainData
import Theorems.hex_c6.hex_af.Thm_GlobalTheory_T_pairing_kernel_le_of_saturated_submodule
import Theorems.hex_25.hex_f8.Thm_GlobalTheory_T_powerSemilinear_rank_nullity_mod_maxIdeal
import Theorems.hex_26.hex_c8.Thm_GlobalTheory_T_rowData_adaptedChainData
import Theorems.hex_e1.hex_e6.Thm_GlobalTheory_T_weight_gauge_sub_mainTerm_leaf
import Theorems.hex_93.hex_0e.Thm_GlobalTheory_T_zetaSeries_leaf_mainTerm_curveSystem
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_63.hex_cc.Thm_ReciprocityTheory_PGsh_Up_FrobeniusGroupField_pair
import Theorems.hex_a0.hex_94.Thm_ReciprocityTheory_PGsh_Up_MulStable_sum
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.RowLaw.GoodPair.ee_one
attribute [local simp] GlobalTheory.RowLaw.GoodPair.ee_zero
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds GlobalTheory.MainTerm Classical
open Formalism.BaseCaseIdentities (Data Kn s0)
noncomputable section
open GlobalTheory GlobalTheory.MainTerm
variable {C : Type} [Field C] {V : VF C} {d : ℕ} [NeZero d] {I J : Fin 2 → Type}
  [∀ g, Fintype (I g)] [∀ g, Fintype (J g)]
namespace GlobalTheory.MainTerm
theorem _root_.solution (X : RowData C V d I J) (hA : X.Alt) (h5 : 5 ≤ V.l) (g : Fin 2) (a : ZMod d)
    (hb : X.big g a) (i : ℕ) (hi : Odd i) (hid : i < d) (U : Fin X.n → I g → C)
    (U' : Fin X.n → I (1 - g) → C) (hU : X.SatIn g a U)
    (hU' : X.SatIn (1 - g) (a + (i : ZMod d)) U') :
    ∃ (n0 : ℕ) (e : Fin n0 → I g → C) (v' : Fin X.n → I (1 - g) → C) (Φ : Fin X.n → Fin n0 → C),
      X.MConcl g a i U U' n0 e v' Φ ∧ X.CurveSystemVanishing g a i n0 e v' Φ ∧
        (i = 1 → X.MPlusConcl g a n0 e v' Φ) := by
  haveI := X.algClosed
  haveI := X.charZero
  obtain ⟨S, N1, D, hv, hl, hDi, hal, hty, hN1, A, hAint, hAeq⟩ :=
    GlobalTheory.T.rowData_adaptedChainData C V d I J X hA g a hb i hi hid U hU
  have h : Adapted S D a i := ⟨hv, hl, hDi, hal, hty⟩
  obtain ⟨m, c1, hm, hI1⟩ := mainVec_rank X hA g a hb i S D h N1 ⟨D.ι, D.ι_inj⟩ D.ι_lev
  have hΨint : ∀ c0 (u : I (1 - g) → C), (∀ k, V.Ge 0 (u k)) →
      V.Ge 0 (∑ κ : J g, ∑ k : I (1 - g), mainVec S D c0 κ * X.pair g κ k * u k) :=
    fun c0 u hu => VF.Ge.sum fun κ _ => VF.Ge.sum fun k _ =>
      ((h.mainVec_int c0 κ).mul_int (X.pair_int g κ k)).mul_int (hu k)
  obtain ⟨n0, c2, hn0, hI2⟩ := GlobalTheory.T.powerSemilinear_rank_nullity_mod_maxIdeal C V (Fin X.n) m X.j 1 le_rfl
    (fun δ b => ∑ κ : J g, ∑ k : I (1 - g), mainVec S D (D.ι (c1 δ)) κ * X.pair g κ k * U' b k)
    (fun δ b => hΨint _ _ (hU'.1.1 b))
    (by
      intro N x hx hxI hxM
      refine GlobalTheory.T.pairing_kernel_le_of_saturated_submodule C V d I J X g _ (not_big_add_odd X hA g a hb hi) U' hU' N
        (fun ν κ => ∑ δ, x ν δ * mainVec S D (D.ι (c1 δ)) κ)
        (fun ν κ => VF.Ge.sum fun δ _ => (hx ν δ).mul_int (h.mainVec_int _ _)) ?_ ?_ ?_
      · intro ν κ hκ
        simp [h.mainVec_pure _ κ hκ]
      · intro co hco hM
        refine hxI co hco (hI1 (fun δ => ∑ ν, co ν * x ν δ)
          (fun δ => VF.Ge.sum fun ν _ => (hco ν).mul_int (hx ν δ)) fun κ => ?_)
        convert hM κ using 1
        simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      · intro ν b
        convert hxM ν b using 1
        simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc, pow_one]
        rw [Finset.sum_comm (s := Finset.univ (α := Fin m))]
        refine Finset.sum_congr rfl fun κ _ => Finset.sum_comm)
  let em : Fin n0 ↪ I g := (c2.trans c1).trans ⟨D.ι, D.ι_inj⟩
  have hem : ∀ δ, D.lev (em δ) = 0 := fun δ => D.ι_lev _
  have hK : 0 < Kn i := by rw [Kn_eq hi]; omega
  have hemty : ∀ δ, (X.G g).ty (Sum.inl (em δ)) = a := fun δ => by
    rw [hty _ (by rw [hem]; exact hK), hem]; simp
  have hemal : ∀ δ x, S.al (em δ) 1 x = 0 := fun δ x =>
    h.al_one (D.pure_good _ (by rw [hem, hDi]; exact hK)) x
  obtain ⟨hn0n, Y, hYint, hYdet, hYΦ⟩ := GlobalTheory.T.exists_unimodular_mul_eq_neg_of_independent_mod_maximal C V X.n n0
    (fun b c => ∑ κ : J g, ∑ k : I (1 - g), mainVec S D (em c) κ * X.pair g κ k * U' b k)
    (fun b c => hΨint _ _ (hU'.1.1 b)) hI2
  let v' : Fin X.n → I (1 - g) → C := fun b x => ∑ b', Y b b' * U' b' x
  have hv'int : ∀ b k, V.Ge 0 (v' b k) := fun b k =>
    VF.Ge.sum fun b' _ => (hYint b b').mul_int (hU'.1.1 b' k)
  have hv'ty : ∀ b k, (X.G (1 - g)).ty (Sum.inl k) ≠ a + (i : ZMod d) → v' b k = 0 :=
    fun b k hk => by simp [v', hU'.2 _ k hk]
  have hety : ∀ c x, (X.G g).ty (Sum.inl x) ≠ a → S.tan (em c) x = 0 := fun c x hx =>
    tan_pure S _ x (by rw [hemty]; exact hx)
  have hS0 : ∀ g', Nonempty (Sys (X.G g')) := fun g' => by
    obtain ⟨S', -⟩ := sysExists (X.G g') (fun c x => if c = x then 1 else 0)
      (by intro c x; split_ifs; exacts [VF.Ge.one, VF.Ge.zero 0])
      (by
        intro c x hx
        rw [if_neg]
        rintro rfl
        exact hx rfl)
      (by
        have : (Matrix.of fun c x : I g' => if c = x then (1 : C) else 0) = 1 := by
          ext c x; simp [Matrix.one_apply]
        rw [this, Matrix.det_one, V.v.map_one])
    exact ⟨S'⟩
  obtain ⟨SS, rfl⟩ : ∃ SS : ∀ g', Sys (X.G g'), SS g = S :=
    ⟨Function.update (fun g' => (hS0 g').some) g S, by simp⟩
  choose t ht using fun g' => (tExistsUnique (X.G g') (SS g')).exists
  have hζ := GlobalTheory.T.zetaSeries_leaf_mainTerm_curveSystem C V d (I g) (J g) (X.G g) (SS g) _ D a i h hid (t g) (ht g) n0 em hem
  refine ⟨n0, fun δ => (SS g).tan (em δ), v',
    fun b c => ∑ κ : J g, ∑ k : I (1 - g), mainVec (SS g) D (em c) κ * X.pair g κ k * v' b k,
    ⟨⟨?_, hn0n⟩, isSat_tan _ em, ⟨fun c => A (c1 (c2 c)), fun c b => hAint _ b, fun c x => ?_⟩,
      ⟨Y, hYint, hYdet, fun b x => rfl⟩, fun b c => hΨint _ _ (hv'int b), fun b c hb => ?_, ?_,
      fun μ hμ => GlobalTheory.T.coeff_leafGauge_sub_mainTerm_eq_zero_on_first_axis C V d I J X g a i _ _ _ _ _ μ hμ⟩,
    ⟨SS g, t g, em, fun c => mainVec (SS g) D (em c), ht g, fun c => rfl, hemal,
      fun c κ => h.mainVec_int _ _, fun b c => rfl, hζ⟩, ?_⟩
  · have h1 := two_mul_chainStartIndex_add_one_of_odd hi
    rw [Kn_eq hi] at hN1
    have h2 : (i + 1) * X.j' = (s0 i + 1 + 1) * X.j' + s0 i * X.j' := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
  · exact ((SS g).cur_zero_inl _ x).symm.trans (hAeq _ x)
  · rw [← hYΦ b c hb]
    simp only [v', Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ (α := Fin X.n))]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · exact GlobalTheory.T.weight_gauge_sub_mainTerm_leaf C V d I J X hA h5 g a i hi hid SS t ht n0 X.n _ v'
      (fun c => mainVec (SS g) D (em c)) hety hv'int hv'ty
      (GlobalTheory.T.leafCoordinate_weight_nonneg_of_adaptedChainData C V d (I g) (J g) (X.G g) (SS g) _ D a i h (t g) (ht g) n0 em hem) hζ
  · rintro rfl
    simp only [fun c => funext (h.mainVec_level_one (hem c))]
    exact GlobalTheory.T.gauge_sub_mainTerm_integral_lowBidegree C V d I J X hA hid g a SS t ht n0 em v' hemty hemal hv'int hv'ty
end GlobalTheory.MainTerm
