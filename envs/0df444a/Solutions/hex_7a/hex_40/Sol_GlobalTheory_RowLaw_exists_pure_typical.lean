-- Prove2me | solution 1 for GlobalTheory.RowLaw.exists_pure_typical
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:05:02.71812+00:00
-- url     : https://prove2.me/submissions/3ecb900e-74a3-44c1-89b4-ab7116e9a571

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_32.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GaugedFormalGroupCurveLogarithmsAddSubgroupRescaStatement
import Definitions.hex_12.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CurveLogarithmsInvNatCastSmulMemStatement
import Definitions.hex_0c.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_PowExponentPartMemGaugedCurveLogarithmsStatement
import Definitions.hex_c8.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AdjointEndPairMemGaugedCurveLogarithmsStatement
import Definitions.hex_69.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsPureTypicalCurveWithIntegralTangent
import Theorems.hex_18.hex_e2.Thm_GlobalTheory_RowLaw_PureTypical_tyS_smul
import Theorems.hex_2e.hex_56.Thm_GlobalTheory_RowLaw_PureTypical_tyS_sum
import Theorems.hex_66.hex_fa.Thm_GlobalTheory_RowLaw_PureTypical_exists_start
import Theorems.hex_8a.hex_e4.Thm_GlobalTheory_RowLaw_PureTypical_pure_mem
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_88.hex_4d.Thm_Formalism_L2_FormalSeriesBounds_tyS_add
import Theorems.hex_4d.hex_48.Thm_Formalism_L2_FormalSeriesBounds_tyS_zero
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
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
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds Formalism.L2.Pj GlobalTheory.RowLaw ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.RowLaw
open PureTypical
namespace GlobalTheory.RowLaw
theorem _root_.solution : ∀ (C : Type) [Field C] (V : VF C) (d : ℕ) [NeZero d] (I : Fin 2 → Type) [∀ g, Fintype (I g)] (κ : Type) [Fintype κ] (X : RawChart C d I κ), RLaw X V → HasProj X V → ∀ g, HasTeich X V g → ∀ (a : ZMod d) (w : I g → C), (∀ c, V.Ge 0 (w c)) → (∀ c, X.tyC g (Sum.inl c) ≠ a → w c = 0) → ∃ x ∈ X.TySet V g, x 0 = Sum.elim w 0 ∧ ∀ (i : ℕ) n, X.tyC g n ≠ a + i → x i n = 0 := by
  intro C _ V d _ I _ κ _ X hR hP g hT a w hw hwa
  classical
  have hl := V.l_prime.two_le
  have hwa' : ∀ c, X.ty g c ≠ a → w c = 0 := hwa
  obtain ⟨b, e, hbe, hb0, he0⟩ := exists_start hR hP g w hw
  obtain ⟨γ, lam, hγ, hlam, h1, h2⟩ := pure_mem hR hT a hbe
  set b' : ℕ → I g → C := fun s c => if X.ty g c = a + s then b s c else 0 with hb'
  set e' : ℕ → JJ I g → C := fun s q => if X.ty (1 - g) q = a + s then e s q else 0 with he'
  have hb'0 : b' 0 = w := by
    funext c
    simp only [hb', Nat.cast_zero, add_zero, hb0]
    split_ifs with h
    · rfl
    · exact (hwa' c h).symm
  refine ⟨fun s => Sum.elim (b' s) fun q => e' s q +
    ∑ c, if X.ty g c = X.ty (1 - g) q then X.sg1 (X.u g c) (X.u (1 - g) q) * b' s c else 0,
    ⟨γ, lam, hγ, hlam, fun i => ?_, fun q => ?_⟩, ?_, ?_⟩
  · rw [h1 i]
    simp only [emb, Sum.elim_inl, ← tyS_smul hl]
    exact tyS_sum hl _ _
  · rw [← h2 q]
    simp only [emb, Sum.elim_inl, Sum.elim_inr]
    rw [tyS_add hl, tyS_sum hl]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs
    · exact tyS_smul hl _ _
    · exact tyS_zero
  · funext n
    cases n with
    | inl c => simp only [Sum.elim_inl, hb'0]
    | inr q =>
      simp only [Sum.elim_inr, hb'0, he', Nat.cast_zero, add_zero, Pi.zero_apply]
      split_ifs with h
      · rw [he0, neg_add_eq_zero]
        refine Finset.sum_congr rfl fun c _ => ?_
        split_ifs with hc
        · rfl
        · rw [hwa' c (by rwa [← h]), mul_zero]
      · rw [zero_add]
        refine Finset.sum_eq_zero fun c _ => ?_
        split_ifs with hc
        · rw [hwa' c (by rwa [hc]), mul_zero]
        · rfl
  · intro i n hn
    cases n with
    | inl c =>
      have hn' : X.ty g c ≠ a + i := hn
      simp only [Sum.elim_inl, hb', if_neg hn']
    | inr q =>
      have hn' : X.ty (1 - g) q ≠ a + i := hn
      simp only [Sum.elim_inr, he', if_neg hn', zero_add]
      refine Finset.sum_eq_zero fun c _ => ?_
      split_ifs with hc
      · simp only [hb', hc, if_neg hn', mul_zero]
      · rfl
end GlobalTheory.RowLaw
