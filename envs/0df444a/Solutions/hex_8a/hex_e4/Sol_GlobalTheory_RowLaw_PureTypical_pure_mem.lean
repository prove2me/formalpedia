-- Prove2me | solution 1 for GlobalTheory.RowLaw.PureTypical.pure_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:53:36.834491+00:00
-- url     : https://prove2.me/submissions/bf3cc2cb-dbf7-49ec-b76c-a8e7a68cf2d8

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
import Theorems.hex_a9.hex_a1.Thm_GlobalTheory_RowLaw_PureTypical_tyS_rescale
import Theorems.hex_be.hex_11.Thm_GlobalTheory_RowLaw_PureTypical_ge_of_pow_eq_one
import Theorems.hex_70.hex_e4.Thm_GlobalTheory_RowLaw_PureTypical_mean_pow
import Theorems.hex_ae.hex_de.Thm_GlobalTheory_RowLaw_PureTypical_emb_add
import Theorems.hex_87.hex_9c.Thm_GlobalTheory_RowLaw_PureTypical_emb_smul
import Theorems.hex_36.hex_b4.Thm_GlobalTheory_RowLaw_PureTypical_emb_zero
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_c2.hex_10.Thm_GlobalTheory_RowLaw_CvEnd_emb_zero
import Theorems.hex_02.hex_67.Thm_GlobalTheory_RowLaw_TypPart_ge_of_pow_eq_one
import Theorems.hex_59.hex_e5.Thm_GlobalTheory_T_adjointEndPair_mem_gaugedCurveLogarithms
import Theorems.hex_32.hex_f9.Thm_GlobalTheory_T_curveLogarithms_inv_natCast_smul_mem
import Theorems.hex_dc.hex_07.Thm_GlobalTheory_T_gaugedFormalGroupCurveLogarithms_addSubgroup_rescale
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec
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
open GlobalTheory GlobalTheory.RowLaw GlobalTheory.RowLaw.PureTypical
variable {C : Type} [Field C]
variable {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ]
variable [NeZero d] {X : RawChart C d I κ} {V : VF C}
namespace GlobalTheory.RowLaw.PureTypical
theorem _root_.solution (hR : RLaw X V) {g : Fin 2} (hT : HasTeich X V g) (a : ZMod d) {b : ℕ → I g → C}
    {e : ℕ → JJ I g → C} (h : emb X V.l g b e ∈ Cv X V g) :
    emb X V.l g (fun s c => if X.ty g c = a + s then b s c else 0)
      (fun s q => if X.ty (1 - g) q = a + s then e s q else 0) ∈ Cv X V g := by
  classical
  have hl := V.l_prime.two_le
  obtain ⟨N, ζ, M, M', hN, hζN, hinj, hζl, hEnd, hM, hM'⟩ := hT
  obtain ⟨hzero, hadd, -, hres⟩ := GlobalTheory.T.gaugedFormalGroupCurveLogarithms_addSubgroup_rescale C V d I κ X hR g
  have hNC : (N : C) ≠ 0 := by
    intro h0
    rw [h0, V.v.map_zero] at hN
    exact WithTop.top_ne_zero hN
  have hN0 : N ≠ 0 := by rintro rfl; simp at hNC
  have hζs : ∀ s : ℕ, ζ a ^ (V.l ^ s) = ζ (a + s) := by
    intro s
    induction s with
    | zero => simp
    | succ s ih => rw [pow_succ, pow_mul, ih, Nat.cast_succ, ← add_assoc, hζl]
  have hstep : ∀ (b : ℕ → I g → C) (e : ℕ → JJ I g → C), emb X V.l g b e ∈ Cv X V g →
      emb X V.l g (fun s c => (ζ (X.ty g c) * (ζ (a + s))⁻¹) * b s c)
        (fun s q => (ζ (X.ty (1 - g) q) * (ζ (a + s))⁻¹) * e s q) ∈ Cv X V g := by
    intro b e h
    have h1 := hres (ζ a)⁻¹ (ge_of_pow_eq_one V hN0 (by rw [inv_pow, hζN, inv_one])) _ h
    have h2 := GlobalTheory.T.adjointEndPair_mem_gaugedCurveLogarithms C V d I κ X hR g M M' (fun q => ζ (X.ty (1 - g) q)) hEnd
      (fun q => ge_of_pow_eq_one V hN0 (hζN _)) hM' _ h1
    convert h2 using 1
    refine Prod.ext (funext fun i => ?_) (funext fun q => ?_)
    · simp only [emb, ← tyS_rescale hl, ← tyS_smul hl]
      rw [← tyS_sum hl]
      congr 1
      funext s
      simp only [inv_pow, hζs, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      have := congrFun (hM c) i
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
      calc X.u g c i * (ζ (X.ty g c) * (ζ (a + s))⁻¹ * b s c)
          = (ζ (X.ty g c) * X.u g c i) * ((ζ (a + s))⁻¹ * b s c) := by ring
        _ = _ := by
          rw [← this, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring
    · simp only [emb, ← tyS_rescale hl, ← tyS_smul hl, inv_pow, hζs, mul_assoc]
  have hpow : ∀ k : ℕ, emb X V.l g (fun s c => (ζ (X.ty g c) * (ζ (a + s))⁻¹) ^ k * b s c)
        (fun s q => (ζ (X.ty (1 - g) q) * (ζ (a + s))⁻¹) ^ k * e s q) ∈ Cv X V g := by
    intro k
    induction k with
    | zero => simpa using h
    | succ k ih =>
      have := hstep _ _ ih
      simpa only [pow_succ', mul_assoc] using this
  have hsum : ∀ n : ℕ, emb X V.l g
      (fun s c => (∑ k ∈ Finset.range n, (ζ (X.ty g c) * (ζ (a + s))⁻¹) ^ k) * b s c)
      (fun s q => (∑ k ∈ Finset.range n, (ζ (X.ty (1 - g) q) * (ζ (a + s))⁻¹) ^ k) * e s q) ∈ Cv X V g := by
    intro n
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_mul, emb_zero]
      exact hzero
    | succ n ih =>
      simp only [Finset.sum_range_succ, add_mul]
      rw [emb_add X hl]
      exact hadd _ ih _ (hpow n)
  have hdiv := GlobalTheory.T.curveLogarithms_inv_natCast_smul_mem C V d I κ X hR g N hN _ (hsum N)
  rw [← emb_smul X hl] at hdiv
  simp only [← mul_assoc, mean_pow hNC (hζN _) (hζN _), hinj.eq_iff, ite_mul, one_mul, zero_mul] at hdiv
  exact hdiv
end GlobalTheory.RowLaw.PureTypical
