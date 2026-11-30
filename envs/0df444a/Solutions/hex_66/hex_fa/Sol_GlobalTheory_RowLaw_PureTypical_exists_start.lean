-- Prove2me | solution 1 for GlobalTheory.RowLaw.PureTypical.exists_start
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:53:33.174342+00:00
-- url     : https://prove2.me/submissions/3c47c03b-2d89-4fe8-81f1-c4c2a0335589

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
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_fc.hex_59.Thm_Formalism_BaseCaseIdentities_OrdGE_sum
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_74.hex_5d.Thm_Formalism_L2_FormalSeriesBounds_RawChart_constantCoeff_sg
import Theorems.hex_a3.hex_ad.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul_int
import Theorems.hex_45.hex_6b.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_one
import Theorems.hex_2c.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sum
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_62.hex_43.Thm_Formalism_L2_FormalSeriesBounds_coeff_alongCv_low
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_59.hex_e5.Thm_GlobalTheory_T_adjointEndPair_mem_gaugedCurveLogarithms
import Theorems.hex_46.hex_d9.Thm_GlobalTheory_T_powExponentPart_mem_gaugedCurveLogarithms
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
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
theorem _root_.solution (hR : RLaw X V) (hP : HasProj X V) (g : Fin 2) (w : I g → C) (hw : ∀ c, V.Ge 0 (w c)) :
    ∃ (b : ℕ → I g → C) (e : ℕ → JJ I g → C), emb X V.l g b e ∈ Cv X V g ∧ b 0 = w ∧
      ∀ q, e 0 q = -∑ c, X.sg1 (X.u g c) (X.u (1 - g) q) * w c := by
  classical
  obtain ⟨M, h01, h10, hfix, -, hspan⟩ := hP
  have hEnd : IsEnd X V (M g) (M (1 - g)) := by
    fin_cases g
    · exact h01
    · exact h10
  set v : κ → C := fun i => ∑ c, X.u g c i * w c with hv
  set γ : κ → PowerSeries C := fun i => v i • PowerSeries.X with hγ
  have hvint : ∀ i, V.Ge 0 (v i) := fun i => VF.Ge.sum fun c _ => (hR.uint g c i).mul_int (hw c)
  have hγcv : IsCv V γ := by
    intro i
    refine ⟨by simp [hγ], fun n => ?_⟩
    simp only [hγ]
    rw [PowerSeries.coeff_smul, PowerSeries.coeff_X]
    split_ifs
    · simpa using hvint i
    · simpa using VF.Ge.zero (V := V) 0
  have hγ0 : ∀ i, ∀ m < 1, PowerSeries.coeff m (γ i) = 0 := by
    intro i m hm
    have : m = 0 := by omega
    subst this
    simp [hγ]
  have hγ1 : ∀ i, PowerSeries.coeff 1 (γ i) = v i := by
    intro i
    simp [hγ]
  have hlg0 : ∀ i, MvPowerSeries.constantCoeff (X.lg i) = 0 := fun i => by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hR.lin i 0 (by simp),
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.constantCoeff_X]
  have hlg1 : ∀ i j, MvPowerSeries.coeff (Finsupp.single j 1) (X.lg i) = if j = i then 1 else 0 := fun i j => by
    rw [hR.lin i _ (by rw [Finsupp.degree_single]), MvPowerSeries.coeff_X]
    by_cases hji : j = i
    · rw [hji, if_pos rfl, if_pos rfl]
    · rw [if_neg hji, if_neg]
      intro h
      exact hji (Finsupp.single_left_injective one_ne_zero h)
  have h0 : ((fun i => alongCv γ (X.lg i), fun q => 0 - alongCv γ (X.sg (X.u (1 - g) q))) :
      (κ → PowerSeries C) × (JJ I g → PowerSeries C)) ∈ Cv X V g :=
    ⟨γ, fun _ => 0, hγcv, fun _ => ⟨map_zero _, fun n => by rw [map_zero]; exact VF.Ge.zero 0⟩,
      fun _ => rfl, fun _ => rfl⟩
  have h1 := GlobalTheory.T.adjointEndPair_mem_gaugedCurveLogarithms C V d I κ X hR g (M g) (M (1 - g)) (fun _ => 1) hEnd (fun _ => VF.Ge.one)
    (fun q => by rw [one_smul]; exact hfix (1 - g) q) _ h0
  have h2 := GlobalTheory.T.powExponentPart_mem_gaugedCurveLogarithms C V d I κ X hR g _ h1
  have hA1 : ∀ i, PowerSeries.coeff 1 (alongCv γ (X.lg i)) = v i := by
    intro i
    rw [coeff_alongCv_low le_rfl hγ0 (hlg0 i)]
    simp [hlg1, hγ1]
  have hb : ∀ s : ℕ, ∃ b : I g → C, (s = 0 → b = w) ∧
      ∀ i, ∑ j, M g i j * PowerSeries.coeff (V.l ^ s) (alongCv γ (X.lg j)) = ∑ c, X.u g c i * b c := by
    intro s
    by_cases hs : s = 0
    · subst hs
      refine ⟨w, fun _ => rfl, fun i => ?_⟩
      simp only [pow_zero, hA1, hv, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      have := congrFun (hfix g c) i
      rw [← this]
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
    · obtain ⟨b, hb⟩ := hspan g fun j => PowerSeries.coeff (V.l ^ s) (alongCv γ (X.lg j))
      refine ⟨b, fun h => absurd h hs, fun i => ?_⟩
      have := congrFun hb i
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      rw [this]
      exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  choose b hb0 hb1 using hb
  refine ⟨b, fun s q => -PowerSeries.coeff (V.l ^ s) (alongCv γ (X.sg (X.u (1 - g) q))), ?_, hb0 0 rfl, ?_⟩
  · convert h2 using 1
    refine Prod.ext (funext fun i => ?_) (funext fun q => ?_)
    · simp only [emb, typ, map_sum, PowerSeries.coeff_smul, smul_eq_mul, hb1]
    · simp only [emb, typ, one_smul, zero_sub, map_neg]
  · intro q
    simp only [pow_zero]
    rw [coeff_alongCv_low le_rfl hγ0 (X.constantCoeff_sg (hR.axes 0) _)]
    congr 1
    simp only [hγ1, hv, RawChart.sg1, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => by ring
end GlobalTheory.RowLaw.PureTypical
