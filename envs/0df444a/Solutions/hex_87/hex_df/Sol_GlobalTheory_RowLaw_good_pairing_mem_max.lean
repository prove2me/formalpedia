-- Prove2me | solution 1 for GlobalTheory.RowLaw.good_pairing_mem_max
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:32:05.22174+00:00
-- url     : https://prove2.me/submissions/a83a5bad-28ac-403b-b17f-c778ccd0b9e9

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_a9.hex_79.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AddCurveStableOfIntegralGaugedFormalGroupLaw
import Definitions.hex_b0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AdjointEndPairMemGaugedCurveLogarithms
import Definitions.hex_5f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_FrobeniusMemTypicalCurveSet
import Definitions.hex_c1.hex_61.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IntSOfMulEqOne
import Definitions.hex_6b.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GoodCurvesPairingMemMaxIdeal
import Theorems.hex_2f.hex_c2.Thm_GlobalTheory_RowLaw_GoodPair_mm_add
import Theorems.hex_9e.hex_22.Thm_GlobalTheory_RowLaw_GoodPair_mm_neg
import Theorems.hex_7a.hex_28.Thm_GlobalTheory_RowLaw_GoodPair_mm_mul
import Theorems.hex_98.hex_f3.Thm_GlobalTheory_RowLaw_GoodPair_mm_l
import Theorems.hex_c6.hex_7b.Thm_GlobalTheory_RowLaw_GoodPair_mm_sum
import Theorems.hex_90.hex_88.Thm_GlobalTheory_RowLaw_GoodPair_ee_zero
import Theorems.hex_35.hex_08.Thm_GlobalTheory_RowLaw_GoodPair_ee_one
import Theorems.hex_3d.hex_03.Thm_GlobalTheory_RowLaw_GoodPair_core
import Theorems.hex_7f.hex_b6.Thm_GlobalTheory_RowLaw_GoodPair_coeff_sg
import Theorems.hex_9c.hex_83.Thm_GlobalTheory_RowLaw_GoodPair_good_curve
import Theorems.hex_04.hex_a2.Thm_GlobalTheory_RowLaw_GoodPair_forall_u_of_eq
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_6c.hex_37.Thm_Formalism_BaseCaseIdentities_OrdGE_sub
import Theorems.hex_c3.hex_c7.Thm_Formalism_L2_FormalSeriesBounds_Cart_bound0
import Theorems.hex_a3.hex_ad.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul_int
import Theorems.hex_65.hex_f0.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sub
import Theorems.hex_52.hex_f3.Thm_Formalism_L2_FormalSeriesBounds_VF_ge_natCast
import Theorems.hex_52.hex_c9.Thm_P2M_Formalism_L2_FormalSeriesBounds_Cart_Good_c0__int_185a1ab43a5f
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


attribute [local simp] GlobalTheory.RowLaw.GoodPair.ee_zero
attribute [local simp] GlobalTheory.RowLaw.GoodPair.ee_one

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds GlobalTheory.RowLaw GlobalTheory.RowLaw.CvEnd GlobalTheory.RowVal MvPowerSeries
open GlobalTheory.RowLaw.GoodPair
namespace GlobalTheory.RowLaw
theorem _root_.solution : ∀ (C : Type) [Field C] (V : VF C) (d : ℕ) [NeZero d] (I : Fin 2 → Type) [∀ g, Fintype (I g)] (κ : Type) [Fintype κ] (X : RawChart C d I κ), RLaw X V → ∀ (H : ∀ g, X.CartHyp V g) (g : Fin 2) (a a' : ZMod d) (w : I g → C) (x : ℕ → I g ⊕ JJ I g → C) (w' : I (1 - g) → C) (x' : ℕ → I (1 - g) ⊕ JJ I (1 - g) → C), (RawChart.cart (H g)).Good a w x → (RawChart.cart (H (1 - g))).Good a' w' x' → (∀ c, V.MM ((RawChart.cart (H g)).V2 x c)) → V.MM (∑ q : I (1 - g), (RawChart.cart (H g)).c0' x q * w' q) := by
  intro C _ V d _ I _ κ _ X hX H g a a' w x w' x' hx hx' hV
  obtain ⟨γ, hγ, hA, -, hA2, hσ⟩ := good_curve (H g) hx
  obtain ⟨γ', hγ', hB, hB1, -, hσ'⟩ := good_curve (H (1 - g)) hx'
  have hγ0 := fun i => (hγ i).1
  have hγ0' := fun i => (hγ' i).1
  have hw' : ∀ q, V.Ge 0 (w' q) := fun q => by
    have := (RawChart.cart (H (1 - g))).bound0 0 x' hx'.1.1 (Sum.inl q)
    rw [hx'.1.2.1] at this
    simpa using this
  have hσ2 : ∀ c : I g, V.Ge 0 ((V.l : C) * PowerSeries.coeff V.l (alongCv γ' (X.sg (X.u g c)))) :=
    forall_u_of_eq (g' := 1 - (1 - g)) (by simp)
      (fun v => V.Ge 0 ((V.l : C) * PowerSeries.coeff V.l (alongCv γ' (X.sg v)))) fun q => by
        obtain ⟨z, hz, e⟩ := hσ' q
        rw [e]
        exact ((VF.ge_natCast _).mul_int hz).sub (hx'.c0'_int q)
  have key := core hX hγ hγ' hA hB (by
    have := mm_neg (mm_sum Finset.univ fun c _ => mm_mul (hV c) (hσ2 c))
    convert this using 1
    simp only [hA2, coeff_sg X hγ0', Finset.sum_mul, Finset.mul_sum, mul_neg, Finset.sum_neg_distrib, neg_neg]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => by ring)
  choose z hz hz' using hσ
  have h2 := mm_add key (mm_sum Finset.univ fun q _ => mm_mul (mm_mul mm_l (hz q)) (hw' q))
  convert h2 using 1
  have e : ∀ q, (RawChart.cart (H g)).c0' x q =
      (V.l : C) * z q - (V.l : C) * PowerSeries.coeff V.l (alongCv γ (X.sg (X.u (1 - g) q))) := fun q => by
    rw [hz' q]; ring
  simp only [e, hB1, coeff_sg X hγ0, Finset.sum_mul, Finset.mul_sum, mul_neg, sub_neg_eq_add, add_mul,
    Finset.sum_add_distrib]
  rw [add_comm, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => by ring
end GlobalTheory.RowLaw
