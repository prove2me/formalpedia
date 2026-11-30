-- Prove2me | solution 1 for NUS.CompressionState.exists_contract_after_sample
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:03:03.202888+00:00
-- url     : https://prove2.me/submissions/37860e4e-1172-45c9-8d51-b3c142f8c531

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_10.hex_27.Thm_NUS_CompressionState_promote_coreBound
import Theorems.hex_fa.hex_a3.Thm_NUS_CompressionState_exists_bounded_forest_contract
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply



set_option autoImplicit false
open NUS
open MinimalNUS
namespace NUS
namespace CompressionState
theorem _root_.solution {p n : ℕ}
    {S : MinimalNUS p n} {P : S.Pairing} {C V : Type*}
    [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (st : CompressionState S P C V) {M : ℤ} (hM : st.CoreBound M) (hM1 : 1 ≤ M)
    (T : Finset V)
    (hiso : 8 * ((st.promote T).isolatedLive (8 * M)).card ≤ Fintype.card V) :
    ∃ plan : ForestPivotPlan (st.promote T) (8 * M),
      3 * Fintype.card plan.Roots ≤ 2 * Fintype.card V ∧
      plan.contract.CoreBound (26 * M) := by
  classical
  let f := Fintype.card V / 8
  have hf : ((st.promote T).isolatedLive (8 * M)).card ≤ f := by
    have hle : ((st.promote T).isolatedLive (8 * M)).card ≤ f := by
      dsimp [f]
      omega
    exact hle
  have hpM : (st.promote T).CoreBound (M + 1) := st.promote_coreBound T hM
  have hR : (0 : ℤ) ≤ 8 * M := by
    have hM0 : (0 : ℤ) ≤ M := le_trans (by norm_num) hM1
    positivity
  obtain ⟨plan, hcard, hcore⟩ :=
    (st.promote T).exists_bounded_forest_contract hpM hR f hf
  refine ⟨plan, ?_, ?_⟩
  · have hsub : Fintype.card {v : V // v ∉ T} ≤ Fintype.card V :=
      Fintype.card_subtype_le _
    dsimp [f] at hcard
    omega
  · intro a
    exact le_trans (hcore a) (by nlinarith)
end CompressionState
end NUS
