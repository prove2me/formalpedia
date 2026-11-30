-- Prove2me | solution 1 for NUS.DepartingSystem.exists_low_anchor_contract
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:04:24.152084+00:00
-- url     : https://prove2.me/submissions/0ae0e7b1-e763-401e-bd8e-9c7322ea8a1d

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_a7.hex_ae.Thm_NUS_CompressionState_coreBound_nonneg
import Theorems.hex_21.hex_fd.Thm_NUS_DepartingSystem_isolatedLive_card_le_anchor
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
namespace DepartingSystem
theorem _root_.solution {p n : ℕ}
    {S : MinimalNUS p n} {P : S.Pairing} {C V : Type*}
    [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (st : CompressionState S P C V) {M : ℤ} (hM : st.CoreBound M)
    (D : DepartingSystem P st.blocks) (i : V) (hnd : ¬D.IsDirectAnchor i)
    (heasy : 8 * (D.easyLabels i).card < Fintype.card V)
    (htypes : 8 * (D.properTypes i).card < Fintype.card V)
    (hm : 12 ≤ Fintype.card V) :
    ∃ plan : ForestPivotPlan st (8 * M),
      3 * Fintype.card plan.Roots ≤ 2 * Fintype.card V ∧
      plan.contract.CoreBound (25 * M) := by
  classical
  let f := Fintype.card V / 4 + 1
  have hiso : (st.isolatedLive (8 * M)).card ≤ f := by
    have h := D.isolatedLive_card_le_anchor st hM i hnd
    dsimp [f]
    omega
  have hf : (st.isolatedLive (8 * M)).card ≤ f := hiso
  have hR : (0 : ℤ) ≤ 8 * M := by
    have hM0 := st.coreBound_nonneg hM
    positivity
  obtain ⟨plan, hcard, hcore⟩ :=
    st.exists_bounded_forest_contract hM hR f hf
  refine ⟨plan, ?_, ?_⟩
  · dsimp [f] at hcard
    omega
  · (convert hcore using 1; ring)
end DepartingSystem
end NUS
