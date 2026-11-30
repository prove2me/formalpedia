-- Prove2me | solution 1 for NUS.PackedCompressionState.exists_round_result
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:21:25.693202+00:00
-- url     : https://prove2.me/submissions/815112bf-3b3a-4a84-8588-fde302a9ff97

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_6b.hex_c0.Thm_NUS_LiveBlocks_mass_promote_add_removed
import Theorems.hex_75.hex_45.Thm_NUS_light_blocks_power_lt
import Theorems.hex_89.hex_0c.Thm_NUS_exists_departingSystem
import Theorems.hex_ab.hex_5f.Thm_NUS_ForestPivotPlan_finishRound_coreBound
import Theorems.hex_d8.hex_df.Thm_NUS_ForestPivotPlan_finishRound_blocks_light
import Theorems.hex_31.hex_77.Thm_NUS_ForestPivotPlan_finishRound_mass_add_heavy_le
import Theorems.hex_4c.hex_80.Thm_NUS_CompressionState_exists_contract_after_sample
import Theorems.hex_b9.hex_33.Thm_NUS_DepartingSystem_exists_low_anchor_contract
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply



set_option autoImplicit false
open NUS
open MinimalNUS
attribute [instance] PackedCompressionState.fintypeC PackedCompressionState.decEqC
  PackedCompressionState.fintypeV PackedCompressionState.decEqV
open NUS.PackedCompressionState
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
namespace NUS.PackedCompressionState
theorem _root_.solution (D₀ : ℝ) (m₀ : ℕ) (hD₀ : 0 < D₀)
    (hhigh : ∀ {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing} {C V : Type}
      [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
      (st : CompressionState S P C V) {M : ℤ}, st.CoreBound M → 1 ≤ M →
      (D : DepartingSystem P st.blocks) → max m₀ 16 ≤ Fintype.card V →
      (∀ i, ¬D.IsDirectAnchor i →
        Fintype.card V ≤ 8 * (D.easyLabels i).card ∨
        Fintype.card V ≤ 8 * (D.properTypes i).card) →
      ∃ T : Finset V, (T.card : ℝ) ≤ D₀ * Real.sqrt (Fintype.card V) ∧
        8 * ((st.promote T).isolatedLive (8 * M)).card ≤ Fintype.card V)
    [Fact p.Prime] (X : PackedCompressionState S P) (M : ℤ) (hM : X.st.CoreBound M)
    (hM1 : 1 ≤ M) (hp : 64 ≤ p)
    (L : ℕ) (hL : L = Nat.log 2 p / 3)
    (hlight : ∀ v, (X.st.blocks.block v).card < L)
    (hm : max m₀ 16 ≤ X.liveCard) : Nonempty (RoundResult X M L D₀) := by
  classical
  letI : Fintype X.C := X.fintypeC
  letI : DecidableEq X.C := X.decEqC
  letI : Fintype X.V := X.fintypeV
  letI : DecidableEq X.V := X.decEqV
  have hpower : ∀ e : OrderedDistinct X.V,
      2 ^ ((X.st.blocks.block e.1.1).card + (X.st.blocks.block e.1.2).card - 2) < p := by
    apply light_blocks_power_lt X.st.blocks hp
    simpa [hL] using hlight
  let D : DepartingSystem P X.st.blocks := Classical.choice
    (exists_departingSystem S P X.st.blocks hpower)
  by_cases hlow : ∃ i : X.V, ¬D.IsDirectAnchor i ∧
      8 * (D.easyLabels i).card < Fintype.card X.V ∧
      8 * (D.properTypes i).card < Fintype.card X.V
  · obtain ⟨i, hnd, heasy, htypes⟩ := hlow
    obtain ⟨plan, hshrink, hcore⟩ := D.exists_low_anchor_contract X.st hM i hnd
      heasy htypes (by
        change 12 ≤ X.liveCard
        exact le_trans (by omega) hm)
    let H := plan.contract.blocks.heavy L
    let Y : PackedCompressionState S P :=
      { C := Sum X.C {v : plan.Roots // v ∈ H}
        V := {v : plan.Roots // v ∉ H}
        fintypeC := inferInstance
        decEqC := inferInstance
        fintypeV := inferInstance
        decEqV := inferInstance
        st := plan.finishRound L }
    refine ⟨⟨Y, 0, H.card, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · dsimp [Y, coreCard]
      rw [Fintype.card_sum, Fintype.card_subtype]
      simp [H]
    · have hsub : Fintype.card {v : plan.Roots // v ∉ H} ≤
          Fintype.card plan.Roots := Fintype.card_subtype_le _
      dsimp [Y, liveCard]
      omega
    · simp
      positivity
    · have hc := plan.finishRound_coreBound L hcore
      intro a
      exact le_trans (hc a) (by nlinarith)
    · exact plan.finishRound_blocks_light L
    · exact plan.finishRound_mass_add_heavy_le L
  · have hall : ∀ i : X.V, ¬D.IsDirectAnchor i →
        Fintype.card X.V ≤ 8 * (D.easyLabels i).card ∨
        Fintype.card X.V ≤ 8 * (D.properTypes i).card := by
      intro i hnd
      have hn : ¬(8 * (D.easyLabels i).card < Fintype.card X.V ∧
          8 * (D.properTypes i).card < Fintype.card X.V) := by
        intro hb
        exact hlow ⟨i, hnd, hb.1, hb.2⟩
      omega
    obtain ⟨T, hT, hiso⟩ := hhigh X.st hM hM1 D (by simpa [liveCard] using hm) hall
    obtain ⟨plan, hshrink, hcore⟩ := X.st.exists_contract_after_sample hM hM1 T hiso
    let H := plan.contract.blocks.heavy L
    let Y : PackedCompressionState S P :=
      { C := Sum (Sum X.C {v : X.V // v ∈ T}) {v : plan.Roots // v ∈ H}
        V := {v : plan.Roots // v ∉ H}
        fintypeC := inferInstance
        decEqC := inferInstance
        fintypeV := inferInstance
        decEqV := inferInstance
        st := plan.finishRound L }
    refine ⟨⟨Y, T.card, H.card, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · dsimp [Y, coreCard]
      rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_subtype,
        Fintype.card_subtype]
      simp [H]
    · have hsub : Fintype.card {v : plan.Roots // v ∉ H} ≤
          Fintype.card plan.Roots := Fintype.card_subtype_le _
      dsimp [Y, liveCard]
      omega
    · simpa [PackedCompressionState.liveCard] using hT
    · have hc := plan.finishRound_coreBound L hcore
      intro a
      exact le_trans (hc a) (by nlinarith)
    · exact plan.finishRound_blocks_light L
    · have hplan := plan.finishRound_mass_add_heavy_le L
      have hpromEq := X.st.blocks.mass_promote_add_removed T
      have hprom : (X.st.promote T).blocks.mass ≤ X.st.blocks.mass :=
        Nat.le.intro hpromEq
      exact le_trans hplan hprom
end NUS.PackedCompressionState
