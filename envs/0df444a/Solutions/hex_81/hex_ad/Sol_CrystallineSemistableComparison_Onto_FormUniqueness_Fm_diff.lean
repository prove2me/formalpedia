-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.FormUniqueness.Fm_diff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:14:49.727991+00:00
-- url     : https://prove2.me/submissions/f2ff830c-23f6-44ff-a6eb-99d998b113a1

import Definitions.hex_fd.hex_89.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_LiftsNonempty
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_00.hex_21.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_FormUniq
import Theorems.hex_34.hex_9b.Thm_CrystallineSemistableComparison_Onto_FormUniqueness_InF_zero
import Theorems.hex_c2.hex_f7.Thm_CrystallineSemistableComparison_Onto_FormUniqueness_InF_neg
import Theorems.hex_f3.hex_16.Thm_GlobalTheory_CatH_DSq_d_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
universe u v
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Onto.FormUniqueness
open CrystallineSemistableComparison.Onto Pb HT CH
variable {K : Type} [Field K] {Z : Scheme.{0}} (q : Z ⟶ Spec (CommRingCat.of K)) (V : Z.Opens)
variable {q V}
namespace CrystallineSemistableComparison.Onto.FormUniqueness
theorem _root_.solution (ℓ₀ ℓ₀' : Cn (modF (AF q V)) 0) (hw₀ : InF q V 1 (ℓ₀' - ℓ₀)) (hd₀' : InF q V 1 (d _ 0 ℓ₀')) :
    ∀ (m : ℕ) (ℓ ℓ' : Fin (m + 1) → Cn (modF (AF q V)) 0), (∀ j, InF q V 1 (d _ 0 (ℓ j))) →
      (∀ j, InF q V 1 (d _ 0 (ℓ' j))) → (∀ j, InF q V 1 (ℓ' j - ℓ j)) →
      ∃ (h : Cn (modF (AF q V)) m) (r : Cn (modF (AF q V)) (m + 1)),
        Fm (AF q V) ℓ₀' (m + 1) ℓ' - Fm (AF q V) ℓ₀ (m + 1) ℓ = d _ m h + r ∧ InF q V (m + 1) h ∧ InF q V (m + 2) r := by
  intro m
  induction m with
  | zero =>
    intro ℓ ℓ' hℓ hℓ' hw
    have L1 : d (modF (AF q V)) 0 ((mulP (AF q V)).cupC (p := 0) (q := 0) (n := 0) rfl (ℓ' 0 - ℓ 0) ℓ₀') =
        (mulP (AF q V)).cupC (p := 1) (q := 0) (n := 0 + 1) (Nat.add_comm 1 0) (d _ 0 (ℓ' 0 - ℓ 0)) ℓ₀' +
        (mulP (AF q V)).cupC (p := 0) (q := 1) (n := 0 + 1) (by omega) (ℓ' 0 - ℓ 0) (d _ 0 ℓ₀') := by
      have := CrystallineSemistableComparison.P.leibniz (mulP (AF q V)) (p := 0) (q := 0) (n := 0) rfl (ℓ' 0 - ℓ 0) ℓ₀'
      rw [pow_zero, one_smul] at this
      exact this
    refine ⟨(mulP (AF q V)).cupC (p := 0) (q := 0) (n := 0) rfl (ℓ' 0 - ℓ 0) ℓ₀',
      -(mulP (AF q V)).cupC (p := 0) (q := 1) (n := 0 + 1) (by omega) (ℓ' 0 - ℓ 0) (d _ 0 ℓ₀') +
        (mulP (AF q V)).cupC (p := 1) (q := 0) (n := 0 + 1) (Nat.add_comm 1 0) (d _ 0 (ℓ 0)) (ℓ₀' - ℓ₀), ?_, ?_, ?_⟩
    · show (mulP (AF q V)).cupC (p := 1) (q := 0) (n := 0 + 1) (Nat.add_comm 1 0) (d _ 0 (ℓ' 0)) ℓ₀' -
          (mulP (AF q V)).cupC (p := 1) (q := 0) (n := 0 + 1) (Nat.add_comm 1 0) (d _ 0 (ℓ 0)) ℓ₀ = _
      rw [L1, map_sub (d (modF (AF q V)) 0) (ℓ' 0) (ℓ 0),
        map_sub ((mulP (AF q V)).cupC (p := 1) (q := 0) (n := 0 + 1) (Nat.add_comm 1 0)), LinearMap.sub_apply,
        map_sub ((mulP (AF q V)).cupC (p := 1) (q := 0) (n := 0 + 1) (Nat.add_comm 1 0) (d _ 0 (ℓ 0)))]
      abel
    · exact InF.cup _ (by omega) (hw 0) (InF.lev0 _)
    · exact (InF.cup _ (by omega) (hw 0) hd₀').neg.add (InF.cup _ (by omega) (hℓ 0) hw₀)
  | succ m ih =>
    intro ℓ ℓ' hℓ hℓ' hw
    obtain ⟨h₁, r₁, e₁, hh₁, hr₁⟩ := ih (fun j => ℓ j.succ) (fun j => ℓ' j.succ) (fun j => hℓ j.succ)
      (fun j => hℓ' j.succ) (fun j => hw j.succ)
    have L1 : d (modF (AF q V)) (m + 1) ((mulP (AF q V)).cupC (p := 0) (q := m + 1) (n := m + 1) (Nat.zero_add _)
        (ℓ' 0 - ℓ 0) (Fm (AF q V) ℓ₀' (m + 1) fun j => ℓ' j.succ)) =
        (mulP (AF q V)).cupC (p := 1) (q := m + 1) (n := m + 1 + 1) (Nat.add_comm 1 (m + 1)) (d _ 0 (ℓ' 0 - ℓ 0))
          (Fm (AF q V) ℓ₀' (m + 1) fun j => ℓ' j.succ) +
        (mulP (AF q V)).cupC (p := 0) (q := m + 1 + 1) (n := m + 1 + 1) (Nat.zero_add _) (ℓ' 0 - ℓ 0)
          (d _ (m + 1) (Fm (AF q V) ℓ₀' (m + 1) fun j => ℓ' j.succ)) := by
      have := CrystallineSemistableComparison.P.leibniz (mulP (AF q V)) (p := 0) (q := m + 1) (n := m + 1) (Nat.zero_add _) (ℓ' 0 - ℓ 0)
        (Fm (AF q V) ℓ₀' (m + 1) fun j => ℓ' j.succ)
      rw [pow_zero, one_smul] at this
      exact this
    have L2 : d (modF (AF q V)) (m + 1) ((mulP (AF q V)).cupC (p := 1) (q := m) (n := m + 1) (Nat.add_comm 1 m)
        (d _ 0 (ℓ 0)) h₁) =
        -(mulP (AF q V)).cupC (p := 1) (q := m + 1) (n := m + 1 + 1) (Nat.add_comm 1 (m + 1)) (d _ 0 (ℓ 0)) (d _ m h₁) := by
      have := CrystallineSemistableComparison.P.leibniz (mulP (AF q V)) (p := 1) (q := m) (n := m + 1) (Nat.add_comm 1 m) (d _ 0 (ℓ 0)) h₁
      have hdd : d (modF (AF q V)) 1 (d (modF (AF q V)) 0 (ℓ 0)) = 0 := d_d _ 0 _
      rw [hdd, map_zero, LinearMap.zero_apply] at this
      rw [this, pow_one, neg_smul, one_smul]
      exact zero_add _
    have key : (mulP (AF q V)).cupC (p := 1) (q := m + 1) (n := m + 1 + 1) (Nat.add_comm 1 (m + 1)) (d _ 0 (ℓ 0))
          (Fm (AF q V) ℓ₀ (m + 1) fun j => ℓ j.succ) =
        (mulP (AF q V)).cupC (p := 1) (q := m + 1) (n := m + 1 + 1) (Nat.add_comm 1 (m + 1)) (d _ 0 (ℓ 0))
          (Fm (AF q V) ℓ₀' (m + 1) fun j => ℓ' j.succ) -
        ((mulP (AF q V)).cupC (p := 1) (q := m + 1) (n := m + 1 + 1) (Nat.add_comm 1 (m + 1)) (d _ 0 (ℓ 0)) (d _ m h₁) +
          (mulP (AF q V)).cupC (p := 1) (q := m + 1) (n := m + 1 + 1) (Nat.add_comm 1 (m + 1)) (d _ 0 (ℓ 0)) r₁) := by
      rw [← map_add ((mulP (AF q V)).cupC (p := 1) (q := m + 1) (n := m + 1 + 1) (Nat.add_comm 1 (m + 1))
        (d _ 0 (ℓ 0))), ← e₁, map_sub]
      abel
    refine ⟨(mulP (AF q V)).cupC (p := 0) (q := m + 1) (n := m + 1) (Nat.zero_add _) (ℓ' 0 - ℓ 0)
        (Fm (AF q V) ℓ₀' (m + 1) fun j => ℓ' j.succ) -
        (mulP (AF q V)).cupC (p := 1) (q := m) (n := m + 1) (Nat.add_comm 1 m) (d _ 0 (ℓ 0)) h₁,
      -(mulP (AF q V)).cupC (p := 0) (q := m + 1 + 1) (n := m + 1 + 1) (Nat.zero_add _) (ℓ' 0 - ℓ 0)
          (d _ (m + 1) (Fm (AF q V) ℓ₀' (m + 1) fun j => ℓ' j.succ)) +
        (mulP (AF q V)).cupC (p := 1) (q := m + 1) (n := m + 1 + 1) (Nat.add_comm 1 (m + 1)) (d _ 0 (ℓ 0)) r₁,
      ?_, ?_, ?_⟩
    · show (mulP (AF q V)).cupC (p := 1) (q := m + 1) (n := m + 1 + 1) (Nat.add_comm 1 (m + 1)) (d _ 0 (ℓ' 0))
          (Fm (AF q V) ℓ₀' (m + 1) fun j => ℓ' j.succ) -
          (mulP (AF q V)).cupC (p := 1) (q := m + 1) (n := m + 1 + 1) (Nat.add_comm 1 (m + 1)) (d _ 0 (ℓ 0))
          (Fm (AF q V) ℓ₀ (m + 1) fun j => ℓ j.succ) = _
      rw [key, map_sub (d (modF (AF q V)) (m + 1)), L1, L2, map_sub (d (modF (AF q V)) 0) (ℓ' 0) (ℓ 0),
        map_sub ((mulP (AF q V)).cupC (p := 1) (q := m + 1) (n := m + 1 + 1) (Nat.add_comm 1 (m + 1))),
        LinearMap.sub_apply]
      abel
    · exact (InF.cup _ (by omega) (hw 0) (Fm_mem ℓ₀' (m + 1) _ fun j => hℓ' j.succ)).sub
        (InF.cup _ (by omega) (hℓ 0) hh₁)
    · exact (InF.cup _ (by omega) (hw 0) (dFm_mem ℓ₀' hd₀' (m + 1) _ fun j => hℓ' j.succ)).neg.add
        (InF.cup _ (by omega) (hℓ 0) hr₁)
end CrystallineSemistableComparison.Onto.FormUniqueness
