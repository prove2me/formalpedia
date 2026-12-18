-- Prove2me | solution 1 for MixedPB.strongEJRPlus_cost_implies_ejrPlus
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T10:38:33.947549+00:00
-- url     : https://prove2.me/submissions/d0f904bc-0f30-4109-9ae7-570658c158ae

import Definitions.hex_c9.hex_60.Def_MixedPB_GeneralSatisfaction
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus

set_option autoImplicit false

namespace MixedPB
namespace StrongEJR

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

theorem mem_supporters_iff (I : Instance n P) (p : P) (i : Fin n) :
    i ∈ supporters I p ↔ p ∈ I.approvals i := by
  simp [supporters]

theorem coreTerm_cost (I : Instance n P) (N' : Finset (Fin n)) (p q : P)
    (hNp : N' ⊆ supporters I p) (hq : (N' ∩ supporters I q).Nonempty) :
    strongEJRTerm I ⟨I.cost, I.cost_pos⟩ N' p q = I.cost q / (N'.card : ℝ) := by
  unfold strongEJRTerm
  dsimp only
  have hNp' : N' ∩ supporters I p = N' := Finset.inter_eq_left.2 hNp
  rw [hNp']
  have hkq : (0 : ℝ) < ((N' ∩ supporters I q).card : ℝ) := by exact_mod_cast hq.card_pos
  have hkN : ((N' ∩ supporters I q).card : ℝ) ≤ (N'.card : ℝ) := by
    exact_mod_cast Finset.card_le_card Finset.inter_subset_left
  have hcq := I.cost_pos q
  have hcp := I.cost_pos p
  have e1 : I.cost q / (((N' ∩ supporters I q).card : ℝ) * I.cost q) =
      1 / ((N' ∩ supporters I q).card : ℝ) := by field_simp
  have e2 : I.cost p / ((N'.card : ℝ) * I.cost p) = 1 / (N'.card : ℝ) := by field_simp
  rw [e1, e2, min_eq_right (one_div_le_one_div_of_le hkq hkN)]
  ring

theorem sum_coreTerm_cost (I : Instance n P) (N' : Finset (Fin n)) (p : P) (S : Finset P)
    (i : Fin n) (hi : i ∈ N') (hNp : N' ⊆ supporters I p) (hpS : p ∉ S) :
    ∑ q ∈ insert p S ∩ I.approvals i, strongEJRTerm I ⟨I.cost, I.cost_pos⟩ N' p q =
      (costSatisfaction I i S + I.cost p) / (N'.card : ℝ) := by
  have hpa : p ∈ I.approvals i := (mem_supporters_iff I p i).1 (hNp hi)
  have hterm : ∀ q ∈ insert p S ∩ I.approvals i,
      strongEJRTerm I ⟨I.cost, I.cost_pos⟩ N' p q = I.cost q / (N'.card : ℝ) := by
    intro q hq
    apply coreTerm_cost I N' p q hNp
    exact ⟨i, Finset.mem_inter.2 ⟨hi, (mem_supporters_iff I q i).2 (Finset.mem_inter.1 hq).2⟩⟩
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.insert_inter_of_mem hpa,
    Finset.sum_insert (fun h => hpS (Finset.mem_inter.1 h).1)]
  unfold costSatisfaction costSet
  ring

theorem strong_to_ejrplus' {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (αV : ℝ) (final : Finset P)
    (h : StrongEJRPlus I ⟨I.cost, I.cost_pos⟩ αV final) : EJRPlus I αV final := by
  intro N' hN' p hp
  have hpc : p ∈ commonApproved I N' := (Finset.mem_sdiff.1 hp).1
  have hpf : p ∉ final := (Finset.mem_sdiff.1 hp).2
  have hNsub : N' ⊆ supporters I p := by
    intro i hi
    rw [mem_supporters_iff]
    simp only [commonApproved, Finset.mem_filter, Finset.mem_univ, true_and] at hpc
    exact hpc i hi
  have hNe : (N' ∩ supporters I p).Nonempty := by
    rw [Finset.inter_eq_left.2 hNsub]; exact hN'
  obtain ⟨i, hi, hlt⟩ := h p hpf N' hNe
  refine ⟨i, hi, ?_⟩
  have hsum : ∑ q ∈ insert p final ∩ I.approvals i,
      strongEJRTerm I ⟨I.cost, I.cost_pos⟩ N' p q =
      (costSatisfaction I i final + I.cost p) / (N'.card : ℝ) :=
    sum_coreTerm_cost I N' p final i hi hNsub hpf
  rw [hsum] at hlt
  have hcard : (0 : ℝ) < (N'.card : ℝ) := by exact_mod_cast hN'.card_pos
  rw [lt_div_iff₀ hcard] at hlt
  have : αV * I.budget / n * N'.card = αV * N'.card * I.budget / n := by ring
  linarith

end StrongEJR
end MixedPB

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (Pstar : Finset P)
    (h : StrongEJRPlus I ⟨I.cost, I.cost_pos⟩ α Pstar) : EJRPlus I α Pstar :=
  MixedPB.StrongEJR.strong_to_ejrplus' I α Pstar h
