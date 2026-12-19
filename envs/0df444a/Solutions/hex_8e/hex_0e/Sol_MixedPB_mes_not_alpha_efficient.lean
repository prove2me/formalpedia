-- Prove2me | solution 1 for MixedPB.mes_not_alpha_efficient
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:17:04.625688+00:00
-- url     : https://prove2.me/submissions/7ea4838d-f4df-479a-95c1-009c9c0916e2

import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_70.hex_76.Def_MixedPB_Efficiency

set_option autoImplicit false

namespace MixedPB
namespace MESIneff

/-- `k + 1` voters; voter `0` approves both projects (cost `2` each), the others approve
nothing. Budget `k + 1`, so the equal share is `1`. -/
noncomputable def inst (k : ℕ) : Instance (k + 1) (Fin 2) where
  budget := k + 1
  approvals := fun i => if i = 0 then Finset.univ else ∅
  cost := fun _ => 2
  n_pos := by omega
  budget_pos := by positivity
  cost_pos := fun _ => by norm_num
  support_nonempty := fun p => ⟨0, by simp⟩

variable {k : ℕ}

lemma supp (p : Fin 2) : supporters (inst k) p = {0} := by
  ext i
  simp only [supporters, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  by_cases h : i = 0 <;> simp [inst, h]

lemma welfare_eq (S : Finset (Fin 2)) : welfare (inst k) S = costSet (inst k) S := by
  unfold welfare
  rw [Finset.sum_eq_single 0]
  · simp [costSatisfaction, inst]
  · intro b _ hb; simp [costSatisfaction, inst, hb, costSet]
  · simp

lemma cs_single (p : Fin 2) : costSet (inst k) {p} = 2 := by simp [costSet, inst]
lemma cs_univ : costSet (inst k) Finset.univ = 4 := by
  simp [costSet, inst]; norm_num

lemma not_purch (r : Fin k.succ → ℝ) (hr : r 0 = 1) (c : Finset (Fin 2)) (p : Fin 2) :
    ¬ MESPurchasable (inst k) ⟨c, r⟩ p := by
  rintro ⟨_, hp⟩
  simp only [SupporterFunds, supp, Finset.sum_singleton, hr] at hp
  simp [inst] at hp

lemma run_refl {s : MESState (k + 1) (Fin 2)}
    (h : MESRun (inst k) (inst k).cost ⟨∅, fun _ => 1⟩ s) : s = ⟨∅, fun _ => 1⟩ := by
  cases h with
  | refl => rfl
  | step _ _ _ p ρ hsel => exact absurd hsel.1 (not_purch _ rfl ∅ p)

end MESIneff
end MixedPB

open MixedPB MixedPB.MESIneff in
theorem solution (α : ℝ) (hα0 : 0 < α) (_hα1 : α ≤ 1) :
    ∃ (n m : ℕ) (I : Instance n (Fin m)),
      (∃ Q, IsCostMESOutcome I ∅ (fun _ => I.budget / n) Q) ∧
      ∀ Q, IsCostMESOutcome I ∅ (fun _ => I.budget / n) Q →
        ¬ EfficientUpToOne I (α * I.budget) Q := by
  set k := ⌈4 / α⌉₊ with hk
  have hb : (fun _ => (inst k).budget / ((k + 1 : ℕ) : ℝ)) = (fun _ : Fin (k + 1) => (1 : ℝ)) := by
    funext i; simp only [inst]; push_cast; field_simp
  refine ⟨k + 1, 2, inst k, ⟨∅, ?_⟩, ?_⟩
  · rw [hb]
    refine ⟨⟨∅, fun _ => 1⟩, MESRun.refl _, fun p _ => ?_, rfl⟩
    by_contra hge; push Not at hge
    exact not_purch (k := k) _ rfl ∅ p ⟨by simp, hge⟩
  · rw [hb]
    rintro Q ⟨s, hrun, _, hQ⟩
    have hs := run_refl hrun
    subst hs; subst hQ
    have hfeas : FeasibleAt (inst k) (α * (inst k).budget) Finset.univ := by
      unfold FeasibleAt; rw [cs_univ]
      have h1 : 4 / α ≤ (k : ℝ) := Nat.le_ceil _
      have h2 : 4 ≤ α * k := by rwa [div_le_iff₀ hα0, mul_comm] at h1
      show (4 : ℝ) ≤ α * ((k : ℝ) + 1); nlinarith
    rintro (hopt | ⟨p, _, hp⟩)
    · have := hopt _ hfeas
      rw [welfare_eq, welfare_eq, cs_univ] at this
      simp [costSet] at this; norm_num at this
    · have := hp _ hfeas
      rw [welfare_eq, welfare_eq, cs_univ] at this
      simp only [insert_empty_eq] at this
      rw [cs_single] at this; norm_num at this
