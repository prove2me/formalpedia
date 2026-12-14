-- Prove2me | solution 1 for AirrOpenTuzaFrontier.tuza_K4_packing_le_1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-14T06:20:20.215273+00:00
-- url     : https://prove2.me/submissions/f2143210-3501-417d-9ccb-ecacd51d76f1

import Definitions.hex_e5.hex_3c.Def_AirrOpenTuzaFrontier

open AirrOpenTuzaFrontier

theorem solution :
    ∀ P : List (Triangle 4), isPacking (completeGraph 4) P → P.length ≤ 1 := by
  intro P ⟨_, hpw⟩
  cases P with
  | nil => simp
  | cons t1 rest =>
    cases rest with
    | nil => simp
    | cons t2 tail =>
      exfalso
      have hdisj : edgeDisjoint t1 t2 := (List.pairwise_cons.mp hpw).1 t2 (List.mem_cons_self ..)
      rcases t1 with ⟨⟨a1, ha1⟩, ⟨b1, hb1⟩, ⟨c1, hc1⟩, hab1, hbc1⟩
      rcases t2 with ⟨⟨a2, ha2⟩, ⟨b2, hb2⟩, ⟨c2, hc2⟩, hab2, hbc2⟩
      dsimp only at hab1 hbc1 hab2 hbc2
      have hcases1 : (a1 = 0 ∧ b1 = 1 ∧ c1 = 2) ∨ (a1 = 0 ∧ b1 = 1 ∧ c1 = 3) ∨
                     (a1 = 0 ∧ b1 = 2 ∧ c1 = 3) ∨ (a1 = 1 ∧ b1 = 2 ∧ c1 = 3) := by omega
      have hcases2 : (a2 = 0 ∧ b2 = 1 ∧ c2 = 2) ∨ (a2 = 0 ∧ b2 = 1 ∧ c2 = 3) ∨
                     (a2 = 0 ∧ b2 = 2 ∧ c2 = 3) ∨ (a2 = 1 ∧ b2 = 2 ∧ c2 = 3) := by omega
      rcases hcases1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases hcases2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      all_goals
        first
        | (apply hdisj ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩ <;> (simp [triEdges]; done))
        | (apply hdisj ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide⟩ <;> (simp [triEdges]; done))
        | (apply hdisj ⟨⟨0, by decide⟩, ⟨3, by decide⟩, by decide⟩ <;> (simp [triEdges]; done))
        | (apply hdisj ⟨⟨1, by decide⟩, ⟨2, by decide⟩, by decide⟩ <;> (simp [triEdges]; done))
        | (apply hdisj ⟨⟨1, by decide⟩, ⟨3, by decide⟩, by decide⟩ <;> (simp [triEdges]; done))
        | (apply hdisj ⟨⟨2, by decide⟩, ⟨3, by decide⟩, by decide⟩ <;> (simp [triEdges]; done))
