-- Prove2me | solution 1 for Cycbp.exists_rE_le_runTime
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:40:57.965779+00:00
-- url     : https://prove2.me/submissions/e01ca875-f642-4dbf-8e39-06ad6cde4bec

import Definitions.hex_e6.hex_c7.Def_Cycbp_LemmaC
import Definitions.hex_f9.hex_7e.Def_FMS1_Even_Lower_StepOdd
import Definitions.hex_bd.hex_df.Def_FMS1_Even_Lower_Present
import Definitions.hex_6a.hex_7c.Def_FMS1_Even_Lower_Ell
import Theorems.hex_69.hex_e3.Thm_Cycbp_step_map
import Theorems.hex_fe.hex_2b.Thm_Cycbp_pd_runTime_ge
import Theorems.hex_2c.hex_55.Thm_Cycbp_ellE_arith
import Mathlib.Tactic.LinearCombination

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem proc_succ (k : ℕ) (G : SimpleGraph V) (i : ℕ) :
    proc k G (i + 1) = step k (proc k G i) :=
  Function.iterate_succ_apply' _ _ _

end Cycbp

namespace Cycbp

open SimpleGraph

universe u v

variable {V : Type u} {W : Type v}

theorem proc_map (f : V ↪ W) (G : SimpleGraph V) (k i : ℕ) :
    proc k (G.map f) i = (proc k G i).map f := by
  induction i with
  | zero => rfl
  | succ i ih => rw [proc_succ, proc_succ, ih, step_map]

theorem runTime_map (f : V ↪ W) (G : SimpleGraph V) (k : ℕ) :
    runTime k (G.map f) = runTime k G := by
  unfold runTime
  congr 1
  ext i
  simp only [Set.mem_ofPred_eq, proc_map, (SimpleGraph.map_injective f).eq_iff]

end Cycbp

open Cycbp

theorem solution (k : ℕ) (hk : 4 ≤ k) (heven : Even k) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ G : SimpleGraph (Fin n), rE n k ≤ runTime k G := by
  refine ⟨2 * k ^ 3, fun n hn => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := ellE_arith hk heven hn
  refine ⟨(PD (ellE n k)).map (Fin.castLEEmb h2), ?_⟩
  rw [runTime_map]
  exact pd_runTime_ge hk heven h1 h3 h4
