-- Prove2me | solution 1 for SignFreeOracle.Separation.lemma_3_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:30:49.96382+00:00
-- url     : https://prove2.me/submissions/9b7e0d27-155e-480c-9a26-221354af00b1

import Definitions.hex_f2.hex_29.Def_SignFreeOracle_Separation_Family
import Definitions.hex_71.hex_0e.Def_SignFreeOracle_Separation_Encoding
import Theorems.hex_be.hex_26.Thm_SignFreeOracle_Separation_ExplicitBase_program_exists
import Theorems.hex_99.hex_06.Thm_SignFreeOracle_Separation_ExplicitBase_baseGraph_conditions
import Theorems.hex_a7.hex_cc.Thm_SignFreeOracle_OTMKit_otm_of_eval

set_option autoImplicit false

open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation SignFreeOracle.Separation.ExplicitBase

theorem L35_output_eq (n : ℕ) :
    baseOutput n = codeNat (baseN n) ++ ((List.finRange (baseN n)).flatMap fun u =>
      (List.finRange (baseN n)).map fun v =>
        @decide ((baseGraph n).Adj u v) (Classical.propDecidable _)) := by
  have hb : ∀ u v : Fin (baseN n), @decide ((baseGraph n).Adj u v) (Classical.propDecidable _) =
      adjB (baseN n) (baseTable n) u v := by
    intro u v
    cases h : adjB (baseN n) (baseTable n) u v
    · have : ¬ (baseGraph n).Adj u v := by
        change ¬ (adjB (baseN n) (baseTable n) u v = true); simp [h]
      exact @decide_eq_false _ (Classical.propDecidable _) this
    · have : (baseGraph n).Adj u v := by
        change adjB (baseN n) (baseTable n) u v = true; exact h
      exact @decide_eq_true _ (Classical.propDecidable _) this
  simp only [hb]
  rw [baseOutput, codeNat]
  congr 1
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
  congr 1
  funext u
  rw [List.map_map]
  rfl

theorem solution :
    ∃ (N : ℕ → ℕ) (B : ∀ n, SimpleGraph (Fin (N n))) (M : OTM) (n₀ : ℕ),
      ∀ n, n₀ ≤ n → BaseConditions n (N n) (B n) ∧
        ∃ T : ℕ, M.result (fun _ => false) (List.replicate n true) T ≠ none ∧
          M.output (fun _ => false) (List.replicate n true) T =
            codeNat (N n) ++ ((List.finRange (N n)).flatMap fun u =>
              (List.finRange (N n)).map fun v => @decide ((B n).Adj u v) (Classical.propDecidable _)) := by
  obtain ⟨r, p, ki, ko, hp⟩ := program_exists
  obtain ⟨M, C, k, hM⟩ := SignFreeOracle.OTMKit.otm_of_eval r p ki ko (fun x => baseOutput x.length)
  obtain ⟨n₀, hn₀⟩ := baseGraph_conditions
  refine ⟨baseN, baseGraph, M, n₀, fun n hn => ⟨hn₀ n hn, ?_⟩⟩
  obtain ⟨t, ht⟩ := hp (List.replicate n true)
  have h := hM (fun _ => false) (List.replicate n true) t ht _ le_rfl
  refine ⟨_, h.1, ?_⟩
  rw [h.2, List.length_replicate, L35_output_eq]
