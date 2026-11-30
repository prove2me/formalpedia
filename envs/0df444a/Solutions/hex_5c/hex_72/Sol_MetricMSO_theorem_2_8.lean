-- Prove2me | solution 1 for MetricMSO.theorem_2_8
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-28T08:11:10.91461+00:00
-- url     : https://prove2.me/submissions/849dae89-454e-4e27-a3c2-a4540225674a

import Mathlib
import Theorems.hex_d0.hex_1a.Thm_MetricMSO_Compiled_model_answer_correct
import Theorems.hex_0c.hex_b1.Thm_MetricMSO_Compiled_compile_treewidth_model
import Theorems.hex_20.hex_2d.Thm_MetricMSO_Compiled_evaluate_model_machine
import Definitions.hex_95.hex_02.Def_MetricMSO_CompiledMachines
import Theorems.hex_f7.hex_fe.Thm_BinaryTM2_compose_outputs_within

namespace MetricMSO.Compiled

open HMBinPacking (OutputsWithin)
open PlantedSubgraphLD (tw)

private theorem fixedPow {f : ℕ → ℕ} (h : Computable f) (d : ℕ) :
    Computable (fun k => (f k)^d) := by
  induction d with
  | zero => simpa using (Computable.const (α := ℕ) (1 : ℕ))
  | succ d ih => simpa only [pow_succ] using Primrec.nat_mul.to_comp.comp ih h

private theorem composeBound (f b n a d l : ℕ) (hl : l ≤ f*(n+1)^a) :
    f*(n+1)^a + b*(l+1)^d + 2*(l+1) ≤
      ((b+3)*(f+1)^(d+1)) * (n+1)^(a*(d+1)) := by
  let x := (f+1)*(n+1)^a
  have hn : 1 ≤ (n+1)^a := Nat.one_le_pow _ _ (by omega)
  have hx : 1 ≤ x := by dsimp [x]; exact Nat.mul_pos (Nat.succ_pos f) hn
  have hf : f*(n+1)^a ≤ x := by dsimp [x]; exact Nat.mul_le_mul_right _ (by omega)
  have hl' : l+1 ≤ x := by dsimp [x]; rw [Nat.add_mul,one_mul]; omega
  have hd : x^d ≤ x^(d+1) := Nat.pow_le_pow_right hx (by omega)
  have h1 : x ≤ x^(d+1) := by
    have hh : x^1 ≤ x^(d+1) := Nat.pow_le_pow_right hx (by omega)
    simpa using hh
  calc
    _ ≤ x^(d+1) + b*x^(d+1) + 2*x^(d+1) :=
      Nat.add_le_add (Nat.add_le_add (hf.trans h1)
        (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hl' _).trans hd)))
        (Nat.mul_le_mul_left _ (hl'.trans h1))
    _ = (b+3)*x^(d+1) := by ring
    _ = _ := by dsimp [x]; rw [mul_pow, pow_mul]; ring

/-- Compose a uniform width-parameterized model compiler with a polynomial-time evaluator.
The bound includes moving the entire intermediate binary word between the two machines. -/
private theorem compiled_courcelle :
    ∃ f : ℕ → ℕ, Computable f ∧ ∃ c : ℕ, ∀ task : Task,
      ∃ M : Turing.TM2ComputableAux Bool Bool,
        ∀ (I : Instance) (rV rE : ℕ) (φ : Formula) (w : Weights I rV rE),
          NoMetric φ → IsFormulaIn φ rV rE →
          ∃ out, CorrectAnswer task I φ rV rE w out ∧
            OutputsWithin M (encodeInput task I φ rV rE w) out
              (f (φ.length + tw I.G) * ((encodeInput task I φ rV rE w).length + 1)^c) := by
  obtain ⟨f,hf,a,comp⟩ := compile_treewidth_model
  obtain ⟨E,b,d,eval⟩ := evaluate_model_machine
  refine ⟨fun k => (b+3)*(f k+1)^(d+1),?_,a*(d+1),?_⟩
  · exact Primrec.nat_mul.to_comp.comp (Computable.const _)
      (fixedPow (Primrec.nat_add.to_comp.comp hf (Computable.const 1)) _)
  · intro task
    obtain ⟨C,hC⟩ := comp task
    obtain ⟨M,hM⟩ := BinaryTM2.compose_outputs_within C E
    refine ⟨M,?_⟩
    intro I rV rE φ w hno hscope
    obtain ⟨p,hp,hl,hr⟩ := hC I rV rE φ w hno hscope
    refine ⟨p.answer task, model_answer_correct p task I φ rV rE w hp,?_⟩
    obtain ⟨run⟩ := hM _ _ _ _ _ hr (eval task p)
    exact ⟨⟨⟨run.steps,run.evals_in_steps⟩,run.steps_le_m.trans (composeBound _ _ _ _ _ _ hl)⟩⟩

end MetricMSO.Compiled

open MetricMSO
open HMBinPacking (OutputsWithin)
open PlantedSubgraphLD (tw)

theorem solution :
    ∃ f : ℕ → ℕ, Computable f ∧ ∃ c : ℕ, ∀ task : Task,
      ∃ M : Turing.TM2ComputableAux Bool Bool,
        ∀ (I : Instance) (rV rE : ℕ) (φ : Formula) (w : Weights I rV rE),
          NoMetric φ → IsFormulaIn φ rV rE →
          ∃ out, CorrectAnswer task I φ rV rE w out ∧
            OutputsWithin M (encodeInput task I φ rV rE w) out
              (f (φ.length + tw I.G) * ((encodeInput task I φ rV rE w).length + 1) ^ c) := MetricMSO.Compiled.compiled_courcelle
