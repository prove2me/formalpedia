-- Prove2me | solution 1 for APSCounting893.Main.division_to_polynomial_native_reduction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T12:11:26.666194+00:00
-- url     : https://prove2.me/submissions/28e30b2e-f347-4ed1-88c3-da1d6169a441

import Theorems.hex_51.hex_d6.Thm_APSCounting893_Main_division_removed_circuit_correctness
import Theorems.hex_46.hex_ad.Thm_APSCounting893_Main_uniform_division_removal_circuit_encoding
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
lemma division_native_reduction :
    ∃ f : Word → Word,
      Turing.MultiTapeTM.ComputableTidilyInPolyTime f
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits ∧
      ∀ (P : CoefficientPresentation) (n : ℕ) (C : ArithmeticCircuit n),
        ValidCircuit P C →
        ∃ D : ArithmeticCircuit (n+1),
          ValidCircuit P D ∧
          (∀ g∈D.gates,match g with | .div _ _ => False | _ => True) ∧
          f ([false] ++ P.encode ++ C.encode)=[false] ++ P.encode ++ D.encode ∧
          (PolynomialAPS P (circuitPolynomials P D) ↔
            PolynomialAPS P (circuitPolynomials P C)) := by
  obtain ⟨f,hf,hCode⟩ := uniform_division_removal_circuit_encoding
  refine ⟨f,hf,?_⟩
  intro P n C hValid
  obtain ⟨hDValid,hDNoDiv,hAPS,hCount,Q,hQ,hPolys⟩ :=
    division_removed_circuit_correctness P C hValid
  refine ⟨divisionRemovedCircuit C,hDValid,?_,hCode P n C,hAPS⟩
  intro g hg
  have h := hDNoDiv g hg
  cases g <;> first | trivial | exact h
end APSCounting893.Main
end Component_0

open APSCounting893.Main
theorem solution :
    ∃ f : Word → Word,
      Turing.MultiTapeTM.ComputableTidilyInPolyTime f
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits ∧
      ∀ (P : CoefficientPresentation) (n : ℕ) (C : ArithmeticCircuit n),
        ValidCircuit P C →
        ∃ D : ArithmeticCircuit (n+1),
          ValidCircuit P D ∧
          (∀ g∈D.gates,match g with | .div _ _ => False | _ => True) ∧
          f ([false] ++ P.encode ++ C.encode)=[false] ++ P.encode ++ D.encode ∧
          (PolynomialAPS P (circuitPolynomials P D) ↔
            PolynomialAPS P (circuitPolynomials P C)) := by
  exact division_native_reduction
