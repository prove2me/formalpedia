-- Prove2me | solution 1 for P06_SelectedSlotBitVectorWitness
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T17:35:06.871883+00:00
-- url     : https://prove2.me/submissions/19b517f9-e25c-4083-83fa-a2ea8daca18f

import Definitions.hex_31.hex_94.Def_P06_BitVectorWitnessModel
import Theorems.hex_40.hex_6a.Thm_P06_SelectedSlotExplicitWitnessField

set_option autoImplicit false
noncomputable section
open P06ExplicitWitnessField P06BitVectorWitness

theorem solution {k m : Nat}
    (p : MvPolynomial (Fin k) (MvPolynomial (Fin m) (ZMod 2)))
    (a : Fin k → Bool) (hres : evalBooleanProof a p ≠ 0) :
    let D := (evalBooleanProof a p).totalDegree
    let K := WitnessField D
    let f := algebraMap (ZMod 2) K
    ∃ bits : Fin m → Fin (extensionDegree D) → Fin 2,
      MvPolynomial.eval (fun j => decodeBits D (bits j))
        (evalBooleanProof a (MvPolynomial.map (MvPolynomial.map f) p)) ≠ 0 ∧
      ¬ ∃ repair : MvPolynomial (Fin k)
          (MvPolynomial (Fin k) (MvPolynomial (Fin m) K)),
          MvPolynomial.eval (fun _ => (0 :
            MvPolynomial (Fin k) (MvPolynomial (Fin m) K))) repair = 0 ∧
          MvPolynomial.eval (fun i =>
            (MvPolynomial.X i ^ 2 - MvPolynomial.X i :
              MvPolynomial (Fin k) (MvPolynomial (Fin m) K))) repair =
                MvPolynomial.map (MvPolynomial.map f) p := by
  let D := (evalBooleanProof a p).totalDegree
  let K := WitnessField D
  obtain ⟨u, hu, hnr⟩ := (P06_SelectedSlotExplicitWitnessField p a hres).2.2.2
  let bits : Fin m → Fin (extensionDegree D) → Fin 2 := fun j i =>
    (ZMod.finEquiv 2).symm ((witnessBasis D).equivFun (u j) i)
  have hdecode : (fun j : Fin m => decodeBits D (bits j)) = u := by
    funext j
    simp [decodeBits, bits]
  refine ⟨bits, ?_, hnr⟩
  rw [hdecode]
  exact hu

#print axioms solution
