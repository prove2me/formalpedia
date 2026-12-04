-- Prove2me | solution 1 for CVStabilizer.stabilizer_code_encodes
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T21:36:00.682084+00:00
-- url     : https://prove2.me/submissions/95d86d94-995c-4eca-89e9-1de8f5dddf5a

import Mathlib
import Definitions.hex_d7.hex_7e.Def_CVStabilizer_Weyl
import Theorems.hex_26.hex_eb.Thm_CVStabilizer_stabilizer_valid
import Theorems.hex_d7.hex_e9.Thm_CVStabilizer_normalizer_eq_orthogonal
import Theorems.hex_65.hex_e4.Thm_CVStabilizer_finrank_orthogonal
import Theorems.hex_4c.hex_19.Thm_CVStabilizer_finrank_quotient
import Theorems.hex_46.hex_f9.Thm_CVStabilizer_exists_logical_basis
import Theorems.hex_52.hex_ce.Thm_CVStabilizer_logical_weyl_relations
import Theorems.hex_94.hex_09.Thm_CVStabilizer_logical_pauli_structure

open CVStabilizer

theorem solution (n k : ℕ) (u : Fin k → PhaseSpace n)
    (hu : LinearIndependent ℝ u) (hiso : ∀ i j, omega n (u i) (u j) = 0) :
    let W : Submodule ℝ (PhaseSpace n) := Submodule.span ℝ (Set.range u)
    let Wω : Submodule ℝ (PhaseSpace n) := (omega n).orthogonal W
    ((∀ w ∈ W, ∀ w' ∈ W, weyl w ∘ weyl w' = weyl (w + w')) ∧
      (∀ w ∈ W, ∀ w' ∈ W, weyl w ∘ weyl w' = weyl w' ∘ weyl w) ∧
      weyl (0 : PhaseSpace n) = id ∧
      Function.Injective (weyl (n := n)) ∧
      (∀ w ∈ W, weyl w ≠ fun ψ => -ψ)) ∧
    (∀ v : PhaseSpace n, (∀ w ∈ W, weyl v ∘ weyl w = weyl w ∘ weyl v) ↔ v ∈ Wω) ∧
    (∀ v : PhaseSpace n,
      (∀ w ∈ W, ∃ w' ∈ W, weyl v ∘ weyl w ∘ weyl (-v) = weyl w') ↔ v ∈ Wω) ∧
    k ≤ n ∧ W ≤ Wω ∧ Module.finrank ℝ Wω = 2 * n - k ∧
    Module.finrank ℝ (Wω ⧸ W.comap Wω.subtype) = 2 * (n - k) ∧
    ∃ x z : Fin (n - k) → PhaseSpace n,
      (∀ i, x i ∈ Wω ∧ z i ∈ Wω) ∧
      (∀ i j, omega n (x i) (x j) = 0 ∧ omega n (z i) (z j) = 0 ∧
        omega n (x i) (z j) = if i = j then 1 else 0) ∧
      LinearIndependent ℝ (Sum.elim u (Sum.elim x z)) ∧
      Submodule.span ℝ (Set.range (Sum.elim u (Sum.elim x z))) = Wω ∧
      (∀ (i j : Fin (n - k)) (s t : ℝ),
        weyl (s • x i) ∘ weyl (t • x j) = weyl (t • x j) ∘ weyl (s • x i) ∧
        weyl (s • z i) ∘ weyl (t • z j) = weyl (t • z j) ∘ weyl (s • z i) ∧
        weyl (s • x i) ∘ weyl (t • z j) =
          (fun ψ => Complex.exp
              (((Real.pi * s * t * (if i = j then 1 else 0) : ℝ) : ℂ) * Complex.I) • ψ)
            ∘ weyl (t • z j) ∘ weyl (s • x i)) ∧
      (let φ : PhaseSpace (n - k) → PhaseSpace n := fun a => ∑ i, (a.1 i • x i + a.2 i • z i);
        Function.Injective φ ∧
        (∀ a b, omega n (φ a) (φ b) = omega (n - k) a b) ∧
        (∀ a b, weyl (φ a) ∘ weyl (φ b) =
          (fun ψ => Complex.exp (((Real.pi * omega (n - k) a b / 2 : ℝ) : ℂ) * Complex.I) • ψ)
            ∘ weyl (φ (a + b))) ∧
        (∀ i, φ (Pi.single i 1, 0) = x i ∧ φ (0, Pi.single i 1) = z i)) := by
  intro W Wω
  obtain ⟨h1, h2, h3, h4, h5⟩ := stabilizer_valid n k u hiso
  obtain ⟨hc, hn⟩ := normalizer_eq_orthogonal n k u hiso
  obtain ⟨hk, hle, hdim⟩ := finrank_orthogonal n k u hu hiso
  obtain ⟨x, z, hmem, hom, hli, hsp⟩ := exists_logical_basis n k u hu hiso
  have hxx : ∀ i j, omega n (x i) (x j) = 0 := fun i j => (hom i j).1
  have hzz : ∀ i j, omega n (z i) (z j) = 0 := fun i j => (hom i j).2.1
  have hxz : ∀ i j, omega n (x i) (z j) = if i = j then 1 else 0 := fun i j => (hom i j).2.2
  exact ⟨⟨h1, h2, h3, h4, fun w _ => h5 w⟩, hc, hn, hk, hle, hdim,
    finrank_quotient n k u hu hiso, x, z, hmem, hom, hli, hsp,
    logical_weyl_relations n (n - k) x z hxx hzz hxz,
    logical_pauli_structure n (n - k) x z hxx hzz hxz⟩
