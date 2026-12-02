-- Prove2me | solution 1 for APSCounting893.Main.power_basis_prefix_reduced_aps_sampling_success
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T08:26:55.470983+00:00
-- url     : https://prove2.me/submissions/71343190-838c-4ecd-8097-880fae1700c9

import Mathlib.Data.Finsupp.Encodable
import Theorems.hex_96.hex_a8.Thm_APSCounting893_Main_field_reduced_aps_sampling_success
import Theorems.hex_29.hex_ce.Thm_APSCounting893_Main_finite_field_prefix_power_basis_grid
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma indexed_reduced_aps_sampling_success
    (K : Type) [Field K] [Countable K] {n M : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) K) (D : ℕ)
    (hn : 0 < n) (hD : 2 ≤ D) (hF : ∀ i,(F i).totalDegree ≤ D)
    (hDim : RSCapacity.algDim (imageClosure (fun j =>
      MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (F j))) =
        ((n : ℕ∞) : WithBot ℕ∞))
    (beta : Fin M → K) (hBeta : Function.Injective beta) (hM : 0 < M)
    (hSize : 48 * ((n+(n+1))+1) * (2*(n+(n+1))+1) * D^(n+(n+1)) ≤ M) :
    (Set.ncard {theta : Fin (n+n+(n+1)) → Fin M |
      ((MvPolynomial.eval (fun _ : Fin 4 => (0 : K))
        (nestedTrailing [0,1,2]
          (auxiliaryResultant F
            (fun i => beta (theta ((i.castAdd n).castAdd (n+1))))
            (fun i => beta (theta ((i.natAdd n).castAdd (n+1))))
            (fun i => beta (theta (i.natAdd (n+n)))) (fun _ => D)))) = 0 ↔
        (0 : Affine (AlgebraicClosure K) (n+1)) ∈ imageClosure
          (fun j => MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (F j)))} : ℝ) /
      (Fintype.card (Fin (n+n+(n+1)) → Fin M) : ℝ) ≥ (11:ℝ)/12 := by
  classical
  let B := Finset.univ.image beta
  have hCard : B.card = M := by
    rw [Finset.card_image_of_injective _ hBeta]
    simp
  have hB : B.Nonempty := Finset.card_pos.mp (by omega)
  let e : Fin M ≃ {q // q ∈ B} :=
    Equiv.ofBijective (fun a => ⟨beta a,Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩⟩)
      ⟨fun a b h => hBeta (congrArg Subtype.val h),by
        rintro ⟨q,hq⟩
        obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hq
        exact ⟨a,rfl⟩⟩
  let grid := Equiv.piCongrRight (fun _ : Fin (n+n+(n+1)) => e)
  let good : (Fin (n+n+(n+1)) → {q // q ∈ B}) → Prop := fun theta =>
    ((MvPolynomial.eval (fun _ : Fin 4 => (0 : K))
      (nestedTrailing [0,1,2]
        (auxiliaryResultant F
          (fun i => (theta ((i.castAdd n).castAdd (n+1))).val)
          (fun i => (theta ((i.natAdd n).castAdd (n+1))).val)
          (fun i => (theta (i.natAdd (n+n))).val) (fun _ => D)))) = 0 ↔
      (0 : Affine (AlgebraicClosure K) (n+1)) ∈ imageClosure
        (fun j => MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (F j)))
  have hCount : Set.ncard {theta | good (grid theta)} = Set.ncard {theta | good theta} :=
    Set.ncard_congr' (Equiv.subtypeEquiv grid (fun _ => Iff.rfl))
  have hTotal := Fintype.card_congr grid
  have h := field_reduced_aps_sampling_success K F D hn hD hF hDim B hB (by simpa only [hCard] using hSize)
  change (Set.ncard {theta | good theta} : ℝ) /
    (Fintype.card (Fin (n+n+(n+1)) → {q // q ∈ B}) : ℝ) ≥ (11:ℝ)/12 at h
  change (Set.ncard {theta | good (grid theta)} : ℝ) /
    (Fintype.card (Fin (n+n+(n+1)) → Fin M) : ℝ) ≥ (11:ℝ)/12
  rwa [hCount,hTotal]
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma power_basis_prefix_reduced_aps_sampling_success_proof
    (p : ℕ) [Fact p.Prime] (f : Polynomial (ZMod p)) [Fact (Irreducible f)] {n M : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) (AdjoinRoot f)) (D : ℕ)
    (hn : 0 < n) (hD : 2 ≤ D) (hF : ∀ i,(F i).totalDegree ≤ D)
    (hDim : RSCapacity.algDim (imageClosure (fun j =>
      MvPolynomial.map (algebraMap (AdjoinRoot f) (AlgebraicClosure (AdjoinRoot f))) (F j))) =
        ((n : ℕ∞) : WithBot ℕ∞))
    (hf : f.Monic) (hCard : M ≤ p^f.natDegree) (hM : 0 < M)
    (hSize : 48 * ((n+(n+1))+1) * (2*(n+(n+1))+1) * D^(n+(n+1)) ≤ M) :
    let beta : Fin M → AdjoinRoot f := fun a =>
      ∑ i : Fin f.natDegree, ((a.val/p^i.val%p : ℕ) : AdjoinRoot f) * AdjoinRoot.root f ^ i.val
    (Set.ncard {theta : Fin (n+n+(n+1)) → Fin M |
      ((MvPolynomial.eval (fun _ : Fin 4 => (0 : (AdjoinRoot f)))
        (nestedTrailing [0,1,2]
          (auxiliaryResultant F
            (fun i => beta (theta ((i.castAdd n).castAdd (n+1))))
            (fun i => beta (theta ((i.natAdd n).castAdd (n+1))))
            (fun i => beta (theta (i.natAdd (n+n)))) (fun _ => D)))) = 0 ↔
        (0 : Affine (AlgebraicClosure (AdjoinRoot f)) (n+1)) ∈ imageClosure
          (fun j => MvPolynomial.map (algebraMap (AdjoinRoot f) (AlgebraicClosure (AdjoinRoot f))) (F j)))} : ℝ) /
      (Fintype.card (Fin (n+n+(n+1)) → Fin M) : ℝ) ≥ (11:ℝ)/12 := by
  letI : Countable (AddMonoidAlgebra (ZMod p) ℕ) :=
    (AddMonoidAlgebra.coeffEquiv : AddMonoidAlgebra (ZMod p) ℕ ≃ (ℕ →₀ ZMod p)).injective.countable
  letI : Countable (Polynomial (ZMod p)) := (Polynomial.toFinsupp_injective (R:=ZMod p)).countable
  letI : Countable (AdjoinRoot f) := (AdjoinRoot.mk_surjective (g:=f)).countable
  have hGrid := finite_field_prefix_power_basis_grid p (Fact.out : p.Prime) f hf M hCard
  exact indexed_reduced_aps_sampling_success (AdjoinRoot f) F D hn hD hF hDim
    (fun a => ∑ i : Fin f.natDegree,
      ((a.val/p^i.val%p : ℕ) : AdjoinRoot f) * AdjoinRoot.root f ^ i.val)
    hGrid.1 hM hSize
end APSCounting893.Main
end Component_1

open APSCounting893.Main
theorem solution
    (p : ℕ) [Fact p.Prime] (f : Polynomial (ZMod p)) [Fact (Irreducible f)] {n M : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) (AdjoinRoot f)) (D : ℕ)
    (hn : 0 < n) (hD : 2 ≤ D) (hF : ∀ i,(F i).totalDegree ≤ D)
    (hDim : RSCapacity.algDim (imageClosure (fun j =>
      MvPolynomial.map (algebraMap (AdjoinRoot f) (AlgebraicClosure (AdjoinRoot f))) (F j))) =
        ((n : ℕ∞) : WithBot ℕ∞))
    (hf : f.Monic) (hCard : M ≤ p^f.natDegree) (hM : 0 < M)
    (hSize : 48 * ((n+(n+1))+1) * (2*(n+(n+1))+1) * D^(n+(n+1)) ≤ M) :
    let beta : Fin M → AdjoinRoot f := fun a =>
      ∑ i : Fin f.natDegree, ((a.val/p^i.val%p : ℕ) : AdjoinRoot f) * AdjoinRoot.root f ^ i.val
    (Set.ncard {theta : Fin (n+n+(n+1)) → Fin M |
      ((MvPolynomial.eval (fun _ : Fin 4 => (0 : (AdjoinRoot f)))
        (nestedTrailing [0,1,2]
          (auxiliaryResultant F
            (fun i => beta (theta ((i.castAdd n).castAdd (n+1))))
            (fun i => beta (theta ((i.natAdd n).castAdd (n+1))))
            (fun i => beta (theta (i.natAdd (n+n)))) (fun _ => D)))) = 0 ↔
        (0 : Affine (AlgebraicClosure (AdjoinRoot f)) (n+1)) ∈ imageClosure
          (fun j => MvPolynomial.map (algebraMap (AdjoinRoot f) (AlgebraicClosure (AdjoinRoot f))) (F j)))} : ℝ) /
      (Fintype.card (Fin (n+n+(n+1)) → Fin M) : ℝ) ≥ (11:ℝ)/12 := by
  exact power_basis_prefix_reduced_aps_sampling_success_proof p f F D hn hD hF hDim hf hCard hM hSize

