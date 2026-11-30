-- Prove2me | solution 1 for ExtensionComplexity.TSP.Supplement.protocol_psd_factorization
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:19:15.535897+00:00
-- url     : https://prove2.me/submissions/833da154-e181-479a-ac82-91294116d167

import Mathlib
import Definitions.hex_e6.hex_19.Def_ConeLifts_StableSet_HasPSDFactorization
import Definitions.hex_20.hex_e3.Def_ExtensionComplexity_TSP_Supplement_OneWayProtocol

open ExtensionComplexity
open ExtensionComplexity.TSP
open ExtensionComplexity.TSP.Supplement

/-- Theorem 14, p. 17:17, both clauses with their printed message dimensions.
No nonzero-factor or positive-rank assumption is imposed. -/
theorem solution {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) (hM : ∀ i j, 0 ≤ M i j) (r : ℕ) :
    ((∃ P : OneWayProtocol ι κ r, P.Computes M) →
      ConeLifts.StableSet.HasPSDFactorization r M) ∧
    (ConeLifts.StableSet.HasPSDFactorization r M →
      ∃ P : OneWayProtocol ι κ (r + 1), P.Computes M) := by
        classical
        constructor
        · rintro ⟨P, hP⟩
          refine ⟨fun i => (P.alice i).density,
            fun j => ∑ o, (P.bob j).label o • (P.bob j).effect o,
            fun i => (P.alice i).positive, ?_, ?_⟩
          · intro j
            exact Matrix.posSemidef_sum _ (fun o _ =>
              ((P.bob j).positive o).smul (P.label_nonnegative j o))
          · intro i j
            rw [Matrix.trace_mul_comm, Matrix.sum_mul, Matrix.trace_sum]
            simpa [Matrix.smul_mul, Matrix.trace_smul, LabelledPOVM.expectation,
              LabelledPOVM.probability] using hP i j
        · rintro ⟨a, b, ha, hb, hab⟩
          let block : ℝ → Matrix (Fin r) (Fin r) ℝ → Matrix (Fin (r+1)) (Fin (r+1)) ℝ :=
            fun t A => Fin.cons (Fin.cons t (fun _ => 0)) (fun i => Fin.cons 0 (A i))
          have block_pos (t : ℝ) (A : Matrix (Fin r) (Fin r) ℝ)
              (ht : 0 ≤ t) (hA : A.PosSemidef) : (block t A).PosSemidef := by
            apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
            · change (block t A).conjTranspose = block t A
              ext i j
              simp only [Matrix.conjTranspose_apply]
              refine Fin.cases ?_ (fun i => ?_) i <;>
                refine Fin.cases ?_ (fun j => ?_) j
              · simp [block]
              · simp [block]
              · simp [block]
              · simpa [block, Matrix.conjTranspose_apply] using congrFun (congrFun hA.isHermitian i) j
            · intro x
              have hx := hA.dotProduct_mulVec_nonneg (fun i => x i.succ)
              simp only [dotProduct, Matrix.mulVec, star_trivial, Pi.star_apply] at hx ⊢
              simp [block, Fin.sum_univ_succ]
              nlinarith [mul_nonneg ht (sq_nonneg (x 0))]
          have block_trace (t : ℝ) (A : Matrix (Fin r) (Fin r) ℝ) :
              (block t A).trace = t + A.trace := by
            simp [Matrix.trace, Matrix.diag, block, Fin.sum_univ_succ]
          have block_mul (s t : ℝ) (A B : Matrix (Fin r) (Fin r) ℝ) :
              block s A * block t B = block (s*t) (A*B) := by
            ext i j
            simp only [Matrix.mul_apply]
            refine Fin.cases ?_ (fun i => ?_) i <;>
              refine Fin.cases ?_ (fun j => ?_) j <;>
              simp [block, Matrix.mul_apply, Fin.sum_univ_succ]
          have contract (D : Matrix (Fin (r+1)) (Fin (r+1)) ℝ) (hD : D.PosSemidef) :
              ∃ (s : ℝ), 0 < s ∧ (s⁻¹ • D).PosSemidef ∧ (1 - s⁻¹ • D).PosSemidef := by
            let s : ℝ := D.trace + 1
            have hs : 0 < s := by dsimp [s]; linarith [hD.trace_nonneg]
            refine ⟨s, hs, hD.smul (inv_nonneg.mpr hs.le), ?_⟩
            let e := Unitary.conjStarAlgAut ℝ (Matrix (Fin (r+1)) (Fin (r+1)) ℝ)
              hD.isHermitian.eigenvectorUnitary
            have hspec : e (Matrix.diagonal hD.isHermitian.eigenvalues) = D := by
              simpa [e, Function.comp_def] using hD.isHermitian.spectral_theorem.symm
            have heig (i : Fin (r+1)) : hD.isHermitian.eigenvalues i ≤ D.trace := by
              rw [hD.isHermitian.trace_eq_sum_eigenvalues]
              simpa using (Finset.single_le_sum
                (fun j _ => hD.eigenvalues_nonneg j) (Finset.mem_univ i))
            have hd : (1 - s⁻¹ • Matrix.diagonal hD.isHermitian.eigenvalues).PosSemidef := by
              have hid : (1 - s⁻¹ • Matrix.diagonal hD.isHermitian.eigenvalues) =
                  Matrix.diagonal (fun i => 1 - s⁻¹ * hD.isHermitian.eigenvalues i) := by
                ext i j
                by_cases hij : i = j <;> simp [Matrix.one_apply, Matrix.diagonal_apply, hij]
              rw [hid]
              apply Matrix.posSemidef_diagonal_iff.mpr
              intro i
              apply sub_nonneg.mpr
              apply (inv_mul_le_iff₀ hs).mpr
              dsimp [s]
              linarith [heig i]
            have hp : (e (1 - s⁻¹ • Matrix.diagonal hD.isHermitian.eigenvalues)).PosSemidef := by
              apply (Matrix.IsUnit.posSemidef_star_right_conjugate_iff
                (show IsUnit (hD.isHermitian.eigenvectorUnitary : Matrix (Fin (r+1)) (Fin (r+1)) ℝ) from Unitary.isUnit_coe)).mpr
              exact hd
            simpa only [map_sub, map_smul, map_one, hspec] using hp
          let c : ℝ := (∑ i, (a i).trace) + 1
          have hc : 0 < c := by
            have hsum : 0 ≤ ∑ i, (a i).trace := Finset.sum_nonneg (fun i _ => (ha i).trace_nonneg)
            dsimp [c]
            linarith
          have hca (i : ι) : (a i).trace ≤ c := by
            have h := Finset.single_le_sum (fun k _ => (ha k).trace_nonneg) (Finset.mem_univ i)
            dsimp [c]
            linarith
          let ρ : ι → QuantumState (r+1) := fun i =>
            { density := block (1 - c⁻¹ * (a i).trace) (c⁻¹ • a i)
              positive := block_pos _ _ (sub_nonneg.mpr ((inv_mul_le_iff₀ hc).mpr (by simpa using hca i)))
                ((ha i).smul (inv_nonneg.mpr hc.le))
              trace_one := by rw [block_trace, Matrix.trace_smul]; simp }
          choose s hs hE hEc using fun j => contract (block 0 (b j)) (block_pos 0 (b j) le_rfl (hb j))
          let E : κ → LabelledPOVM (r+1) := fun j =>
            { outcomeCount := 2
              label := fun o => if o = 0 then c * s j else 0
              effect := fun o => if o = 0 then (s j)⁻¹ • block 0 (b j) else 1 - (s j)⁻¹ • block 0 (b j)
              positive := by intro o; split_ifs; exact hE j; exact hEc j
              complete := by simp [Fin.sum_univ_two] }
          let P : OneWayProtocol ι κ (r+1) :=
            { alice := ρ
              bob := E
              label_nonnegative := by
                intro j o
                dsimp [E]
                split_ifs
                · exact mul_nonneg hc.le (hs j).le
                · exact le_rfl }
          refine ⟨P, ?_⟩
          intro i j
          change (E j).expectation (ρ i) = M i j
          simp only [LabelledPOVM.expectation, LabelledPOVM.probability, E,
            Fin.sum_univ_two, ↓reduceIte, Fin.zero_eta, Fin.isValue, one_ne_zero,
            zero_mul, add_zero]
          change c * s j * (((s j)⁻¹ • block 0 (b j)) *
            block (1 - c⁻¹ * (a i).trace) (c⁻¹ • a i)).trace = M i j
          rw [Matrix.smul_mul, Matrix.trace_smul, block_mul, block_trace,
            zero_mul, zero_add, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_mul_comm,
            hab i j]
          simp only [smul_eq_mul]
          field_simp [hc.ne', (hs j).ne']
