-- Prove2me | solution 1 for ZSZLPCodes.theorem_D_3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T06:25:37.374829+00:00
-- url     : https://prove2.me/submissions/099fab03-d683-453b-a5ca-a12760207449

import Mathlib
import Definitions.hex_21.hex_25.Def_ZSZLPCodes_GroupAlgebra
import Definitions.hex_74.hex_2d.Def_ZSZLPCodes_BinaryCodes
import Definitions.hex_97.hex_71.Def_ZSZLPCodes_QAbelian

open Finset Matrix ZSZLPCodes

section
variable {G : Type*} [CommGroup G] [Fintype G]

private noncomputable def invGA : GA G →+* GA G :=
  MonoidAlgebra.mapDomainRingHom (ZMod 2) invMonoidHom

omit [Fintype G] in
private theorem coeff_inv (x : GA G) (g : G) : (invGA x).coeff g = x.coeff g⁻¹ := by
  change (MonoidAlgebra.mapDomain (fun h : G => h⁻¹) x).coeff g = _
  rw [MonoidAlgebra.coeff_mapDomain]
  simpa using Finsupp.mapDomain_apply (Equiv.inv G).injective x.coeff g⁻¹

omit [Fintype G] in
private theorem invGA_invGA (x : GA G) : invGA (invGA x) = x := by
  ext g
  rw [coeff_inv, coeff_inv, inv_inv]

omit [Fintype G] in
private theorem transpose_reg (x : GA G) : (leftReg x)ᵀ = leftReg (invGA x) := by
  ext i j
  simp [leftReg, coeff_inv]

omit [Fintype G] in
private theorem coeff_inj {k : ℕ} : Function.Injective (blockVec (G := G) (k := k)) := by
  intro x y h
  funext i
  ext g
  exact congrFun h (i,g)

private noncomputable def fromVec {k : ℕ} (x : Fin k × G → ZMod 2) (i : Fin k) : GA G :=
  MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm (fun g => x (i,g)))

private theorem fromVec_right {k : ℕ} (x : Fin k × G → ZMod 2) :
    blockVec (fromVec x) = x := by
  funext ⟨i,g⟩
  simp [blockVec, fromVec]

private def blocks {m n : ℕ} (A : Fin m → Fin n → GA G) :
    Matrix (Fin m × G) (Fin n × G) (ZMod 2) :=
  fun i j => leftReg (A i.1 j.1) i.2 j.2

private theorem block_mul {m n : ℕ} (A : Fin m → Fin n → GA G) (x : Fin n → GA G) :
    blocks A *ᵥ blockVec x = blockVec (fun i => ∑ j, A i j * x j) := by
  classical
  funext ⟨i,g⟩
  simp only [mulVec_apply_eq_sum, Fintype.sum_prod_type, blocks, leftReg, blockVec,
    MonoidAlgebra.coeff_sum, Finset.sum_apply']
  apply Finset.sum_congr rfl
  intro j _
  rw [MonoidAlgebra.coeff_mul_apply_right, Finsupp.sum_fintype]
  simp

private theorem coeff_mem {m n : ℕ}
    (H : Matrix (Fin m × G) (Fin n × G) (ZMod 2))
    {v : Fin n × G → ZMod 2} (hv : v ∈ rowSpace H) :
    ∃ x : Fin m → GA G, Hᵀ *ᵥ blockVec x = v := by
  classical
  have hle : rowSpace H ≤ LinearMap.range Hᵀ.mulVecLin := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨Pi.single i 1, by
      rw [mulVecLin_apply]
      funext j
      simp [mulVec, dotProduct_single]⟩
  obtain ⟨x,hx⟩ := hle hv
  exact ⟨fromVec x, (by rwa [fromVec_right])⟩

private noncomputable def X (a b c d : GA G) : Fin 2 → Fin 5 → GA G :=
  ![![a, 0, b, 0, invGA c], ![0, a, 0, b, invGA d]]

private noncomputable def Z (a b c d : GA G) : Fin 2 → Fin 5 → GA G :=
  ![![c, d, 0, 0, invGA a], ![0, 0, c, d, invGA b]]

omit [Fintype G] in
private theorem hx_blocks (a b c d : GA G) : abelianHX a b c d = blocks (X a b c d) := by
  ext ⟨i,g⟩ ⟨j,h⟩
  fin_cases i <;> fin_cases j <;>
    simp [abelianHX, fiveBlockHX, blocks, X, transpose_reg, leftReg]

omit [Fintype G] in
private theorem hz_blocks (a b c d : GA G) : abelianHZ a b c d = blocks (Z a b c d) := by
  ext ⟨i,g⟩ ⟨j,h⟩
  fin_cases i <;> fin_cases j <;>
    simp [abelianHZ, fiveBlockHZ, blocks, Z, transpose_reg, leftReg]

omit [Fintype G] in
private theorem blocks_transpose {m n : ℕ} (A : Fin m → Fin n → GA G) :
    (blocks A)ᵀ = blocks (fun i j => invGA (A j i)) := by
  ext ⟨i,g⟩ ⟨j,h⟩
  exact congrFun (congrFun (transpose_reg (A j i)) g) h

private theorem row_equations {m n : ℕ} (A : Fin m → Fin n → GA G) (v : Fin n → GA G)
    (h : blockVec v ∈ rowSpace (blocks A)) :
    ∃ x : Fin m → GA G, ∀ i, (∑ j, invGA (A j i) * x j) = v i := by
  obtain ⟨x,hx⟩ := coeff_mem _ h
  rw [blocks_transpose, block_mul] at hx
  exact ⟨x, fun i => congrFun (coeff_inj hx) i⟩

omit [Fintype G] in
private theorem binary_cancel (x : GA G) : x + x = 0 := by
  ext g
  exact (show ∀ y : ZMod 2, y + y = 0 by decide) (x.coeff g)

private theorem block_weight {k : ℕ} (v : Fin k → GA G) :
    hammingNorm (blockVec v) = ∑ i, wt (v i) := by
  calc
    hammingNorm (blockVec v) =
        (∑ x : Fin k × G, if blockVec v x ≠ 0 then (1 : ℕ) else 0) :=
      (Finset.sum_boole (R := ℕ) (fun x => blockVec v x ≠ 0) univ).symm
    _ = ∑ i, wt (v i) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      have he : (univ.filter fun g => (v i).coeff g ≠ 0) = (v i).coeff.support := by
        ext g
        simp
      calc
        _ = (univ.filter fun g => (v i).coeff g ≠ 0).card :=
          Finset.sum_boole (R := ℕ) (fun g => (v i).coeff g ≠ 0) univ
        _ = _ := congrArg Finset.card he

private theorem x_bound {a b c d : GA G} {v : Fin 5 → GA G}
    (h : IsXLogical (abelianHX a b c d) (abelianHZ a b c d) (blockVec v)) :
    cssDistance (abelianHX a b c d) (abelianHZ a b c d) ≤ (hammingNorm (blockVec v) : ℕ∞) :=
  (min_le_left _ _).trans (iInf_le_of_le _ (iInf_le _ h))

private theorem z_bound {a b c d : GA G} {v : Fin 5 → GA G}
    (h : IsZLogical (abelianHX a b c d) (abelianHZ a b c d) (blockVec v)) :
    cssDistance (abelianHX a b c d) (abelianHZ a b c d) ≤ (hammingNorm (blockVec v) : ℕ∞) :=
  (min_le_right _ _).trans (iInf_le_of_le _ (iInf_le _ h))

end

theorem solution {G : Type*} [CommGroup G] [Fintype G] (a b c d : GA G)
    (h : ¬(a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)) :
    (IsXLogical (abelianHX a b c d) (abelianHZ a b c d) (blockVec ![d, c, 0, 0, 0]) ∨
        IsXLogical (abelianHX a b c d) (abelianHZ a b c d) (blockVec ![0, 0, d, c, 0]) ∨
        IsZLogical (abelianHX a b c d) (abelianHZ a b c d) (blockVec ![b, 0, a, 0, 0]) ∨
        IsZLogical (abelianHX a b c d) (abelianHZ a b c d) (blockVec ![0, b, 0, a, 0])) ∧
      cssDistance (abelianHX a b c d) (abelianHZ a b c d) ≤
        ((max (wt a + wt b) (wt c + wt d) : ℕ) : ℕ∞) ∧
      ∀ w : ℕ, wt a ≤ w → wt b ≤ w → wt c ≤ w → wt d ≤ w →
        cssDistance (abelianHX a b c d) (abelianHZ a b c d) ≤ ((2 * w : ℕ) : ℕ∞) := by
  classical
  have x₁ : abelianHZ a b c d *ᵥ blockVec ![d,c,0,0,0] = 0 := by
    rw [hz_blocks, block_mul]
    funext ⟨i,g⟩
    fin_cases i <;> simp [blockVec, Z, Fin.sum_univ_succ, mul_comm d c, binary_cancel]
  have x₂ : abelianHZ a b c d *ᵥ blockVec ![0,0,d,c,0] = 0 := by
    rw [hz_blocks, block_mul]
    funext ⟨i,g⟩
    fin_cases i <;> simp [blockVec, Z, Fin.sum_univ_succ, mul_comm d c, binary_cancel]
  have z₁ : abelianHX a b c d *ᵥ blockVec ![b,0,a,0,0] = 0 := by
    rw [hx_blocks, block_mul]
    funext ⟨i,g⟩
    fin_cases i <;> simp [blockVec, X, Fin.sum_univ_succ, mul_comm b a, binary_cancel]
  have z₂ : abelianHX a b c d *ᵥ blockVec ![0,b,0,a,0] = 0 := by
    rw [hx_blocks, block_mul]
    funext ⟨i,g⟩
    fin_cases i <;> simp [blockVec, X, Fin.sum_univ_succ, mul_comm b a, binary_cancel]
  have hl :
      IsXLogical (abelianHX a b c d) (abelianHZ a b c d) (blockVec ![d,c,0,0,0]) ∨
      IsXLogical (abelianHX a b c d) (abelianHZ a b c d) (blockVec ![0,0,d,c,0]) ∨
      IsZLogical (abelianHX a b c d) (abelianHZ a b c d) (blockVec ![b,0,a,0,0]) ∨
      IsZLogical (abelianHX a b c d) (abelianHZ a b c d) (blockVec ![0,b,0,a,0]) := by
    by_contra! hn
    have hx₁ : blockVec ![d,c,0,0,0] ∈ rowSpace (blocks (X a b c d)) := by
      rw [← hx_blocks]
      by_contra hh
      exact hn.1 ⟨x₁, hh⟩
    have hz₁ : blockVec ![b,0,a,0,0] ∈ rowSpace (blocks (Z a b c d)) := by
      rw [← hz_blocks]
      by_contra hh
      exact hn.2.2.1 ⟨z₁, hh⟩
    have hz₂ : blockVec ![0,b,0,a,0] ∈ rowSpace (blocks (Z a b c d)) := by
      rw [← hz_blocks]
      by_contra hh
      exact hn.2.2.2 ⟨z₂, hh⟩
    obtain ⟨u, hu⟩ := row_equations _ _ hx₁
    obtain ⟨s, hs⟩ := row_equations _ _ hz₁
    obtain ⟨t, ht⟩ := row_equations _ _ hz₂
    have d₁ : invGA a * u 0 = d := by simpa [X, Fin.sum_univ_two] using hu 0
    have c₁ : invGA a * u 1 = c := by simpa [X, Fin.sum_univ_two] using hu 1
    have a₁ : c * invGA (s 1) = invGA a := by
      have he : invGA c * s 1 = a := by simpa [Z, Fin.sum_univ_two] using hs 2
      simpa [invGA_invGA] using congrArg invGA he
    have a₂ : d * invGA (t 1) = invGA a := by
      have he : invGA d * t 1 = a := by simpa [Z, Fin.sum_univ_two] using ht 3
      simpa [invGA_invGA] using congrArg invGA he
    have ct : c * invGA (t 1) = 0 := by
      have he : invGA c * t 1 = 0 := by simpa [Z, Fin.sum_univ_two] using ht 2
      simpa [invGA_invGA] using congrArg invGA he
    have b₁ : c * invGA (s 0) = invGA b := by
      have he : invGA c * s 0 = b := by simpa [Z, Fin.sum_univ_two] using hs 0
      simpa [invGA_invGA] using congrArg invGA he
    have ha : invGA a = 0 := calc
      invGA a = d * invGA (t 1) := a₂.symm
      _ = invGA a * u 0 * invGA (t 1) := by rw [d₁]
      _ = (c * invGA (t 1)) * (invGA (s 1) * u 0) := by rw [← a₁]; ring
      _ = 0 := by rw [ct, zero_mul]
    have hc : c = 0 := by rwa [ha, zero_mul, eq_comm] at c₁
    have hd : d = 0 := by rwa [ha, zero_mul, eq_comm] at d₁
    have hb : invGA b = 0 := by rwa [hc, zero_mul, eq_comm] at b₁
    have hzero (x : GA G) (hx : invGA x = 0) : x = 0 := by
      simpa [invGA_invGA] using congrArg invGA hx
    exact h ⟨hzero a ha, hzero b hb, hc, hd⟩
  have hdist : cssDistance (abelianHX a b c d) (abelianHZ a b c d) ≤
      ((max (wt a + wt b) (wt c + wt d) : ℕ) : ℕ∞) := by
    rcases hl with h₁ | h₂ | h₃ | h₄
    · refine (x_bound h₁).trans ?_
      exact_mod_cast (show hammingNorm (blockVec ![d,c,0,0,0]) ≤ _ by
        simp [block_weight, Fin.sum_univ_succ, wt, add_comm])
    · refine (x_bound h₂).trans ?_
      exact_mod_cast (show hammingNorm (blockVec ![0,0,d,c,0]) ≤ _ by
        simp [block_weight, Fin.sum_univ_succ, wt, add_comm])
    · refine (z_bound h₃).trans ?_
      exact_mod_cast (show hammingNorm (blockVec ![b,0,a,0,0]) ≤ _ by
        simp [block_weight, Fin.sum_univ_succ, wt, add_comm])
    · refine (z_bound h₄).trans ?_
      exact_mod_cast (show hammingNorm (blockVec ![0,b,0,a,0]) ≤ _ by
        simp [block_weight, Fin.sum_univ_succ, wt, add_comm])

  refine ⟨hl, hdist, fun w ha hb hc hd => hdist.trans ?_⟩
  exact_mod_cast (show max (wt a + wt b) (wt c + wt d) ≤ 2 * w by omega)
