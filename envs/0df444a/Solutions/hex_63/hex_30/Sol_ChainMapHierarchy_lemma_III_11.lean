-- Prove2me | solution 1 for ChainMapHierarchy.lemma_III_11
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T06:59:39.009425+00:00
-- url     : https://prove2.me/submissions/ffa6b49e-b470-4945-94c1-dc9caaf9e91c

import Mathlib
import Definitions.hex_2e.hex_9b.Def_ChainMapHierarchy_ChainMapComplex

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

open ChainMapHierarchy
open ChainMapHierarchy.BasedComplex

namespace P2M_6330aa73

/-- Every square matrix over a field has a generalized inverse `S` with `A S A = A`. -/
lemma exists_genInv {n : Type} [Fintype n] [DecidableEq n] {K : Type} [Field K]
    (A : Matrix n n K) : ∃ S : Matrix n n K, A * S * A = A := by
  set a := Matrix.toLin' A with ha
  obtain ⟨ℓ, hℓ⟩ :=
    (LinearMap.range a).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  obtain ⟨r, hr⟩ :=
    a.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict a)
  refine ⟨LinearMap.toMatrix' (r ∘ₗ ℓ), ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix', ← ha]
  apply LinearMap.ext
  intro v
  simp only [LinearMap.comp_apply]
  have h1 : ℓ (a v) = a.rangeRestrict v := by
    have := LinearMap.congr_fun hℓ (a.rangeRestrict v)
    simpa using this
  have h2 : a.rangeRestrict (r (a.rangeRestrict v)) = a.rangeRestrict v :=
    LinearMap.congr_fun hr _
  rw [h1]
  have := congrArg Subtype.val h2
  simpa using this

/-- Ungraded core: if `A² = 0`, `B F = F A` and `F` maps `ker A` into `im B`, then
`F = B Q + Q A` for some `Q`. -/
lemma main_matrix {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {K : Type} [Field K]
    (A : Matrix n n K) (B : Matrix m m K) (F : Matrix m n K)
    (hA : A * A = 0) (hBF : B * F = F * A)
    (h : ∀ v : n → K, A *ᵥ v = 0 → ∃ w : m → K, B *ᵥ w = F *ᵥ v) :
    ∃ Q : Matrix m n K, B * Q + Q * A = F := by
  obtain ⟨S, hS⟩ := exists_genInv A
  set E : Matrix n n K := 1 - A * S - S * A with hE
  have hAE : A * E = 0 := by
    rw [hE, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hA,
      Matrix.zero_mul, ← Matrix.mul_assoc, hS]
    abel
  have hEA : E * A = 0 := by
    rw [hE, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, hS, Matrix.mul_assoc S, hA,
      Matrix.mul_zero]
    abel
  have hcol : ∀ j : n, A *ᵥ (fun i => E i j) = 0 := by
    intro j; ext k
    have := congr_fun (congr_fun hAE k) j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  choose w hw using fun j => h (fun i => E i j) (hcol j)
  let T : Matrix m n K := Matrix.of fun k j => w j k
  have hBT : B * T = F * E := by
    ext k j
    have := congr_fun (hw j) k
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, T] using this
  refine ⟨F * S + T - T * A * S, ?_⟩
  have key : B * (F * S + T - T * A * S) + (F * S + T - T * A * S) * A
      = (B * F) * S + B * T - (B * T) * A * S + (F * S * A + T * A - T * (A * S * A)) := by
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc]
  rw [key, hBF, hBT, hS]
  have hFEAS : F * E * A * S = 0 := by
    rw [Matrix.mul_assoc F E A, hEA, Matrix.mul_zero, Matrix.zero_mul]
  rw [hFEAS]
  have : F * A * S + F * E - 0 + (F * S * A + T * A - T * A)
      = F * (A * S + E + S * A) := by
    simp only [Matrix.mul_add, Matrix.mul_assoc]
    abel
  rw [this, hE]
  have : A * S + (1 - A * S - S * A) + S * A = (1 : Matrix n n K) := by abel
  rw [this, Matrix.mul_one]

/-- The boundary of the internal hom, read as maps: `∂f = ∂_Y ∘ f + f ∘ ∂_X`. -/
lemma toMap_bd (X Y : F2Complex) (Q : (ihom X Y).ι → ZMod 2) :
    toMap ((ihom X Y).bd *ᵥ Q) = Y.bd * toMap Q + toMap Q * X.bd := by
  ext y x
  show ∑ p : X.ι × Y.ι, homBd X Y (elemMap X Y p) y x * Q p
    = ∑ j, Y.bd y j * Q (x, j) + ∑ j, Q (j, y) * X.bd j x
  simp only [homBd, elemMap, Matrix.add_apply, Matrix.mul_apply, add_mul, Finset.sum_add_distrib]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [ite_and, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', mul_comm]

/-- `toMap` with the column index written as `C.ι` (definitionally `C.dual.ι`). -/
def toMat (C D : F2Complex) (f : (chainMapComplex C D).ι → ZMod 2) : Matrix D.ι C.ι (ZMod 2) :=
  fun y x => f (x, y)

lemma toMat_bd (C D : F2Complex) (Q : (chainMapComplex C D).ι → ZMod 2) :
    toMat C D ((chainMapComplex C D).bd *ᵥ Q) = D.bd * toMat C D Q + toMat C D Q * C.bdᵀ :=
  toMap_bd C.dual D Q

lemma applyMap_eq (C D : F2Complex) (f : (chainMapComplex C D).ι → ZMod 2) (c : C.ι → ZMod 2) :
    applyMap f c = toMat C D f *ᵥ c := rfl

lemma mem_degSubmodule' {R : Type} [CommRing R] (C : BasedComplex R) (j : ℤ) (v : C.ι → R) :
    v ∈ C.degSubmodule j ↔ ∀ x, C.deg x ≠ j → v x = 0 := Iff.rfl

/-- A degree-`0` map `C^• → D_•` sends `i`-cochains to `(-i)`-chains. -/
lemma applyMap_mem_deg (C D : F2Complex) (f : (chainMapComplex C D).ι → ZMod 2)
    (hf : f ∈ (chainMapComplex C D).degSubmodule 0) (i : ℤ) (c : C.ι → ZMod 2)
    (hc : c ∈ C.degSubmodule i) : applyMap f c ∈ D.degSubmodule (-i) := by
  rw [mem_degSubmodule'] at hf hc ⊢
  intro y hy
  show ∑ x, f (x, y) * c x = 0
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : C.deg x = i
  · have : f (x, y) = 0 := hf (x, y) (by
      show D.deg y - -C.deg x ≠ 0
      omega)
    simp [this]
  · simp [hc x hx]

/-- Null-homotopic maps send cocycles to boundaries. -/
lemma fwd (C D : F2Complex) (f : (chainMapComplex C D).ι → ZMod 2)
    (hf : f ∈ (chainMapComplex C D).boundaries 0) :
    ∀ i : ℤ, ∀ c ∈ C.cocycles i, applyMap f c ∈ D.boundaries (-i) := by
  intro i c hc
  obtain ⟨hf0, hf1⟩ := Submodule.mem_inf.mp hf
  obtain ⟨Q, hQ⟩ := LinearMap.mem_range.mp hf1
  obtain ⟨hc0, hc1⟩ := Submodule.mem_inf.mp hc
  refine Submodule.mem_inf.mpr ⟨applyMap_mem_deg C D f hf0 i c hc0, ?_⟩
  refine LinearMap.mem_range.mpr ⟨toMat C D Q *ᵥ c, ?_⟩
  have hQ' : toMat C D f = D.bd * toMat C D Q + toMat C D Q * C.bdᵀ := by
    rw [← hQ]; exact toMat_bd C D Q
  have hc1' : C.bdᵀ *ᵥ c = 0 := LinearMap.mem_ker.mp hc1
  show D.bd *ᵥ (toMat C D Q *ᵥ c) = toMat C D f *ᵥ c
  rw [hQ', Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hc1',
    Matrix.mulVec_zero, add_zero]

/-- A degree-`0` chain map inducing zero on (co)homology is null-homotopic. -/
lemma back (C D : F2Complex) (hC : C.IsChainComplex) (f : (chainMapComplex C D).ι → ZMod 2)
    (hf : f ∈ (chainMapComplex C D).cycles 0)
    (h : ∀ i : ℤ, ∀ c ∈ C.cocycles i, applyMap f c ∈ D.boundaries (-i)) :
    f ∈ (chainMapComplex C D).boundaries 0 := by
  obtain ⟨hf0, hf1⟩ := Submodule.mem_inf.mp hf
  refine Submodule.mem_inf.mpr ⟨hf0, ?_⟩
  have hcyc : D.bd * toMat C D f + toMat C D f * C.bdᵀ = 0 := by
    have h0 : (chainMapComplex C D).bd *ᵥ f = 0 := LinearMap.mem_ker.mp hf1
    rw [← toMat_bd, h0]
    rfl
  have hBF : D.bd * toMat C D f = toMat C D f * C.bdᵀ := by
    ext y x
    have := congr_fun (congr_fun hcyc y) x
    simp only [Matrix.add_apply, Matrix.zero_apply] at this
    apply sub_eq_zero.mp
    rw [sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
    exact this
  have hA : C.bdᵀ * C.bdᵀ = 0 := by
    rw [← Matrix.transpose_mul, hC.2, Matrix.transpose_zero]
  have hung : ∀ v : C.ι → ZMod 2, C.bdᵀ *ᵥ v = 0 → ∃ w, D.bd *ᵥ w = toMat C D f *ᵥ v := by
    intro v hv
    let s : Finset ℤ := Finset.univ.image C.deg
    let vi : ℤ → C.ι → ZMod 2 := fun i x => if C.deg x = i then v x else 0
    have hsum : v = ∑ i ∈ s, vi i := by
      funext x
      rw [Finset.sum_apply]
      simp only [vi]
      rw [Finset.sum_ite_eq]
      simp [s]
    have hmem : ∀ i, vi i ∈ C.cocycles i := by
      intro i
      refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
      · rw [mem_degSubmodule']
        intro x hx
        simp [vi, hx]
      · refine LinearMap.mem_ker.mpr ?_
        show C.bdᵀ *ᵥ vi i = 0
        funext y
        have hy := congr_fun hv y
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hy ⊢
        by_cases hdy : C.deg y - 1 = i
        · rw [← hy]
          apply Finset.sum_congr rfl
          intro x _
          by_cases hb : C.bd x y = 0
          · simp [hb]
          · have := hC.1 x y hb
            have hx : C.deg x = i := by omega
            simp [vi, hx]
        · apply Finset.sum_eq_zero
          intro x _
          by_cases hb : C.bd x y = 0
          · simp [hb]
          · have := hC.1 x y hb
            have hx : C.deg x ≠ i := by omega
            simp [vi, hx]
    have hr : toMat C D f *ᵥ v ∈ LinearMap.range D.bdMap := by
      rw [hsum, Matrix.mulVec_sum]
      exact Submodule.sum_mem _ fun i _ => (Submodule.mem_inf.mp (h i (vi i) (hmem i))).2
    obtain ⟨w, hw⟩ := LinearMap.mem_range.mp hr
    exact ⟨w, hw⟩
  obtain ⟨Q, hQ⟩ := main_matrix C.bdᵀ D.bd (toMat C D f) hA hBF hung
  refine LinearMap.mem_range.mpr ⟨fun p => Q p.2 p.1, ?_⟩
  have h2 : toMat C D ((chainMapComplex C D).bd *ᵥ (fun p => Q p.2 p.1)) = toMat C D f := by
    rw [toMat_bd]
    exact hQ
  funext p
  exact congr_fun (congr_fun h2 p.2) p.1

end P2M_6330aa73

open P2M_6330aa73 in
theorem solution (C D : F2Complex) (hC : C.IsChainComplex) (hD : D.IsChainComplex)
    (φ ψ : (chainMapComplex C D).ι → ZMod 2)
    (hφ : φ ∈ (chainMapComplex C D).cycles 0) (hψ : ψ ∈ (chainMapComplex C D).cycles 0) :
    (φ - ψ ∈ (chainMapComplex C D).boundaries 0 ↔
      ∀ i : ℤ, ∀ c ∈ C.cocycles i, applyMap φ c - applyMap ψ c ∈ D.boundaries (-i)) ∧
    ((∀ i : ℤ, ∀ c ∈ C.cocycles i, applyMap φ c ∈ D.boundaries (-i)) →
      φ ∈ (chainMapComplex C D).boundaries 0) := by
  have hsub : ∀ c : C.ι → ZMod 2, applyMap φ c - applyMap ψ c = applyMap (φ - ψ) c := by
    intro c
    rw [applyMap_eq, applyMap_eq, applyMap_eq]
    have : toMat C D (φ - ψ) = toMat C D φ - toMat C D ψ := rfl
    rw [this, Matrix.sub_mulVec]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => back C D hC φ hφ h⟩
  · intro i c hc
    rw [hsub]
    exact fwd C D (φ - ψ) h i c hc
  · apply back C D hC (φ - ψ) (sub_mem hφ hψ)
    intro i c hc
    rw [← hsub]
    exact h i c hc
