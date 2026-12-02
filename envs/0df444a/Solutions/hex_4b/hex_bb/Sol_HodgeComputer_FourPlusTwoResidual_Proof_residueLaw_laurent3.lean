-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.residueLaw_laurent3
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:05:29.255139+00:00
-- url     : https://prove2.me/submissions/bbba6bd9-bbae-475f-9af3-c3ab1c48abce

import Definitions.hex_67.hex_86.Def_HodgeComputerFPT_ResidueLaw_Laurent3

set_option autoImplicit false

noncomputable section

open scoped BigOperators Matrix
open MvPolynomial HodgeComputer.CechDeRham FptCyclicHomotopy

namespace FptResidueLaw

universe u

section Laurent3Proof

private lemma exterior_ι_anticomm {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (x y : M) :
    ExteriorAlgebra.ι R x * ExteriorAlgebra.ι R y = -(ExteriorAlgebra.ι R y * ExteriorAlgebra.ι R x) := by
  have h := ExteriorAlgebra.ι_sq_zero (R := R) (x + y)
  rw [map_add, add_mul, mul_add, mul_add, ExteriorAlgebra.ι_sq_zero, ExteriorAlgebra.ι_sq_zero,
      zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma exterior_triple_eq_det_vol {K : Type u} [CommRing K] {A : Type u} [CommRing A]
    [Algebra K A] (b : Module.Basis (Fin 3) A (KaehlerDifferential K A))
    (j₀ j₁ j₂ : Fin 3) :
    ∃ c : A, ExteriorAlgebra.ι A (b j₀) * ExteriorAlgebra.ι A (b j₁) * ExteriorAlgebra.ι A (b j₂) =
      c • (vol3 b).1 := by
  have hsq : ∀ j : Fin 3, ExteriorAlgebra.ι A (b j) * ExteriorAlgebra.ι A (b j) = 0 := fun j =>
    ExteriorAlgebra.ι_sq_zero (b j)
  have hswap : ∀ i j : Fin 3,
      ExteriorAlgebra.ι A (b i) * ExteriorAlgebra.ι A (b j) =
        -(ExteriorAlgebra.ι A (b j) * ExteriorAlgebra.ι A (b i)) := fun i j =>
    exterior_ι_anticomm (b i) (b j)
  have h0 : b ⟨0, by decide⟩ = b 0 := rfl
  have h1 : b ⟨1, by decide⟩ = b 1 := rfl
  have h2 : b ⟨2, by decide⟩ = b 2 := rfl
  fin_cases j₀ <;> fin_cases j₁ <;> fin_cases j₂ <;> dsimp only <;> simp only [h0, h1, h2]
  · exact ⟨0, by rw [hsq 0, zero_mul, zero_smul]⟩
  · exact ⟨0, by rw [hsq 0, zero_mul, zero_smul]⟩
  · exact ⟨0, by rw [hsq 0, zero_mul, zero_smul]⟩
  · exact ⟨0, by rw [mul_assoc, hswap 1 0, mul_neg, ← mul_assoc, hsq 0, zero_mul, neg_zero, zero_smul]⟩
  · exact ⟨0, by rw [mul_assoc, hsq 1, mul_zero, zero_smul]⟩
  · exact ⟨1, by rw [one_smul]; rfl⟩
  · exact ⟨0, by rw [mul_assoc, hswap 2 0, mul_neg, ← mul_assoc, hsq 0, zero_mul, neg_zero, zero_smul]⟩
  · exact ⟨-1, by rw [mul_assoc, hswap 2 1, mul_neg, ← mul_assoc, neg_one_smul]; rfl⟩
  · exact ⟨0, by rw [mul_assoc, hsq 2, mul_zero, zero_smul]⟩
  · exact ⟨0, by rw [mul_assoc, hsq 0, mul_zero, zero_smul]⟩
  · exact ⟨0, by rw [mul_assoc, hswap 0 1, mul_neg, ← mul_assoc, hsq 1, zero_mul, neg_zero, zero_smul]⟩
  · exact ⟨-1, by rw [hswap 1 0, neg_mul, neg_one_smul]; rfl⟩
  · exact ⟨0, by rw [hsq 1, zero_mul, zero_smul]⟩
  · exact ⟨0, by rw [hsq 1, zero_mul, zero_smul]⟩
  · exact ⟨0, by rw [hsq 1, zero_mul, zero_smul]⟩
  · exact ⟨1, by rw [mul_assoc, hswap 2 0, mul_neg, ← mul_assoc, hswap 1 0, neg_mul, neg_neg, one_smul]; rfl⟩
  · exact ⟨0, by rw [mul_assoc, hswap 2 1, mul_neg, ← mul_assoc, hsq 1, zero_mul, neg_zero, zero_smul]⟩
  · exact ⟨0, by rw [mul_assoc, hsq 2, mul_zero, zero_smul]⟩
  · exact ⟨0, by rw [mul_assoc, hsq 0, mul_zero, zero_smul]⟩
  · exact ⟨1, by rw [hswap 2 0, neg_mul, mul_assoc, hswap 2 1, mul_neg, neg_neg, ← mul_assoc, one_smul]; rfl⟩
  · exact ⟨0, by rw [mul_assoc, hswap 0 2, mul_neg, ← mul_assoc, hsq 2, zero_mul, neg_zero, zero_smul]⟩
  · exact ⟨-1, by rw [hswap 2 1, neg_mul, mul_assoc, hswap 2 0, mul_neg, neg_neg, ← mul_assoc,
        hswap 1 0, neg_mul, neg_one_smul]; rfl⟩
  · exact ⟨0, by rw [mul_assoc, hsq 1, mul_zero, zero_smul]⟩
  · exact ⟨0, by rw [mul_assoc, hswap 1 2, mul_neg, ← mul_assoc, hsq 2, zero_mul, neg_zero, zero_smul]⟩
  · exact ⟨0, by rw [hsq 2, zero_mul, zero_smul]⟩
  · exact ⟨0, by rw [hsq 2, zero_mul, zero_smul]⟩
  · exact ⟨0, by rw [hsq 2, zero_mul, zero_smul]⟩

/-- Every 3-form over a ring with a rank-3 free Kähler module is a scalar multiple of `vol3 b`! -/
lemma deRhamModule_three_eq_smul_vol3 {K : Type u} [CommRing K] {A : Type u} [CommRing A]
    [Algebra K A] (b : Module.Basis (Fin 3) A (KaehlerDifferential K A))
    (ω : deRhamModule K A 3) :
    ω = topCoord3 b ω • vol3 b := by
  have hex : ∃ c : A, ω = c • vol3 b := by
    have hmem : ω.1 ∈ Submodule.span A (Set.range (ExteriorAlgebra.ιMulti A 3)) := by
      rw [ExteriorAlgebra.ιMulti_span_fixedDegree]; exact ω.2
    suffices h : ∀ x : DeRhamAlg K A, x ∈ Submodule.span A (Set.range (ExteriorAlgebra.ιMulti A 3)) →
        ∃ c : A, x = c • (vol3 b).1 by
      obtain ⟨c, hc⟩ := h ω.1 hmem
      exact ⟨c, Subtype.ext hc⟩
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨v, rfl⟩
      have hv : ∀ r : Fin 3, v r = ∑ j : Fin 3, b.coord j (v r) • b j := fun r => by
        simp [Module.Basis.coord_apply]
      have hι : ExteriorAlgebra.ιMulti A 3 v =
          ∑ j₀ : Fin 3, ∑ j₁ : Fin 3, ∑ j₂ : Fin 3,
            (b.coord j₀ (v 0) * b.coord j₁ (v 1) * b.coord j₂ (v 2)) •
              (ExteriorAlgebra.ι A (b j₀) * ExteriorAlgebra.ι A (b j₁) * ExteriorAlgebra.ι A (b j₂)) := by
        simp only [ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
          List.prod_nil, mul_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, ← mul_assoc]
        conv_lhs => rw [hv 0, hv 1, hv 2]
        simp only [map_sum, map_smul]
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j₀ _ => ?_
        conv_lhs => arg 1; rw [Finset.mul_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₂ _ => ?_
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
        congr 1; ring
      rw [hι]
      choose c hc using fun j₀ j₁ j₂ : Fin 3 => exterior_triple_eq_det_vol b j₀ j₁ j₂
      refine ⟨∑ j₀ : Fin 3, ∑ j₁ : Fin 3, ∑ j₂ : Fin 3,
          b.coord j₀ (v 0) * b.coord j₁ (v 1) * b.coord j₂ (v 2) * c j₀ j₁ j₂, ?_⟩
      simp_rw [Finset.sum_smul, mul_smul, ← hc]
    · exact ⟨0, by simp⟩
    · rintro x y _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
      exact ⟨c₁ + c₂, (add_smul c₁ c₂ _).symm⟩
    · rintro a x _ ⟨c, rfl⟩
      exact ⟨a * c, (mul_smul a c _).symm⟩
  obtain ⟨c, rfl⟩ := hex
  rw [map_smul, topCoord3_vol3, smul_eq_mul, mul_one]

/-- Every 4-form over a ring with a rank-3 free Kähler module vanishes identically! -/
lemma deRhamModule_four_subsingleton_of_basis3 {K : Type u} [CommRing K] {A : Type u} [CommRing A]
    [Algebra K A] (b : Module.Basis (Fin 3) A (KaehlerDifferential K A)) :
    Subsingleton (deRhamModule K A 4) := by
  have hzero : ∀ ω : deRhamModule K A 4, ω = 0 := by
    intro ω
    apply Subtype.ext
    have hmem : ω.1 ∈ Submodule.span A (Set.range (ExteriorAlgebra.ιMulti A 4)) := by
      rw [ExteriorAlgebra.ιMulti_span_fixedDegree]; exact ω.2
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨v, rfl⟩
      have hv : ∀ r : Fin 4, v r = ∑ j : Fin 3, b.coord j (v r) • b j := fun r => by
        simp [Module.Basis.coord_apply]
      have hι : ExteriorAlgebra.ιMulti A 4 v =
          ∑ j₀ : Fin 3, ∑ j₁ : Fin 3, ∑ j₂ : Fin 3, ∑ j₃ : Fin 3,
            (b.coord j₀ (v 0) * b.coord j₁ (v 1) * b.coord j₂ (v 2) * b.coord j₃ (v 3)) •
              (ExteriorAlgebra.ι A (b j₀) * ExteriorAlgebra.ι A (b j₁) *
                ExteriorAlgebra.ι A (b j₂) * ExteriorAlgebra.ι A (b j₃)) := by
        simp only [ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
          List.prod_nil, mul_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
          show (Fin.succ (2 : Fin 3) : Fin 4) = 3 from rfl, ← mul_assoc]
        conv_lhs => rw [hv 0, hv 1, hv 2, hv 3]
        simp only [map_sum, map_smul]
        rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j₀ _ => ?_
        conv_lhs => arg 1; arg 1; rw [Finset.mul_sum]
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        conv_lhs => arg 1; rw [Finset.mul_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j₂ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₃ _ => ?_
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
        congr 1; ring
      rw [hι]
      refine Finset.sum_eq_zero fun j₀ _ => Finset.sum_eq_zero fun j₁ _ =>
        Finset.sum_eq_zero fun j₂ _ => Finset.sum_eq_zero fun j₃ _ => ?_
      have h4 : ExteriorAlgebra.ι A (b j₀) * ExteriorAlgebra.ι A (b j₁) *
          ExteriorAlgebra.ι A (b j₂) * ExteriorAlgebra.ι A (b j₃) = 0 := by
        obtain ⟨c, hc⟩ := exterior_triple_eq_det_vol b j₀ j₁ j₂
        rw [hc, smul_mul_assoc]
        have hvol_mul : (vol3 b).1 * ExteriorAlgebra.ι A (b j₃) = 0 := by
          dsimp only [vol3]
          have hsq : ∀ j : Fin 3, ExteriorAlgebra.ι A (b j) * ExteriorAlgebra.ι A (b j) = 0 := fun j =>
            ExteriorAlgebra.ι_sq_zero (b j)
          have hswap : ∀ i j : Fin 3,
              ExteriorAlgebra.ι A (b i) * ExteriorAlgebra.ι A (b j) =
                -(ExteriorAlgebra.ι A (b j) * ExteriorAlgebra.ι A (b i)) := fun i j =>
            exterior_ι_anticomm (b i) (b j)
          have h0 : b ⟨0, by decide⟩ = b 0 := rfl
          have h1 : b ⟨1, by decide⟩ = b 1 := rfl
          have h2 : b ⟨2, by decide⟩ = b 2 := rfl
          fin_cases j₃ <;> dsimp only <;> simp only [h0, h1, h2]
          · calc ExteriorAlgebra.ι A (b 0) * ExteriorAlgebra.ι A (b 1) * ExteriorAlgebra.ι A (b 2) * ExteriorAlgebra.ι A (b 0)
                = ExteriorAlgebra.ι A (b 0) * ExteriorAlgebra.ι A (b 1) * (-(ExteriorAlgebra.ι A (b 0) * ExteriorAlgebra.ι A (b 2))) := by
                  rw [mul_assoc, hswap 2 0]
              _ = -(ExteriorAlgebra.ι A (b 0) * (ExteriorAlgebra.ι A (b 1) * ExteriorAlgebra.ι A (b 0)) * ExteriorAlgebra.ι A (b 2)) := by
                  simp only [mul_neg, mul_assoc]
              _ = -(ExteriorAlgebra.ι A (b 0) * (-(ExteriorAlgebra.ι A (b 0) * ExteriorAlgebra.ι A (b 1))) * ExteriorAlgebra.ι A (b 2)) := by
                  rw [hswap 1 0]
              _ = 0 := by simp only [mul_neg, neg_mul, neg_neg, ← mul_assoc, hsq 0, zero_mul]
          · calc ExteriorAlgebra.ι A (b 0) * ExteriorAlgebra.ι A (b 1) * ExteriorAlgebra.ι A (b 2) * ExteriorAlgebra.ι A (b 1)
                = ExteriorAlgebra.ι A (b 0) * ExteriorAlgebra.ι A (b 1) * (-(ExteriorAlgebra.ι A (b 1) * ExteriorAlgebra.ι A (b 2))) := by
                  rw [mul_assoc, hswap 2 1]
              _ = -(ExteriorAlgebra.ι A (b 0) * (ExteriorAlgebra.ι A (b 1) * ExteriorAlgebra.ι A (b 1)) * ExteriorAlgebra.ι A (b 2)) := by
                  simp only [mul_neg, mul_assoc]
              _ = 0 := by rw [hsq 1, mul_zero, zero_mul, neg_zero]
          · rw [mul_assoc, hsq 2, mul_zero]
        rw [hvol_mul, smul_zero]
      rw [h4, smul_zero]
    · rfl
    · intro x y _ _ hx hy; rw [hx, hy]; exact add_zero _
    · intro a x _ hx; rw [hx]; exact smul_zero a
  exact ⟨fun x y => (hzero x).trans (hzero y).symm⟩

/-- Coordinate partial derivative `∂_k : Laurent3 K →ₗ[K] Laurent3 K`. -/
def laurent3Pderiv (K : Type u) [Field K] (k : Fin 3) : Laurent3 K →ₗ[K] Laurent3 K where
  toFun f := (laurent3Basis K).coord k (KaehlerDifferential.D K (Laurent3 K) f)
  map_add' f g := by simp [map_add]
  map_smul' c f := by
    change (laurent3Basis K).coord k (KaehlerDifferential.D K (Laurent3 K) (c • f)) =
      c • (laurent3Basis K).coord k (KaehlerDifferential.D K (Laurent3 K) f)
    rw [show KaehlerDifferential.D K (Laurent3 K) (c • f) =
        c • KaehlerDifferential.D K (Laurent3 K) f from
      LinearMap.map_smul (KaehlerDifferential.D K (Laurent3 K)).toLinearMap c f]
    exact ((laurent3Basis K).coord k).map_smul_of_tower c _

lemma laurent3Pderiv_mul (K : Type u) [Field K] (k : Fin 3) (f g : Laurent3 K) :
    laurent3Pderiv K k (f * g) = f * laurent3Pderiv K k g + g * laurent3Pderiv K k f := by
  simp only [laurent3Pderiv, LinearMap.coe_mk, AddHom.coe_mk, Derivation.leibniz, map_add,
    map_smul, smul_eq_mul]

lemma laurent3Pderiv_one (K : Type u) [Field K] (k : Fin 3) :
    laurent3Pderiv K k 1 = 0 := by
  simp [laurent3Pderiv]

lemma laurent3Pderiv_T (K : Type u) [Field K] (k j : Fin 3) :
    laurent3Pderiv K k (laurent3T K j) = if j = k then 1 else 0 := by
  change (laurent3Basis K).coord k (KaehlerDifferential.D K (Laurent3 K) (laurent3T K j)) = _
  rw [← laurent3Basis_apply, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

lemma laurent3Pderiv_TInv (K : Type u) [Field K] (k j : Fin 3) :
    laurent3Pderiv K k (laurent3TInv K j) =
      if j = k then -(laurent3TInv K k ^ 2) else 0 := by
  have h0 : laurent3Pderiv K k (laurent3T K j * laurent3TInv K j) = 0 := by
    rw [laurent3T_mul_inv, laurent3Pderiv_one]
  rw [laurent3Pderiv_mul, laurent3Pderiv_T] at h0
  have h1 := congrArg (laurent3TInv K j * ·) h0
  rw [mul_zero, mul_add, ← mul_assoc, mul_comm (laurent3TInv K j) (laurent3T K j),
      laurent3T_mul_inv, one_mul] at h1
  split_ifs at h1 ⊢ with hjk
  · subst hjk
    rw [mul_one] at h1
    rw [sq]; exact eq_neg_of_add_eq_zero_left h1
  · rw [mul_zero, mul_zero, add_zero] at h1; exact h1

lemma laurent3Pderiv_single (K : Type u) [Field K] (k : Fin 3) (e : Fin 3 → ℤ) (c : K) :
    laurent3Pderiv K k (AddMonoidAlgebra.single e c) =
      AddMonoidAlgebra.single (e - Pi.single k 1) ((e k : K) * c) := by
  have hzpow : ∀ (j : Fin 3) (n : ℤ),
      laurent3Pderiv K k (AddMonoidAlgebra.single (Pi.single j n) 1) =
        if j = k then AddMonoidAlgebra.single (Pi.single k (n - 1)) (n : K) else 0 := fun j n => by
    have hnat : ∀ m : ℕ,
        laurent3Pderiv K k (AddMonoidAlgebra.single (Pi.single j (m : ℤ)) 1) =
          if j = k then AddMonoidAlgebra.single (Pi.single k ((m : ℤ) - 1)) (m : K) else 0 := fun m => by
      induction m with
      | zero =>
        simp only [Nat.cast_zero, Pi.single_zero, AddMonoidAlgebra.single_zero, ite_self]
        rw [show AddMonoidAlgebra.single (0 : Fin 3 → ℤ) (1 : K) = 1 from AddMonoidAlgebra.one_def.symm,
            laurent3Pderiv_one]
      | succ m ih =>
        have hstep : AddMonoidAlgebra.single (Pi.single j ((m + 1 : ℕ) : ℤ)) (1 : K) =
            AddMonoidAlgebra.single (Pi.single j (m : ℤ)) 1 * laurent3T K j := by
          rw [laurent3T, AddMonoidAlgebra.single_mul_single, mul_one]
          congr 1; funext r; by_cases hr : r = j
          · subst hr; simp [Pi.single_eq_same]
          · simp [Pi.single_eq_of_ne hr]
        rw [hstep, laurent3Pderiv_mul, ih, laurent3Pderiv_T]
        split_ifs with hjk
        · subst hjk
          rw [mul_one, laurent3T, AddMonoidAlgebra.single_mul_single, one_mul]
          have hadd : (Pi.single j (1 : ℤ) : Fin 3 → ℤ) + Pi.single j ((m : ℤ) - 1) = Pi.single j (m : ℤ) := by
            funext r; by_cases hr : r = j <;> simp [hr]
          have hsub : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
          rw [hadd, hsub, ← AddMonoidAlgebra.single_add, Nat.cast_add, Nat.cast_one, add_comm]
        · simp
    cases n with
    | ofNat m => simpa [Int.ofNat_eq_natCast] using hnat m
    | negSucc m =>
      have hneg : AddMonoidAlgebra.single (Pi.single j (Int.negSucc m) : Fin 3 → ℤ) (1 : K) *
          AddMonoidAlgebra.single (Pi.single j ((m + 1 : ℕ) : ℤ) : Fin 3 → ℤ) (1 : K) = 1 := by
        rw [AddMonoidAlgebra.single_mul_single, mul_one]
        have h0 : (Pi.single j (Int.negSucc m) : Fin 3 → ℤ) + Pi.single j ((m + 1 : ℕ) : ℤ) = 0 := by
          funext r; by_cases hr : r = j
          · subst hr; simp [Pi.single_eq_same, Int.negSucc_eq]
          · simp [Pi.single_eq_of_ne hr]
        rw [h0]; exact AddMonoidAlgebra.one_def.symm
      have h0 := congrArg (laurent3Pderiv K k) hneg
      rw [laurent3Pderiv_one, laurent3Pderiv_mul, hnat (m + 1)] at h0
      have h1 := congrArg (AddMonoidAlgebra.single (Pi.single j (Int.negSucc m) : Fin 3 → ℤ) (1 : K) * ·) h0
      rw [mul_zero, mul_add, ← mul_assoc, ← mul_assoc, hneg, one_mul] at h1
      split_ifs at h1 ⊢ with hjk
      · subst hjk
        rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, mul_one, one_mul] at h1
        have hsum : ((Pi.single j (Int.negSucc m) : Fin 3 → ℤ) +
            (Pi.single j (Int.negSucc m) : Fin 3 → ℤ)) + Pi.single j (((m + 1 : ℕ) : ℤ) - 1) =
            Pi.single j (Int.negSucc m - 1) := by
          funext r; by_cases hr : r = j
          · subst hr; simp [Pi.single_eq_same, Int.negSucc_eq]; ring
          · simp [Pi.single_eq_of_ne hr]
        rw [hsum] at h1
        have heq := eq_neg_of_add_eq_zero_right h1
        rw [heq, ← AddMonoidAlgebra.single_neg]
        congr 1; simp [Int.negSucc_eq]
      · simp only [mul_zero, zero_add] at h1; exact h1
  have hdecomp : AddMonoidAlgebra.single e c =
      c • (AddMonoidAlgebra.single (Pi.single 0 (e 0)) 1 *
        AddMonoidAlgebra.single (Pi.single 1 (e 1)) 1 *
        AddMonoidAlgebra.single (Pi.single 2 (e 2)) 1) := by
    rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, mul_one, mul_one,
        AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    congr 1; funext j; fin_cases j <;> simp
  rw [hdecomp, map_smul, laurent3Pderiv_mul, laurent3Pderiv_mul, hzpow, hzpow, hzpow]
  have hk0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
  have hk1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
  have hk2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
  fin_cases k <;> dsimp only <;> simp only [hk0, hk1, hk2]
  · simp only [↓reduceIte, Fin.isValue, Fin.reduceEq, mul_zero, zero_add,
      AddMonoidAlgebra.single_mul_single, mul_one, one_mul, AddMonoidAlgebra.smul_single, smul_eq_mul]
    congr 1
    · funext j; fin_cases j <;> simp
    · ring
  · simp only [↓reduceIte, Fin.isValue, Fin.reduceEq, mul_zero, zero_add, add_zero,
      AddMonoidAlgebra.single_mul_single, mul_one, one_mul, AddMonoidAlgebra.smul_single, smul_eq_mul]
    congr 1
    · funext j; fin_cases j <;> simp
    · ring
  · simp only [↓reduceIte, Fin.isValue, Fin.reduceEq, mul_zero, add_zero,
      AddMonoidAlgebra.single_mul_single, mul_one, one_mul, AddMonoidAlgebra.smul_single, smul_eq_mul]
    congr 1
    · funext j; fin_cases j <;> simp
    · ring

/-- Every coordinate partial derivative on `Laurent3 K` has `(-1, -1, -1)`-coefficient equal to `0`! -/
lemma laurent3Pderiv_coeff_neg_one (K : Type u) [Field K] (k : Fin 3) (f : Laurent3 K) :
    (laurent3Pderiv K k f).coeff (fun _ => -1) = 0 := by
  conv_lhs => rw [laurent3_as_sum f]
  rw [map_sum, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [laurent3Pderiv_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with heq
  · have hk : e k = 0 := by
      have h := congrFun heq k
      simp only [Pi.sub_apply, Pi.single_eq_same] at h
      omega
    simp [hk]
  · rfl

/-- Exactness of `laurent3Residue`: it vanishes identically on all exact 3-forms `d(Ω²)`! -/
theorem laurent3Residue_diff_eq_zero (K : Type u) [Field K] (η : deRhamModule K (Laurent3 K) 2) :
    laurent3Residue K (deRhamDiff K (Laurent3 K) 2 η) = 0 := by
  let L := Laurent3 K
  let b := laurent3Basis K
  have hbase_mem : ∀ i j : Fin 3,
      ExteriorAlgebra.ι L (b i) * ExteriorAlgebra.ι L (b j) ∈ ⋀[L]^2 (KaehlerDifferential K L) := by
    intro i j
    have h := SetLike.mem_coe.mp (ExteriorAlgebra.ιMulti_range L 2 ⟨![b i, b j], rfl⟩)
    simpa only [ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
      List.prod_nil, mul_one, Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] using h
  have hterm : ∀ (f : L) (i j : Fin 3),
      laurent3Residue K (deRhamDiff K L 2 (f • ⟨ExteriorAlgebra.ι L (b i) * ExteriorAlgebra.ι L (b j),
        hbase_mem i j⟩)) = 0 := fun f i j => by
    have hdiff_coe : (deRhamDiff K L 2 (f • ⟨ExteriorAlgebra.ι L (b i) * ExteriorAlgebra.ι L (b j),
          hbase_mem i j⟩)).1 =
        ExteriorAlgebra.ι L (KaehlerDifferential.D K L f) * ExteriorAlgebra.ι L (b i) * ExteriorAlgebra.ι L (b j) := by
      rw [deRhamDiff_coe]
      change deRhamTotalDiff K L (algebraMap L (DeRhamAlg K L) f *
          (ExteriorAlgebra.ι L (b i) * ExteriorAlgebra.ι L (b j))) = _
      rw [deRhamTotalDiff_mul, deRhamTotalDiff_algebraMap, deRhamTotalDiff_mul,
          laurent3Basis_apply, laurent3Basis_apply, deRhamTotalDiff_ι_D, deRhamTotalDiff_ι_D,
          zero_mul, mul_zero, add_zero, mul_zero, add_zero, mul_assoc]
    have hres_eq : topCoord3 b (deRhamDiff K L 2 (f • ⟨ExteriorAlgebra.ι L (b i) * ExteriorAlgebra.ι L (b j),
          hbase_mem i j⟩)) =
        Matrix.det (Matrix.of fun r c : Fin 3 =>
          b.coord c (![KaehlerDifferential.D K L f, b i, b j] r)) := by
      have hmem3 : ExteriorAlgebra.ι L (KaehlerDifferential.D K L f) *
          ExteriorAlgebra.ι L (b i) * ExteriorAlgebra.ι L (b j) ∈ ⋀[L]^3 (KaehlerDifferential K L) := by
        rw [← hdiff_coe]; exact (deRhamDiff K L 2 _).2
      have hsub : deRhamDiff K L 2 (f • ⟨ExteriorAlgebra.ι L (b i) * ExteriorAlgebra.ι L (b j),
          hbase_mem i j⟩) = ⟨_, hmem3⟩ := Subtype.ext hdiff_coe
      rw [hsub, topCoord3_triple]
    rw [laurent3Residue_apply, hres_eq, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
    have h0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
    have h1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
    have h2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
    have hp : ∀ r : Fin 3, (b.repr (KaehlerDifferential.D K L f) r).coeff (fun _ => -1) = 0 :=
      fun r => laurent3Pderiv_coeff_neg_one K r f
    fin_cases i <;> fin_cases j <;> dsimp only <;>
      simp only [h0, h1, h2, ↓reduceIte, Fin.isValue, Fin.reduceEq,
        mul_zero, mul_one, sub_zero, add_zero, zero_sub, zero_add,
        AddMonoidAlgebra.coeff_zero, AddMonoidAlgebra.coeff_neg, Finsupp.zero_apply,
        Finsupp.neg_apply, hp, neg_zero]
  have hstep : ∀ (x : DeRhamAlg K L) (hx : x ∈ Submodule.span L (Set.range (ExteriorAlgebra.ιMulti L 2))),
      ∀ (a : L) (hax : a • x ∈ ⋀[L]^2 (KaehlerDifferential K L)),
        laurent3Residue K (deRhamDiff K L 2 ⟨a • x, hax⟩) = 0 := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨v, rfl⟩ a hax
      have hv : ∀ r : Fin 2, v r = ∑ j : Fin 3, b.coord j (v r) • b j := fun r => by
        simp [Module.Basis.coord_apply]
      have hι : a • ExteriorAlgebra.ιMulti L 2 v =
          ∑ i : Fin 3, ∑ j : Fin 3,
            (a * b.coord i (v 0) * b.coord j (v 1)) • (ExteriorAlgebra.ι L (b i) * ExteriorAlgebra.ι L (b j)) := by
        simp only [ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
          List.prod_nil, mul_one, Fin.succ_zero_eq_one]
        conv_lhs => rw [hv 0, hv 1]
        simp only [map_sum, map_smul]
        rw [Finset.sum_mul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
      have hsum_eq : (⟨a • ExteriorAlgebra.ιMulti L 2 v, hax⟩ : deRhamModule K L 2) =
          ∑ i : Fin 3, ∑ j : Fin 3,
            (a * b.coord i (v 0) * b.coord j (v 1)) •
              (⟨ExteriorAlgebra.ι L (b i) * ExteriorAlgebra.ι L (b j), hbase_mem i j⟩ : deRhamModule K L 2) := by
        apply Subtype.ext; simpa [Submodule.coe_sum] using hι
      rw [hsum_eq, map_sum, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_sum, map_sum]
      exact Finset.sum_eq_zero fun j _ => hterm _ i j
    · intro a hax
      have h0 : (⟨a • (0 : DeRhamAlg K L), hax⟩ : deRhamModule K L 2) = 0 := Subtype.ext (smul_zero a)
      rw [h0, map_zero, map_zero]
    · intro u w hu hw h1 h2 a hax
      have hu2 : a • u ∈ ⋀[L]^2 (KaehlerDifferential K L) :=
        Submodule.smul_mem _ a (by rwa [← ExteriorAlgebra.ιMulti_span_fixedDegree])
      have hw2 : a • w ∈ ⋀[L]^2 (KaehlerDifferential K L) :=
        Submodule.smul_mem _ a (by rwa [← ExteriorAlgebra.ιMulti_span_fixedDegree])
      have hadd : (⟨a • (u + w), hax⟩ : deRhamModule K L 2) = ⟨a • u, hu2⟩ + ⟨a • w, hw2⟩ :=
        Subtype.ext (smul_add a u w)
      rw [hadd, map_add, map_add, h1 a hu2, h2 a hw2, add_zero]
    · intro r u hu h1 a hax
      have hmul : (⟨a • (r • u), hax⟩ : deRhamModule K L 2) =
          ⟨(a * r) • u, by rw [mul_smul]; exact hax⟩ := Subtype.ext (smul_smul a r u)
      rw [hmul]
      exact h1 (a * r) _
  have hmem : η.1 ∈ Submodule.span L (Set.range (ExteriorAlgebra.ιMulti L 2)) := by
    rw [ExteriorAlgebra.ιMulti_span_fixedDegree]; exact η.2
  have h1 : (⟨(1 : L) • η.1, by simp [η.2]⟩ : deRhamModule K L 2) = η := Subtype.ext (one_smul L η.1)
  rw [← h1]
  exact hstep η.1 hmem 1 _

end Laurent3Proof

end FptResidueLaw

end

universe u

theorem solution : FptResidueLaw.Laurent3TheoremsProp.{u} where
  deRhamModule_three_eq_smul_vol3 := @FptResidueLaw.deRhamModule_three_eq_smul_vol3.{u}
  deRhamModule_four_subsingleton_of_basis3 := @FptResidueLaw.deRhamModule_four_subsingleton_of_basis3.{u}
  laurent3Residue_diff_eq_zero := @FptResidueLaw.laurent3Residue_diff_eq_zero.{u}
