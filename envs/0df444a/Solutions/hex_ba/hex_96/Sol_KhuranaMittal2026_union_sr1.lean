-- Prove2me | solution 1 for KhuranaMittal2026.union_sr1
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T00:05:28.664617+00:00
-- url     : https://prove2.me/submissions/10ed7d0a-47c1-494f-8477-4e121cb265d7

import Definitions.hex_45.hex_6b.Def_KhuranaMittal2026_Defs
set_option autoImplicit false

set_option autoImplicit false

namespace KhuranaMittal2026

theorem xi_of_unitCentral (R : Type*) [Ring R] (hu : UnitCentral R) (hs : StableRangeOne R) :
    IsXiRing R := by
  intro x
  obtain ⟨c, hc⟩ := hs (1 - x) (x ^ 2) ⟨1 + x, 1, by noncomm_ring⟩
  refine ⟨c, fun y => ?_⟩
  have h := hu _ hc y
  have e : x ^ 2 * c - x = (1 - x + x ^ 2 * c) - 1 := by abel
  rw [e, sub_mul, mul_sub, h, one_mul, mul_one]

theorem sr1_of_surjective {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) (hs : StableRangeOne R) : StableRangeOne S := by
  intro a b ⟨r, s, h⟩
  obtain ⟨a', rfl⟩ := hf a
  obtain ⟨b', rfl⟩ := hf b
  obtain ⟨r', rfl⟩ := hf r
  obtain ⟨s', rfl⟩ := hf s
  obtain ⟨c, hc⟩ := hs a' (1 - a' * r') ⟨r', 1, by noncomm_ring⟩
  refine ⟨f (s' * c), ?_⟩
  have e : f (a' + (1 - a' * r') * c) = f a' + f b' * f (s' * c) := by
    have h1 : 1 - f a' * f r' = f b' * f s' := by rw [← h]; abel
    simp only [map_add, map_mul, map_sub, map_one, h1, mul_assoc]
  rw [← e]
  exact hc.map f

theorem units_lift {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) (hs : StableRangeOne R)
    (x : R) (hx : IsUnit (f x)) : ∃ u : R, IsUnit u ∧ f u = f x := by
  obtain ⟨v, hv⟩ := hx
  obtain ⟨y, hy⟩ := hf (↑v⁻¹ : S)
  have hxy : f x * f y = 1 := by rw [hy, ← hv, Units.mul_inv]
  obtain ⟨c, hc⟩ := hs x (1 - x * y) ⟨y, 1, by noncomm_ring⟩
  refine ⟨_, hc, ?_⟩
  simp only [map_add, map_mul, map_sub, map_one, hxy, sub_self, zero_mul, add_zero]

theorem unitCentral_of_surjective {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) (hs : StableRangeOne R) (hu : UnitCentral R) :
    UnitCentral S := by
  intro u hu' z
  obtain ⟨x, rfl⟩ := hf u
  obtain ⟨w, hw, hwx⟩ := units_lift f hf hs x hu'
  obtain ⟨z', rfl⟩ := hf z
  rw [← hwx, ← map_mul, ← map_mul, hu w hw z']


theorem comm_of_factor (S : Type*) [Ring S] (hu : UnitCentral S) (hs : StableRangeOne S)
    (hF : HersteinFactor S) (x z : S) : x * z = z * x := by
  rcases hF with ⟨_, hdiv⟩ | ⟨P, hPc, hP⟩
  · by_cases hx : x = 0
    · simp [hx]
    · exact hu x (hdiv x hx) z
  · by_cases hxP : x ∈ P
    · exact hPc x hxP z
    · rcases hP with hP | ⟨_, _, hinv⟩
      · exact absurd (hP ▸ TwoSidedIdeal.mem_top (x := x)) hxP
      · obtain ⟨y, hy, _⟩ := hinv x hxP
        obtain ⟨c, hc⟩ := hs x (1 - x * y) ⟨y, 1, by noncomm_ring⟩
        have hmem : (x * y - 1) * c ∈ P := P.mul_mem_right _ _ hy
        have e : x = (x + (1 - x * y) * c) + (x * y - 1) * c := by noncomm_ring
        rw [e, add_mul, mul_add, hu _ hc z, hPc _ hmem z]

theorem prop_1_1 (hH : HersteinConjecture) (R : Type) [Ring R] (hu : UnitCentral R)
    (hs : StableRangeOne R) : ∀ a b : R, a * b = b * a := by
  obtain ⟨ι, S, inst, f, hinj, hsurj, hfac⟩ := hH R (xi_of_unitCentral R hu hs)
  intro a b
  apply hinj
  funext i
  let g : R →+* S i := (Pi.evalRingHom S i).comp f
  have hg : Function.Surjective g := hsurj i
  have key := comm_of_factor (S i) (unitCentral_of_surjective g hg hs hu)
    (sr1_of_surjective g hg hs) (hfac i) (g a) (g b)
  simpa [g] using key


section T

variable {A K : Type*} [CommRing A] [CommRing K] [Algebra A K]

theorem tmat_00 (δ₁ δ₂ : Derivation ℤ A K) (a : A) (m : K) :
    tmat δ₁ δ₂ a m 0 0 = algebraMap A K a := by simp [tmat]

/-- An element of `T` as a pair. -/
def tmk (δ₁ δ₂ : Derivation ℤ A K) (a : A) (m : K) : Tring δ₁ δ₂ := ⟨tmat δ₁ δ₂ a m, a, m, rfl⟩

theorem tring_eq (δ₁ δ₂ : Derivation ℤ A K) (X : Tring δ₁ δ₂) : ∃ a m, X = tmk δ₁ δ₂ a m := by
  obtain ⟨_, a, m, rfl⟩ := X
  exact ⟨a, m, rfl⟩

theorem tmk_mul (δ₁ δ₂ : Derivation ℤ A K) (a b : A) (m n : K) :
    tmk δ₁ δ₂ a m * tmk δ₁ δ₂ b n =
      tmk δ₁ δ₂ (a * b) (algebraMap A K a * n + δ₁ a * δ₂ b + m * algebraMap A K b) :=
  Subtype.ext (tmat_mul δ₁ δ₂ a b m n)

theorem tmk_add (δ₁ δ₂ : Derivation ℤ A K) (a b : A) (m n : K) :
    tmk δ₁ δ₂ a m + tmk δ₁ δ₂ b n = tmk δ₁ δ₂ (a + b) (m + n) :=
  Subtype.ext (tmat_add δ₁ δ₂ a b m n)

theorem tmk_one (δ₁ δ₂ : Derivation ℤ A K) : (1 : Tring δ₁ δ₂) = tmk δ₁ δ₂ 1 0 :=
  Subtype.ext (tmat_one δ₁ δ₂).symm

theorem diag_of_eq (δ₁ δ₂ : Derivation ℤ A K) {a b : A} {m n : K}
    (h : tmk δ₁ δ₂ a m = tmk δ₁ δ₂ b n) : algebraMap A K a = algebraMap A K b := by
  have := congrArg (fun X : Tring δ₁ δ₂ => (X : Matrix (Fin 3) (Fin 3) K) 0 0) h
  simpa [tmk, tmat_00] using this

theorem T_noncomm [Nontrivial K] (δ₁ δ₂ : Derivation ℤ A K) (x y : A) (h1x : δ₁ x = 1)
    (h2x : δ₂ x = 0) (h1y : δ₁ y = 0) (h2y : δ₂ y = 1) :
    ∃ X Y : Tring δ₁ δ₂, X * Y ≠ Y * X := by
  refine ⟨tmk δ₁ δ₂ x 0, tmk δ₁ δ₂ y 0, fun h => ?_⟩
  rw [tmk_mul, tmk_mul] at h
  have := congrArg (fun X : Tring δ₁ δ₂ => (X : Matrix (Fin 3) (Fin 3) K) 0 2) h
  simp [tmk, tmat, h1x, h2x, h1y, h2y] at this

theorem T_unitCentral (δ₁ δ₂ : Derivation ℤ A K) (hinj : Function.Injective (algebraMap A K))
    (hkill : ∀ u : A, IsUnit u → δ₁ u = 0 ∧ δ₂ u = 0) : UnitCentral (Tring δ₁ δ₂) := by
  intro X hX Z
  obtain ⟨a, m, rfl⟩ := tring_eq δ₁ δ₂ X
  obtain ⟨Y, hY⟩ := hX.exists_right_inv
  obtain ⟨b, n, rfl⟩ := tring_eq δ₁ δ₂ Y
  rw [tmk_mul, tmk_one] at hY
  have hab : a * b = 1 := hinj (by simpa using diag_of_eq δ₁ δ₂ hY)
  obtain ⟨h1, h2⟩ := hkill a (IsUnit.of_mul_eq_one b hab)
  obtain ⟨c, p, rfl⟩ := tring_eq δ₁ δ₂ Z
  rw [tmk_mul, tmk_mul, h1, h2]
  congr 1
  · ring
  · ring

theorem T_sr1 (δ₁ δ₂ : Derivation ℤ A K) (hinj : Function.Injective (algebraMap A K))
    (hkill : ∀ u : A, IsUnit u → δ₁ u = 0 ∧ δ₂ u = 0) (hA : StableRangeOne A) :
    StableRangeOne (Tring δ₁ δ₂) := by
  intro X Y ⟨R, S, hRS⟩
  obtain ⟨a, m, rfl⟩ := tring_eq δ₁ δ₂ X
  obtain ⟨b, n, rfl⟩ := tring_eq δ₁ δ₂ Y
  obtain ⟨r, p, rfl⟩ := tring_eq δ₁ δ₂ R
  obtain ⟨s, q, rfl⟩ := tring_eq δ₁ δ₂ S
  rw [tmk_mul, tmk_mul, tmk_add, tmk_one] at hRS
  have hrs : a * r + b * s = 1 := hinj (by simpa using diag_of_eq δ₁ δ₂ hRS)
  obtain ⟨c, hc⟩ := hA a b ⟨r, s, hrs⟩
  refine ⟨tmk δ₁ δ₂ c 0, ?_⟩
  rw [tmk_mul, tmk_add]
  set u := a + b * c with hu
  set w : K := m + (algebraMap A K b * 0 + δ₁ b * δ₂ c + n * algebraMap A K c)
  obtain ⟨v, huv⟩ : ∃ v, u * v = 1 := hc.exists_right_inv
  obtain ⟨h1, h2⟩ := hkill u hc
  have hv : IsUnit v := IsUnit.of_mul_eq_one_right u huv
  obtain ⟨h1v, h2v⟩ := hkill v hv
  have huvK : algebraMap A K u * algebraMap A K v = 1 := by rw [← map_mul, huv, map_one]
  let w' : K := -(algebraMap A K v) ^ 2 * w
  refine ⟨⟨tmk δ₁ δ₂ u w, tmk δ₁ δ₂ v w', ?_, ?_⟩, rfl⟩
  · rw [tmk_mul, tmk_one, h1, h2v, huv]
    congr 1
    simp only [w']
    linear_combination (-(algebraMap A K v) * w) * huvK
  · rw [tmk_mul, tmk_one, h1v, h2, mul_comm v u, huv]
    congr 1
    simp only [w']
    linear_combination (-(algebraMap A K v) * w) * huvK

end T


theorem union_sr1_arch {A : Type*} [CommRing A] (R : ℕ → Subring A) (hmono : Monotone R)
    (hred : ∀ i, ∀ a ∈ R i, ∀ b ∈ R i, (∃ r ∈ R i, ∃ s ∈ R i, a * r + b * s = 1) →
      ∃ c ∈ R (i + 1), ∃ v ∈ R (i + 1), (a + b * c) * v = 1) :
    StableRangeOne ↥(⨆ i, R i) := by
  have hdir : Directed (· ≤ ·) R := hmono.directed_le
  have mem : ∀ z : ↥(⨆ i, R i), ∃ i, (z : A) ∈ R i := fun z =>
    (Subring.mem_iSup_of_directed hdir).mp z.2
  intro a b ⟨r, s, h⟩
  obtain ⟨i1, ha⟩ := mem a
  obtain ⟨i2, hb⟩ := mem b
  obtain ⟨i3, hr⟩ := mem r
  obtain ⟨i4, hs⟩ := mem s
  set N := max (max i1 i2) (max i3 i4)
  have hN : ∀ {j} {z : A}, j ≤ N → z ∈ R j → z ∈ R N := fun hj hz => hmono hj hz
  have h' : (a : A) * r + b * s = 1 := by
    have := congrArg Subtype.val h; simpa using this
  obtain ⟨c, hc, v, hv, hcv⟩ := hred N a (hN (by omega) ha) b (hN (by omega) hb)
    ⟨r, hN (by omega) hr, s, hN (by omega) hs, h'⟩
  have hsub : R (N + 1) ≤ ⨆ i, R i := le_iSup R (N + 1)
  refine ⟨⟨c, hsub hc⟩, IsUnit.of_mul_eq_one (⟨v, hsub hv⟩ : ↥(⨆ i, R i)) ?_⟩
  exact Subtype.ext (by simpa using hcv)

theorem herstein_false_of_example
    (h : ∃ (R : Type) (_ : Ring R), UnitCentral R ∧ StableRangeOne R ∧ ∃ a b : R, a * b ≠ b * a) :
    ¬ HersteinConjecture := by
  intro hH
  obtain ⟨R, _, hu, hs, a, b, hne⟩ := h
  exact hne (prop_1_1 hH R hu hs a b)


theorem example_of_data (A K : Type) [CommRing A] [CommRing K] [Nontrivial K] [Algebra A K]
    (δ₁ δ₂ : Derivation ℤ A K) (hinj : Function.Injective (algebraMap A K)) (hA : StableRangeOne A)
    (hkill : ∀ u : A, IsUnit u → δ₁ u = 0 ∧ δ₂ u = 0) (x y : A) (h1x : δ₁ x = 1)
    (h2x : δ₂ x = 0) (h1y : δ₁ y = 0) (h2y : δ₂ y = 1) :
    ∃ (R : Type) (_ : Ring R), UnitCentral R ∧ StableRangeOne R ∧ ∃ a b : R, a * b ≠ b * a :=
  ⟨Tring δ₁ δ₂, inferInstance, T_unitCentral δ₁ δ₂ hinj hkill, T_sr1 δ₁ δ₂ hinj hkill hA,
    T_noncomm δ₁ δ₂ x y h1x h2x h1y h2y⟩

end KhuranaMittal2026



set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open KhuranaMittal2026 in
theorem solution {A : Type*} [CommRing A] (R : ℕ → Subring A) (hmono : Monotone R)
    (hred : ∀ i, ∀ a ∈ R i, ∀ b ∈ R i, (∃ r ∈ R i, ∃ s ∈ R i, a * r + b * s = 1) →
      ∃ c ∈ R (i + 1), ∃ v ∈ R (i + 1), (a + b * c) * v = 1) :
    StableRangeOne ↥(⨆ i, R i) := by
  apply KhuranaMittal2026.union_sr1_arch <;> assumption
