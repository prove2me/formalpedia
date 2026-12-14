-- Prove2me | solution 1 for AvgCaseTI.proposition_3_4
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:59:03.195907+00:00
-- url     : https://prove2.me/submissions/0195e833-f9ce-4f6d-b263-ed393c72c3dc

import Mathlib
import Definitions.hex_c5.hex_6a.Def_AvgCaseTI_hull

set_option autoImplicit false

open AvgCaseTI

namespace P2M_566b7bbb

lemma trace_sq_char2 {K : Type*} [Field K] [CharP K 2] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    Matrix.trace (A * A) = (Matrix.trace A) ^ 2 := by
  have h1 : Matrix.trace (A * A) = ∑ p : Fin n × Fin n, A p.1 p.2 * A p.2 p.1 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type]
  have h2 : (Matrix.trace A) ^ 2 = ∑ i, A i i ^ 2 := by
    simp only [Matrix.trace, Matrix.diag]
    exact sum_pow_char 2 _ _
  rw [h1, h2]
  have hsplit : ∀ p : Fin n × Fin n, A p.1 p.2 * A p.2 p.1 =
      (if p.1 = p.2 then A p.1 p.2 * A p.2 p.1 else 0) +
        (if p.1 = p.2 then 0 else A p.1 p.2 * A p.2 p.1) := by
    intro p; split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun p _ => hsplit p), Finset.sum_add_distrib]
  have h3 : ∑ p : Fin n × Fin n, (if p.1 = p.2 then (0:K) else A p.1 p.2 * A p.2 p.1) = 0 := by
    refine Finset.sum_ninvolution (fun p => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p
      by_cases h : p.1 = p.2
      · simp [h]
      · have h' : ¬ p.2 = p.1 := fun e => h e.symm
        simp only [h, h', if_false]
        rw [mul_comm (A p.2 p.1), CharTwo.add_self_eq_zero]
    · intro p hp e
      apply hp
      have : p.1 = p.2 := by
        have := congrArg Prod.fst e
        simpa using this.symm
      simp [this]
    · intro p; exact Finset.mem_univ _
    · intro p; rfl
  rw [h3, add_zero, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_ite_eq]
  simp [sq]

lemma det_alt_odd {R : Type*} [CommRing R] {m : ℕ} (hm : Odd m) (A : Matrix (Fin m) (Fin m) R)
    (hdiag : ∀ i, A i i = 0) (hskew : ∀ i j, A j i = - A i j) : A.det = 0 := by
  let M : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m × Fin m) ℤ) := Matrix.of fun i j =>
    if i < j then MvPolynomial.X (i, j) else if j < i then - MvPolynomial.X (j, i) else 0
  have hMT : M.transpose = -M := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, M, Matrix.of_apply]
    rcases lt_trichotomy i j with h | h | h
    · simp [h, not_lt.mpr h.le]
    · subst h; simp
    · simp [h, not_lt.mpr h.le]
  have hdet : M.det = 0 := by
    have h1 : M.det = - M.det := by
      conv_lhs => rw [← Matrix.det_transpose, hMT, Matrix.det_neg]
      simp [hm.neg_one_pow]
    have h2 : (2 : MvPolynomial (Fin m × Fin m) ℤ) * M.det = 0 := by linear_combination h1
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h two_ne_zero
    · exact h
  let φ : MvPolynomial (Fin m × Fin m) ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) (fun p => A p.1 p.2)
  have hA : φ.mapMatrix M = A := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M, Matrix.of_apply]
    rcases lt_trichotomy i j with h | h | h
    · simp [h, φ]
    · subst h; simp [hdiag]
    · rw [if_neg (not_lt.mpr h.le), if_pos h]
      simp only [map_neg, φ, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
      rw [hskew i j, neg_neg]
  rw [← hA, ← RingHom.map_det, hdet, map_zero]

section isom

variable {K : Type*} [Field K] {n : ℕ}

lemma mem_perp (C : Submodule K (Mat K n)) (Y : Mat K n) :
    Y ∈ perp C ↔ ∀ X ∈ C, Matrix.trace (X * Y) = 0 := Iff.rfl

def IsIsom (g : Mat K n ≃ₗ[K] Mat K n) : Prop :=
  ∀ x y, Matrix.trace (g x * g y) = Matrix.trace (x * y)

lemma perp_map (g : Mat K n ≃ₗ[K] Mat K n) (hg : IsIsom g) (C : Submodule K (Mat K n)) :
    perp (C.map (g : Mat K n →ₗ[K] Mat K n)) = (perp C).map (g : Mat K n →ₗ[K] Mat K n) := by
  ext Y
  rw [Submodule.mem_map_equiv, mem_perp, mem_perp]
  constructor
  · intro hY X hX
    have := hY (g X) (Submodule.mem_map_of_mem hX)
    rw [← hg X (g.symm Y), g.apply_symm_apply]; exact this
  · intro hY X hX
    obtain ⟨X0, hX0, rfl⟩ := Submodule.mem_map.1 hX
    have := hY X0 hX0
    rw [← hg X0 (g.symm Y), g.apply_symm_apply] at this; exact this

lemma hull_map (g : Mat K n ≃ₗ[K] Mat K n) (hg : IsIsom g) (C : Submodule K (Mat K n)) :
    hull (C.map (g : Mat K n →ₗ[K] Mat K n)) = (hull C).map (g : Mat K n →ₗ[K] Mat K n) := by
  unfold hull
  rw [perp_map g hg, Submodule.map_inf _ g.injective]

lemma card_eq_of_isom (g : Mat K n ≃ₗ[K] Mat K n) (hg : IsIsom g) (L : Submodule K (Mat K n))
    (m : ℕ) :
    Nat.card {C : Submodule K (Mat K n) // Module.finrank K C = m ∧ hull C = L} =
      Nat.card {C : Submodule K (Mat K n) //
        Module.finrank K C = m ∧ hull C = L.map (g : Mat K n →ₗ[K] Mat K n)} := by
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (Submodule.orderIsoMapComap g).toEquiv ?_
  intro C
  show (Module.finrank K C = m ∧ hull C = L) ↔
    (Module.finrank K (C.map (g : Mat K n →ₗ[K] Mat K n)) = m ∧
      hull (C.map (g : Mat K n →ₗ[K] Mat K n)) = L.map (g : Mat K n →ₗ[K] Mat K n))
  rw [LinearEquiv.finrank_map_eq, hull_map g hg]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2]⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, Submodule.map_injective_of_injective g.injective h2⟩

/-- The map `x ↦ x + β⁻¹ tr(x (u - v)) (u - v)`, with `β = tr(u v)`. -/
noncomputable def rmap (u v : Mat K n) : Mat K n →ₗ[K] Mat K n where
  toFun x := x + ((Matrix.trace (u * v))⁻¹ * Matrix.trace (x * (u - v))) • (u - v)
  map_add' x y := by
    simp only [Matrix.add_mul, Matrix.trace_add, mul_add, add_smul]
    abel
  map_smul' c x := by
    simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, smul_add, smul_smul,
      RingHom.id_apply]
    congr 2
    ring

lemma rmap_apply (u v x : Mat K n) :
    rmap u v x = x + ((Matrix.trace (u * v))⁻¹ * Matrix.trace (x * (u - v))) • (u - v) := rfl

lemma trace_aa (u v : Mat K n) (hu : Matrix.trace (u * u) = 0) (hv : Matrix.trace (v * v) = 0) :
    Matrix.trace ((u - v) * (u - v)) = -2 * Matrix.trace (u * v) := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, hu, hv]
  rw [Matrix.trace_mul_comm v u]
  ring

lemma rmap_isom (u v : Mat K n) (hu : Matrix.trace (u * u) = 0) (hv : Matrix.trace (v * v) = 0)
    (hb : Matrix.trace (u * v) ≠ 0) (x y : Mat K n) :
    Matrix.trace (rmap u v x * rmap u v y) = Matrix.trace (x * y) := by
  have haa := trace_aa u v hu hv
  simp only [rmap_apply, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, haa]
  rw [Matrix.trace_mul_comm (u - v) y]
  field_simp
  ring

lemma rmap_invol (u v : Mat K n) (hu : Matrix.trace (u * u) = 0) (hv : Matrix.trace (v * v) = 0)
    (hb : Matrix.trace (u * v) ≠ 0) : Function.Involutive (rmap u v) := by
  intro x
  have haa := trace_aa u v hu hv
  simp only [rmap_apply, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul, haa]
  rw [add_assoc, ← add_smul]
  have : (Matrix.trace (u * v))⁻¹ * Matrix.trace (x * (u - v)) +
      (Matrix.trace (u * v))⁻¹ * (Matrix.trace (x * (u - v)) +
        (Matrix.trace (u * v))⁻¹ * Matrix.trace (x * (u - v)) * (-2 * Matrix.trace (u * v))) = 0 := by
    field_simp
    ring
  rw [this, zero_smul, add_zero]

lemma rmap_u (u v : Mat K n) (hu : Matrix.trace (u * u) = 0) (hb : Matrix.trace (u * v) ≠ 0) :
    rmap u v u = v := by
  rw [rmap_apply, Matrix.mul_sub, Matrix.trace_sub, hu, zero_sub, mul_neg, inv_mul_cancel₀ hb]
  simp

/-- An isometry mapping an isotropic `u` to an isotropic `v` with `tr(u v) ≠ 0`. -/
lemma exists_isom_step (u v : Mat K n) (hu : Matrix.trace (u * u) = 0)
    (hv : Matrix.trace (v * v) = 0) (hb : Matrix.trace (u * v) ≠ 0) :
    ∃ g : Mat K n ≃ₗ[K] Mat K n, IsIsom g ∧ g u = v :=
  ⟨LinearEquiv.ofInvolutive (rmap u v) (rmap_invol u v hu hv hb),
    fun x y => rmap_isom u v hu hv hb x y, rmap_u u v hu hb⟩

lemma isIsom_trans (g h : Mat K n ≃ₗ[K] Mat K n) (hg : IsIsom g) (hh : IsIsom h) :
    IsIsom (g.trans h) := by
  intro x y
  simp only [LinearEquiv.trans_apply]
  rw [hh, hg]

end isom

section trans

variable {K : Type*} [Field K] {n : ℕ}

lemma tr_mul_single (u : Mat K n) (i j : Fin n) :
    Matrix.trace (u * Matrix.single j i (1:K)) = u i j := by
  rw [Matrix.trace_mul_single]; simp

lemma exists_tr0 (hn : 1 ≤ n) (u : Mat K n) (hu : ¬ ∃ a : K, u = a • 1) :
    ∃ z : Mat K n, Matrix.trace z = 0 ∧ Matrix.trace (u * z) ≠ 0 := by
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  apply hu
  refine ⟨u ⟨0, hn⟩ ⟨0, hn⟩, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases h0 : i = ⟨0, hn⟩
    · subst h0; simp
    · have := hcon (Matrix.single i i 1 - Matrix.single ⟨0, hn⟩ ⟨0, hn⟩ 1) (by
        rw [Matrix.trace_sub, Matrix.trace_single_eq_same, Matrix.trace_single_eq_same, sub_self])
      rw [Matrix.mul_sub, Matrix.trace_sub, tr_mul_single, tr_mul_single, sub_eq_zero] at this
      simp [this]
  · have := hcon (Matrix.single j i 1) (Matrix.trace_single_eq_of_ne _ _ _ (Ne.symm hij))
    rw [tr_mul_single] at this
    simp [this, hij]

lemma exists_ne0 (u : Mat K n) (hu : u ≠ 0) : ∃ z : Mat K n, Matrix.trace (u * z) ≠ 0 := by
  by_contra hcon
  simp only [not_exists, not_not] at hcon
  apply hu
  ext i j
  have := hcon (Matrix.single j i 1)
  rw [tr_mul_single] at this
  simp [this]

lemma exists_common (P : Mat K n → Prop) (hP : ∀ a b, P a → P b → P (a + b)) (u v z1 z2 : Mat K n)
    (h1 : P z1) (h1' : Matrix.trace (u * z1) ≠ 0) (h2 : P z2) (h2' : Matrix.trace (v * z2) ≠ 0) :
    ∃ z, P z ∧ Matrix.trace (u * z) ≠ 0 ∧ Matrix.trace (v * z) ≠ 0 := by
  by_cases hv1 : Matrix.trace (v * z1) = 0
  · by_cases hu2 : Matrix.trace (u * z2) = 0
    · refine ⟨z1 + z2, hP _ _ h1 h2, ?_, ?_⟩
      · rw [Matrix.mul_add, Matrix.trace_add, hu2, add_zero]; exact h1'
      · rw [Matrix.mul_add, Matrix.trace_add, hv1, zero_add]; exact h2'
    · exact ⟨z2, h2, hu2, h2'⟩
  · exact ⟨z1, h1, h1', hv1⟩

lemma not_scalar_char2 [CharP K 2] (hn : 1 ≤ n) (u : Mat K n) (hu0 : u ≠ 0)
    (hu : Matrix.trace (u * u) = 0) (hu' : Even n → ¬ ∃ a : K, u = a • 1) :
    ¬ ∃ a : K, u = a • 1 := by
  by_cases he : Even n
  · exact hu' he
  · rintro ⟨a, rfl⟩
    have hodd : Odd n := Nat.not_even_iff_odd.mp he
    have hn1 : (n : K) = 1 := by
      obtain ⟨k, hk⟩ := hodd
      rw [hk]; push_cast
      rw [mul_comm, ← nsmul_eq_mul]
      simp [CharTwo.two_eq_zero]
    rw [smul_mul_smul_comm, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, hn1] at hu
    simp at hu
    exact hu0 (by rw [hu, zero_smul])

lemma exists_isom (hn : 1 ≤ n) (u v : Mat K n) (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (hu : Matrix.trace (u * u) = 0) (hv : Matrix.trace (v * v) = 0)
    (hu' : ringChar K = 2 → Even n → ¬ ∃ a : K, u = a • 1)
    (hv' : ringChar K = 2 → Even n → ¬ ∃ a : K, v = a • 1) :
    ∃ g : Mat K n ≃ₗ[K] Mat K n, IsIsom g ∧ g u = v := by
  by_cases huv : Matrix.trace (u * v) = 0
  · -- find an intermediate isotropic `w`
    have hw : ∃ w : Mat K n, Matrix.trace (w * w) = 0 ∧ Matrix.trace (u * w) ≠ 0 ∧
        Matrix.trace (w * v) ≠ 0 := by
      by_cases hc : ringChar K = 2
      · haveI : CharP K 2 := ringChar.of_eq hc
        obtain ⟨z1, hz1, hz1'⟩ := exists_tr0 hn u (not_scalar_char2 hn u hu0 hu (hu' hc))
        obtain ⟨z2, hz2, hz2'⟩ := exists_tr0 hn v (not_scalar_char2 hn v hv0 hv (hv' hc))
        obtain ⟨z, hz, hzu, hzv⟩ := exists_common (fun z => Matrix.trace z = 0)
          (fun a b ha hb => by rw [Matrix.trace_add, ha, hb, add_zero]) u v z1 z2 hz1 hz1' hz2 hz2'
        refine ⟨z, ?_, hzu, ?_⟩
        · rw [trace_sq_char2, hz]; simp
        · rw [Matrix.trace_mul_comm]; exact hzv
      · have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero hc
        obtain ⟨z1, hz1'⟩ := exists_ne0 u hu0
        obtain ⟨z2, hz2'⟩ := exists_ne0 v hv0
        obtain ⟨z, -, hzu, hzv⟩ := exists_common (fun _ => True) (fun _ _ _ _ => trivial)
          u v z1 z2 trivial hz1' trivial hz2'
        set t : K := - Matrix.trace (z * z) / (2 * Matrix.trace (u * z)) with ht
        refine ⟨z + t • u, ?_, ?_, ?_⟩
        · simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, hu]
          rw [Matrix.trace_mul_comm z u, ht]
          field_simp
          ring
        · simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
            smul_eq_mul, hu, mul_zero, add_zero]
          exact hzu
        · simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
            smul_eq_mul, huv, mul_zero, add_zero]
          rw [Matrix.trace_mul_comm]; exact hzv
    obtain ⟨w, hww, huw, hwv⟩ := hw
    obtain ⟨g1, hg1, hg1u⟩ := exists_isom_step u w hu hww huw
    obtain ⟨g2, hg2, hg2w⟩ := exists_isom_step w v hww hv hwv
    exact ⟨g1.trans g2, isIsom_trans g1 g2 hg1 hg2, by
      rw [LinearEquiv.trans_apply, hg1u, hg2w]⟩
  · exact exists_isom_step u v hu hv huv

end trans

section part2

variable {K : Type*} [Field K] {n : ℕ}

lemma part2 [CharP K 2] (hn : 2 ≤ n) (hev : Even n) (C : Submodule K (Mat K n))
    (hC : Module.finrank K C = n) (hh : hull C = Submodule.span K {(1 : Mat K n)}) : False := by
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have h1mem : (1 : Mat K n) ∈ hull C := by rw [hh]; exact Submodule.subset_span rfl
  have h1C : (1 : Mat K n) ∈ C := (Submodule.mem_inf.1 h1mem).1
  have h1perp : (1 : Mat K n) ∈ perp C := (Submodule.mem_inf.1 h1mem).2
  have htr0 : ∀ X ∈ C, Matrix.trace X = 0 := fun X hX => by
    have := h1perp X hX; simpa using this
  obtain ⟨T0, hT0⟩ := Submodule.exists_isCompl (Submodule.span K {(1 : Mat K n)})
  set S1 := Submodule.span K {(1 : Mat K n)} with hS1
  set T := T0 ⊓ C with hT
  have hTC : T ≤ C := inf_le_right
  have hS1C : S1 ≤ C := (Submodule.span_le).2 (Set.singleton_subset_iff.2 h1C)
  have hTdisj : T ⊓ S1 = ⊥ := by
    apply le_bot_iff.1
    calc T ⊓ S1 ≤ T0 ⊓ S1 := inf_le_inf_right _ inf_le_left
      _ = ⊥ := by rw [inf_comm]; exact hT0.inf_eq_bot
  have hTsup : T ⊔ S1 = C := by
    rw [sup_comm, hT, ← sup_inf_assoc_of_le T0 hS1C, hT0.sup_eq_top, top_inf_eq]
  have hTrank : Module.finrank K T = n - 1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq T S1
    rw [hTsup, hTdisj, finrank_bot, hC, hS1, finrank_span_singleton one_ne_zero] at h
    omega
  let BT : LinearMap.BilinForm K T := LinearMap.mk₂ K (fun x y : T => Matrix.trace ((x : Mat K n) * (y : Mat K n)))
    (fun a b c => by simp [Matrix.add_mul, Matrix.trace_add])
    (fun r a b => by simp [Matrix.trace_smul])
    (fun a b c => by simp [Matrix.mul_add, Matrix.trace_add])
    (fun r a b => by simp [Matrix.trace_smul])
  have hBT : ∀ x y : T, BT x y = Matrix.trace ((x : Mat K n) * (y : Mat K n)) := fun x y => rfl
  have hsepL : ∀ x : T, (∀ y : T, BT x y = 0) → x = 0 := by
    intro x hx
    have hxperp : (x : Mat K n) ∈ perp C := by
      intro Z hZ
      rw [← hTsup] at hZ
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hZ
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
      rw [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
        htr0 x (hTC x.2), smul_zero, add_zero, Matrix.trace_mul_comm]
      have := hx ⟨y, hy⟩
      rw [hBT] at this
      exact this
    have hxhull : (x : Mat K n) ∈ hull C := Submodule.mem_inf.2 ⟨hTC x.2, hxperp⟩
    rw [hh] at hxhull
    have hx0 : (x : Mat K n) ∈ T ⊓ S1 := Submodule.mem_inf.2 ⟨x.2, hxhull⟩
    rw [hTdisj, Submodule.mem_bot] at hx0
    exact Subtype.ext hx0
  have hnd : BT.Nondegenerate := by
    refine ⟨hsepL, fun y hy => hsepL y (fun x => ?_)⟩
    rw [hBT, Matrix.trace_mul_comm, ← hBT]
    exact hy x
  let b := Module.finBasisOfFinrankEq K T hTrank
  have hdet := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).1 hnd
  apply hdet
  have hodd : Odd (n - 1) := by
    obtain ⟨k, hk⟩ := hev
    exact ⟨k - 1, by omega⟩
  apply det_alt_odd hodd
  · intro i
    rw [LinearMap.BilinForm.toMatrix_apply, hBT, trace_sq_char2, htr0 _ (hTC (b i).2)]
    simp
  · intro i j
    rw [LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.toMatrix_apply, hBT, hBT,
      Matrix.trace_mul_comm, CharTwo.neg_eq]

end part2

section part3

variable {K : Type*} [Field K] {n : ℕ}

lemma line_eq_span (L : Submodule K (Mat K n)) (hL : Module.finrank K L = 1) :
    ∃ u : Mat K n, u ≠ 0 ∧ L = Submodule.span K {u} := by
  obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.1 hL
  refine ⟨(v : Mat K n), fun h => hv0 (Subtype.ext h), ?_⟩
  ext x
  rw [Submodule.mem_span_singleton]
  constructor
  · intro hx
    obtain ⟨c, hc⟩ := hv ⟨x, hx⟩
    exact ⟨c, by have := congrArg Subtype.val hc; simpa using this⟩
  · rintro ⟨c, rfl⟩
    exact L.smul_mem c v.2

lemma part3 [Fintype K] (hn : 2 ≤ n) (L L' : Submodule K (Mat K n)) (hL : IsSelfDualLine L)
    (hL' : IsSelfDualLine L')
    (hLx : ¬ (ringChar K = 2 ∧ Even n ∧ L = Submodule.span K {(1 : Mat K n)}))
    (hL'x : ¬ (ringChar K = 2 ∧ Even n ∧ L' = Submodule.span K {(1 : Mat K n)})) :
    Nat.card {C : Submodule K (Mat K n) // Module.finrank K C = n ∧ hull C = L} =
      Nat.card {C : Submodule K (Mat K n) // Module.finrank K C = n ∧ hull C = L'} := by
  obtain ⟨u, hu0, hLu⟩ := line_eq_span L hL.1
  obtain ⟨v, hv0, hLv⟩ := line_eq_span L' hL'.1
  have huu : Matrix.trace (u * u) = 0 := by
    have hu : u ∈ L := by rw [hLu]; exact Submodule.mem_span_singleton_self u
    exact hL.2 hu u hu
  have hvv : Matrix.trace (v * v) = 0 := by
    have hv : v ∈ L' := by rw [hLv]; exact Submodule.mem_span_singleton_self v
    exact hL'.2 hv v hv
  have hsc : ∀ (w : Mat K n) (M : Submodule K (Mat K n)), w ≠ 0 → M = Submodule.span K {w} →
      ¬ (ringChar K = 2 ∧ Even n ∧ M = Submodule.span K {(1 : Mat K n)}) →
      ringChar K = 2 → Even n → ¬ ∃ a : K, w = a • 1 := by
    rintro w M hw0 hM hMx hc hev ⟨a, rfl⟩
    have ha : a ≠ 0 := by rintro rfl; exact hw0 (zero_smul K _)
    apply hMx
    refine ⟨hc, hev, ?_⟩
    rw [hM, Submodule.span_singleton_smul_eq (IsUnit.mk0 a ha)]
  obtain ⟨g, hg, hgu⟩ := exists_isom (by omega) u v hu0 hv0 huu hvv
    (hsc u L hu0 hLu hLx) (hsc v L' hv0 hLv hL'x)
  rw [card_eq_of_isom g hg L n]
  have : L.map (g : Mat K n →ₗ[K] Mat K n) = L' := by
    rw [hLu, hLv, Submodule.map_span, Set.image_singleton]
    congr 2
  rw [this]

lemma card_hull_mem (X : Mat K n) (hX : X ≠ 0) :
    Nat.card {C : Submodule K (Mat K n) //
        Module.finrank K C = n ∧ Module.finrank K (hull C) = 1 ∧ X ∈ hull C} =
      Nat.card {C : Submodule K (Mat K n) //
        Module.finrank K C = n ∧ hull C = Submodule.span K {X}} := by
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro C
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_⟩
    symm
    apply Submodule.eq_of_le_of_finrank_eq ((Submodule.span_le).2 (Set.singleton_subset_iff.2 h3))
    rw [finrank_span_singleton hX, h2]
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [h2, finrank_span_singleton hX], by
      rw [h2]; exact Submodule.mem_span_singleton_self X⟩

lemma span_selfDual (X : Mat K n) (hX : X ≠ 0) (hXs : SelfDual X) :
    IsSelfDualLine (Submodule.span K {X}) := by
  refine ⟨finrank_span_singleton hX, ?_⟩
  intro Y hY Z hZ
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hY
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hZ
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul]
  unfold SelfDual at hXs
  rw [hXs]; simp

end part3

end P2M_566b7bbb

open P2M_566b7bbb in
theorem solution {K : Type*} [Field K] [Fintype K] {q : ℕ} (hq : Fintype.card K = q)
    (n : ℕ) (hn : 2 ≤ n) :
    (∀ C : Submodule K (Mat K n), Module.finrank K C = n → Module.finrank K (hull C) = 1 →
      IsSelfDualLine (hull C)) ∧
    (Even q → Even n → ∀ C : Submodule K (Mat K n), Module.finrank K C = n →
      hull C ≠ Submodule.span K {(1 : Mat K n)}) ∧
    (∀ L L' : Submodule K (Mat K n), IsSelfDualLine L → IsSelfDualLine L' →
      ¬ (Even q ∧ Even n ∧ L = Submodule.span K {(1 : Mat K n)}) →
      ¬ (Even q ∧ Even n ∧ L' = Submodule.span K {(1 : Mat K n)}) →
      Nat.card {C : Submodule K (Mat K n) // Module.finrank K C = n ∧ hull C = L} =
        Nat.card {C : Submodule K (Mat K n) // Module.finrank K C = n ∧ hull C = L'}) ∧
    ∀ X X' : Mat K n, X ≠ 0 → SelfDual X → X' ≠ 0 → SelfDual X' →
      ¬ (Even q ∧ Even n ∧ ∃ a : K, X = a • (1 : Mat K n)) →
      ¬ (Even q ∧ Even n ∧ ∃ a : K, X' = a • (1 : Mat K n)) →
      Nat.card {C : Submodule K (Mat K n) //
          Module.finrank K C = n ∧ Module.finrank K (hull C) = 1 ∧ X ∈ hull C} =
        Nat.card {C : Submodule K (Mat K n) //
          Module.finrank K C = n ∧ Module.finrank K (hull C) = 1 ∧ X' ∈ hull C} := by
  have hqchar : Even q ↔ ringChar K = 2 := by
    rw [FiniteField.even_card_iff_char_two, ← hq, Nat.even_iff]
  have hP3 : ∀ L L' : Submodule K (Mat K n), IsSelfDualLine L → IsSelfDualLine L' →
      ¬ (Even q ∧ Even n ∧ L = Submodule.span K {(1 : Mat K n)}) →
      ¬ (Even q ∧ Even n ∧ L' = Submodule.span K {(1 : Mat K n)}) →
      Nat.card {C : Submodule K (Mat K n) // Module.finrank K C = n ∧ hull C = L} =
        Nat.card {C : Submodule K (Mat K n) // Module.finrank K C = n ∧ hull C = L'} := by
    intro L L' hL hL' hLx hL'x
    exact part3 hn L L' hL hL' (fun h => hLx ⟨hqchar.2 h.1, h.2⟩)
      (fun h => hL'x ⟨hqchar.2 h.1, h.2⟩)
  have hscal : ∀ X : Mat K n, ¬ (Even q ∧ Even n ∧ ∃ a : K, X = a • (1 : Mat K n)) →
      ¬ (Even q ∧ Even n ∧ Submodule.span K {X} = Submodule.span K {(1 : Mat K n)}) := by
    rintro X hXx ⟨h1, h2, h3⟩
    apply hXx
    refine ⟨h1, h2, ?_⟩
    have : X ∈ Submodule.span K {(1 : Mat K n)} := by
      rw [← h3]; exact Submodule.mem_span_singleton_self X
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 this
    exact ⟨a, ha.symm⟩
  refine ⟨?_, ?_, hP3, ?_⟩
  · intro C _ h1
    refine ⟨h1, ?_⟩
    intro Y hY
    rw [mem_perp]
    intro X hX
    exact (mem_perp C Y).1 (Submodule.mem_inf.1 hY).2 X (Submodule.mem_inf.1 hX).1
  · intro hqe hne C hC hh
    haveI : CharP K 2 := ringChar.of_eq (hqchar.1 hqe)
    exact part2 hn hne C hC hh
  · intro X X' hX hXs hX' hX's hXx hX'x
    rw [card_hull_mem X hX, card_hull_mem X' hX']
    exact hP3 _ _ (span_selfDual X hX hXs) (span_selfDual X' hX' hX's) (hscal X hXx)
      (hscal X' hX'x)

