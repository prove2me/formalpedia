-- Prove2me | solution 1 for kaplansky9_u_invariant_reduction_flat
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-19T14:08:56.959711+00:00
-- url     : https://prove2.me/submissions/46e0b2ee-dd42-4ad5-aafa-37d19c08c1ba

import Mathlib

theorem solution
    (seed : ∃ (K : Subfield ℂ) (_ : Countable K) (a : Fin 9 → K),
        (∀ c : K, c ≠ 0 → ∀ u : Fin 4 → K, (∀ j, u j ≠ 0) →
          ∀ T : (Fin 9 → K) →ₗ[K] ((Fin 4 → Bool) → K),
            ¬ ∀ x, (∑ s : Fin 4 → Bool, (∏ j, if s j then u j else 1) * (T x s) ^ 2) =
              c * ∑ i, a i * x i ^ 2) ∧
        ∀ p q : K, p ≠ 0 → q ≠ 0 →
          IsEmpty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) ≃ₐ[K]
            Matrix (Fin 8) (Fin 8) (QuaternionAlgebra K p 0 q)))
    (extend : let P (K : Subfield ℂ) (a : Fin 9 → K) : Prop :=
        (∀ c : K, c ≠ 0 → ∀ u : Fin 4 → K, (∀ j, u j ≠ 0) →
          ∀ T : (Fin 9 → K) →ₗ[K] ((Fin 4 → Bool) → K),
            ¬ ∀ x, (∑ s : Fin 4 → Bool, (∏ j, if s j then u j else 1) * (T x s) ^ 2) =
              c * ∑ i, a i * x i ^ 2) ∧
        ∀ p q : K, p ≠ 0 → q ≠ 0 →
          IsEmpty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) ≃ₐ[K]
            Matrix (Fin 8) (Fin 8) (QuaternionAlgebra K p 0 q))
      ∀ (K : Subfield ℂ) [Countable K] (a : Fin 9 → K), P K a →
        ∀ b : Fin 9 → K, (∀ x : Fin 9 → K, (∑ i, b i * x i ^ 2) = 0 → x = 0) →
          (∀ x : Fin 9 → K, (∑ i, b i * x i ^ 2) ≠ 1) →
          ∃ (E : Subfield ℂ) (_ : Countable E) (h : K ≤ E),
            P E (Subfield.inclusion h ∘ a) ∧
            ∃ y : Fin 9 → E, (∑ i, Subfield.inclusion h (b i) * y i ^ 2) = 1) :
    ∃ (F : Type) (_ : Field F) (_ : NeZero (2 : F)),
      IsGreatest {n | ∃ Q : QuadraticForm F (Fin n → F), Q.Anisotropic ∧ Q.Nondegenerate} 9 := by
  have aniso_nondeg : ∀ {F M : Type} [Field F] [AddCommGroup M] [Module F M]
      [NeZero (2 : F)] {Q : QuadraticForm F M}, Q.Anisotropic → Q.Nondegenerate := by
    intro F M _ _ _ _ Q hQ
    have := invertibleOfNonzero (two_ne_zero : (2 : F) ≠ 0)
    exact QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr
      ((Submodule.eq_bot_iff _).mpr fun m hm ↦ hQ m (QuadraticMap.mem_radical_iff'.mp hm).1)
  have mem_aniso_iff : ∀ {F : Type} [Field F] [NeZero (2 : F)] {n : ℕ},
      n ∈ {k | ∃ Q : QuadraticForm F (Fin k → F), Q.Anisotropic ∧ Q.Nondegenerate} ↔
        ∃ Q : QuadraticForm F (Fin n → F), Q.Anisotropic := by
    intro F _ _ n
    exact ⟨fun ⟨Q, hQ, _⟩ ↦ ⟨Q, hQ⟩, fun ⟨Q, hQ⟩ ↦ ⟨Q, hQ, aniso_nondeg hQ⟩⟩
  have split_certificate {F : Type} [Field F] [NeZero (2 : F)]
      (a v : Fin 9 → F) (hv : v ≠ 0) (hz : ∑ i, a i * v i ^ 2 = 0) :
      ∃ (u : Fin 4 → F), (∀ j, u j ≠ 0) ∧ u 0 = -1 ∧
        ∃ T : (Fin 9 → F) →ₗ[F] ((Fin 4 → Bool) → F),
          ∀ x, (∑ s : Fin 4 → Bool, (∏ j, if s j then u j else 1) * (T x s) ^ 2) =
            ∑ i, a i * x i ^ 2 := by
    classical
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
    change v k ≠ 0 at hk
    let e : (Fin 3 → Bool) ≃ Fin 8 := Fintype.equivOfCardEq (by simp)
    let u : Fin 4 → F := Fin.cons (-1) (fun _ => 1)
    let t : (Fin 9 → F) →ₗ[F] F := (v k)⁻¹ • LinearMap.proj k
    let L (i : Fin 9) : (Fin 9 → F) →ₗ[F] F := LinearMap.proj i - v i • t
    let R (i : Fin 9) : (Fin 9 → F) →ₗ[F] F := a i • (LinearMap.proj i + v i • t)
    let T : (Fin 9 → F) →ₗ[F] ((Fin 4 → Bool) → F) := LinearMap.pi fun s =>
      let i := k.succAbove (e (fun j => s j.succ))
      (2 : F)⁻¹ • (if s 0 then L i - R i else L i + R i)
    refine ⟨u, ?_, by simp [u], T, ?_⟩
    · intro j
      cases j using Fin.cases <;> simp [u]
    intro x
    have pair (w : Fin 3 → Bool) :
        (∑ b : Bool, (∏ j, if (Fin.cons b w : Fin 4 → Bool) j then u j else 1) *
          (T x (Fin.cons b w)) ^ 2) =
          L (k.succAbove (e w)) x * R (k.succAbove (e w)) x := by
      simp [Fin.prod_univ_succ, u, T]
      field_simp
      ring
    let c := Fin.consEquiv (fun _ : Fin 4 => Bool)
    rw [← Equiv.sum_comp c, Fintype.sum_prod_type, Finset.sum_comm]
    change (∑ w : Fin 3 → Bool, ∑ b : Bool,
      (∏ j, if (Fin.cons b w : Fin 4 → Bool) j then u j else 1) *
        (T x (Fin.cons b w)) ^ 2) = _
    simp_rw [pair]
    rw [Equiv.sum_comp e (fun j => L (k.succAbove j) x * R (k.succAbove j) x)]
    have hL : L k x = 0 := by simp [L, t, hk]
    calc
      _ = ∑ i, L i x * R i x := by
        rw [Fin.sum_univ_succAbove (fun i => L i x * R i x) k, hL, zero_mul, zero_add]
      _ = (∑ i, a i * x i ^ 2) - (∑ i, a i * v i ^ 2) * (t x)^2 := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp [L, R]
        ring
      _ = _ := by rw [hz, zero_mul, sub_zero]
  have split_criterion {F : Type} [Field F] [NeZero (2 : F)] (a : Fin 9 → F) :
      (∀ x : Fin 9 → F, (∑ i, a i * x i ^ 2) = 0 → x = 0) ↔
      ∀ c : F, c ≠ 0 → ∀ u : Fin 4 → F, (∀ j, u j ≠ 0) →
        ∀ d : F, u 0 = -(d ^ 2) →
        ∀ T : (Fin 9 → F) →ₗ[F] ((Fin 4 → Bool) → F),
          ¬ ∀ x, (∑ s : Fin 4 → Bool, (∏ j, if s j then u j else 1) * (T x s) ^ 2) =
            c * ∑ i, a i * x i ^ 2 := by
    constructor
    · intro ha c hc u _ d hd T hT
      let part (b : Bool) : (Fin 9 → F) →ₗ[F] ((Fin 3 → Bool) → F) :=
        (LinearMap.funLeft F F (fun w : Fin 3 → Bool => (Fin.cons b w : Fin 4 → Bool))).comp T
      let D := part false - d • part true
      have hker : D.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
        simp [Module.finrank_fintype_fun_eq_card])
      obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hker
      have eq (w : Fin 3 → Bool) :
          T x (Fin.cons false w) = d * T x (Fin.cons true w) := by
        exact sub_eq_zero.mp (congrFun (LinearMap.mem_ker.mp hx) w)
      apply hx0
      apply ha
      apply (mul_eq_zero.mp (show c * (∑ i, a i * x i ^ 2) = 0 from ?_)).resolve_left hc
      rw [← hT x, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin 4 => Bool)),
        Fintype.sum_prod_type, Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro w _
      change (∑ b : Bool, (∏ j, if (Fin.cons b w : Fin 4 → Bool) j then u j else 1) *
        (T x (Fin.cons b w)) ^ 2) = 0
      simp only [Fintype.sum_bool, Fin.prod_univ_succ, Fin.cons_succ, Fin.cons_zero, hd, eq,
        Bool.false_eq_true, if_false, if_true]
      ring
    · intro h v hv
      by_contra hne
      obtain ⟨u, hu, h0, T, hT⟩ := split_certificate a v hne hv
      exact h 1 one_ne_zero u hu 1 (by simpa using h0) T (fun x => by rw [one_mul]; exact hT x)
  have schedule {S : Type} (s₀ : S) (K : S → Subfield ℂ)
      (hc : ∀ s, Countable (K s))
      (step : ∀ (s : S) (b : Fin 10 → ℂ),
        ∃ t : S, K s ≤ K t ∧ ((∀ i, b i ∈ K s) →
          ∃ y : Fin 10 → ℂ, (∀ i, y i ∈ K t) ∧ y ≠ 0 ∧ (∑ i, b i * y i ^ 2) = 0)) :
      ∃ f : ℕ → S, Monotone (K ∘ f) ∧
        ∀ (r : ℕ) (b : Fin 10 → ℂ), (∀ i, b i ∈ K (f r)) →
          ∃ (n : ℕ) (y : Fin 10 → ℂ), (∀ i, y i ∈ K (f n)) ∧ y ≠ 0 ∧
            (∑ i, b i * y i ^ 2) = 0 := by
    classical
    have enum (s : S) : ∃ g : ℕ → (Fin 10 → K s), Function.Surjective g := by
      let _ := hc s
      exact exists_surjective_nat _
    choose g hg using enum
    choose next hn using step
    let task (s : S) (m : ℕ) : Fin 10 → ℂ := fun i => g s m i
    let build : (n : ℕ) → ((m : ℕ) → m < n → S) → S
      | 0, _ => s₀
      | n+1, prev => next (prev n n.lt_succ_self)
          (task (prev n.unpair.1 (Nat.lt_succ_of_le (Nat.unpair_left_le n))) n.unpair.2)
    let f : ℕ → S := fun n => Nat.strongRecOn n (motive := fun _ => S) build
    have hf (n : ℕ) :
        f (n+1) = next (f n) (task (f n.unpair.1) n.unpair.2) := by
      exact Nat.strongRecOn_eq (motive := fun _ => S) build (n+1)
    have hm : Monotone (K ∘ f) := by
      apply monotone_nat_of_le_succ
      intro n
      simp only [Function.comp_apply, hf]
      exact (hn _ _).1
    refine ⟨f, hm, ?_⟩
    intro r b hb
    obtain ⟨m, h⟩ := hg (f r) (fun i => ⟨b i, hb i⟩)
    have ht : task (f r) m = b := by funext i; simp [task, h]
    refine ⟨Nat.pair r m + 1, ?_⟩
    rw [hf, Nat.unpair_pair, ht]
    exact (hn _ _).2 (fun i => hm (Nat.left_le_pair r m) (hb i))
  have at_stage {K : ℕ → Subfield ℂ} (hm : Monotone K) {d : ℕ} (x : Fin d → ℂ)
      (hx : ∀ i, x i ∈ ⨆ n, K n) : ∃ n, ∀ i, x i ∈ K n := by
    choose r hr using fun i => (Subfield.mem_iSup_of_directed hm.directed_le).mp (hx i)
    exact ⟨Finset.univ.sup r, fun i => hm (Finset.le_sup (Finset.mem_univ i)) (hr i)⟩
  have isotropic_universal {F : Type} [Field F] [NeZero (2 : F)] {n : ℕ}
      (b : Fin n → F) (hb : ∀ i, b i ≠ 0) (v : Fin n → F) (hv : v ≠ 0)
      (hz : (∑ i, b i * v i ^ 2) = 0) (d : F) :
      ∃ x : Fin n → F, (∑ i, b i * x i ^ 2) = d := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
    change v k ≠ 0 at hk
    let t := (d - b k) / (2 * b k * v k)
    refine ⟨fun i => t * v i + if i = k then 1 else 0, ?_⟩
    calc
      _ = ∑ i, (t^2 * (b i * v i ^ 2) +
          if i = k then b k + 2 * b k * v k * t else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i = k <;> simp [h] <;> ring
      _ = d := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hz]
        have h : 2 * b k * v k ≠ 0 := mul_ne_zero (mul_ne_zero (NeZero.ne _) (hb k)) hk
        simp [t, mul_div_cancel₀ _ h]
  have kaplansky_normalize {F : Type} [Field F] [NeZero (2 : F)]
      (b : Fin 10 → F) (hb : ∀ x : Fin 10 → F, (∑ i, b i * x i ^ 2) = 0 → x = 0) :
      b 0 ≠ 0 ∧
      let c : Fin 9 → F := fun i => -(b 0)⁻¹ * b i.succ
      (∀ x : Fin 9 → F, (∑ i, c i * x i ^ 2) = 0 → x = 0) ∧
      (∀ x : Fin 9 → F, (∑ i, c i * x i ^ 2) ≠ 1) := by
    have hne (j : Fin 10) : b j ≠ 0 := by
      intro h
      have h0 := hb (Pi.single j 1) (by simp [Pi.single_apply, h, mul_ite])
      simpa using congrFun h0 j
    let c : Fin 9 → F := fun i => -(b 0)⁻¹ * b i.succ
    have miss (x : Fin 9 → F) : (∑ i, c i * x i ^ 2) ≠ 1 := by
      intro he
      have h0 := hb (Fin.cons 1 x) (by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, one_pow, mul_one]
        simp only [c, mul_assoc, ← Finset.mul_sum] at he
        have h := congrArg (fun z => b 0 * z) he
        rw [← mul_assoc, mul_neg, mul_inv_cancel₀ (hne 0), neg_one_mul, mul_one] at h
        exact add_eq_zero_iff_eq_neg.mpr h.symm)
      simpa using congrFun h0 0
    refine ⟨hne 0, ?_, miss⟩
    intro x hx
    by_contra h
    obtain ⟨y, hy⟩ := isotropic_universal c (fun i =>
      mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (hne 0))) (hne _)) x h hx 1
    exact miss y hy
  have greatest {F : Type} [Field F] [NeZero (2 : F)] (a : Fin 9 → F)
      (ha : ∀ x : Fin 9 → F, (∑ i, a i * x i ^ 2) = 0 → x = 0)
      (hb : ∀ b : Fin 10 → F, ∃ y : Fin 10 → F, y ≠ 0 ∧ (∑ i, b i * y i ^ 2) = 0) :
      IsGreatest ({n | ∃ Q : QuadraticForm F (Fin n → F), Q.Anisotropic ∧ Q.Nondegenerate}) 9 := by
    refine ⟨mem_aniso_iff.mpr
      ⟨QuadraticMap.weightedSumSquares F a, fun x hx => ha x ?_⟩, ?_⟩
    · simpa only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul, sq] using hx
    intro n hn
    obtain ⟨Q, hQ⟩ := mem_aniso_iff.mp hn
    by_contra! h
    let e := LinearEquiv.ofFinrankEq (R := F) ((Fin 10 → F) × (Fin (n-10) → F))
      (Fin n → F) (by rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
        Module.finrank_fin_fun]; omega)
    let j := e.toLinearMap.comp (LinearMap.inl F (Fin 10 → F) (Fin (n-10) → F))
    have hj : Function.Injective j := e.injective.comp LinearMap.inl_injective
    let _ : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne _)
    have diag : ∃ b : Fin 10 → F, (Q.comp j).Equivalent (QuadraticMap.weightedSumSquares F b) := by
      obtain ⟨w, hw⟩ := QuadraticForm.equivalent_weightedSumSquares (Q.comp j)
      have he := Module.finrank_fin_fun F (n := 10)
      generalize Module.finrank F (Fin 10 → F) = m at w hw he
      subst m
      exact ⟨w, hw⟩
    obtain ⟨b, ⟨u⟩⟩ := diag
    obtain ⟨y, hy, hy0⟩ := hb b
    have h0 : j (u.symm y) = 0 := hQ _ (by
      change Q.comp j (u.symm y) = 0
      rw [u.symm.map_app]
      simpa only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul, sq] using hy0)
    exact hy (u.symm.toLinearEquiv.map_eq_zero_iff.mp (hj (h0.trans (map_zero j).symm)))
  have union_field (K : ℕ → Subfield ℂ) (hm : Monotone K) (a : Fin 9 → ℂ)
      (ha : ∀ i, a i ∈ K 0)
      (lower : ∀ (n : ℕ) (x : Fin 9 → ℂ), (∀ i, x i ∈ K n) →
        (∑ i, a i * x i ^ 2) = 0 → x = 0)
      (upper : ∀ (r : ℕ) (b : Fin 10 → ℂ), (∀ i, b i ∈ K r) →
        ∃ (n : ℕ) (y : Fin 10 → ℂ), (∀ i, y i ∈ K n) ∧ y ≠ 0 ∧ (∑ i, b i * y i ^ 2) = 0) :
      IsGreatest ({n | ∃ Q : QuadraticForm (↥(⨆ n, K n : Subfield ℂ)) (Fin n → ↥(⨆ n, K n : Subfield ℂ)), Q.Anisotropic ∧ Q.Nondegenerate}) 9 := by
    let E := ⨆ n, K n
    let a' : Fin 9 → E := fun i => ⟨a i, le_iSup K 0 (ha i)⟩
    refine greatest a' ?_ ?_
    · intro x hx
      obtain ⟨n, hn⟩ := at_stage hm (fun i => x i) (fun i => (x i).property)
      have h0 : (fun i => (x i : ℂ)) = 0 := lower n _ hn (by
        simpa only [map_sum, map_mul, map_pow, map_zero, Subfield.subtype_apply, a']
          using congrArg E.subtype hx)
      funext i
      exact Subtype.ext (congrFun h0 i)
    · intro b
      obtain ⟨r, hr⟩ := at_stage hm (fun i => b i) (fun i => (b i).property)
      obtain ⟨n, y, hn, hy, he⟩ := upper r _ hr
      let z : Fin 10 → E := fun i => ⟨y i, le_iSup K n (hn i)⟩
      refine ⟨z, fun hz => hy ?_, E.subtype.injective ?_⟩
      · funext i
        exact congrArg E.subtype (congrFun hz i)
      · rw [map_sum, map_zero]
        simp only [map_mul, map_pow]
        exact he
  have lift_point {K E : Subfield ℂ} (h : K ≤ E) (b : Fin 10 → K) (hb : b 0 ≠ 0)
      (y : Fin 9 → E) (hy : (∑ i, Subfield.inclusion h (-(b 0)⁻¹ * b i.succ) * y i ^ 2) = 1) :
      ∃ z : Fin 10 → ℂ, (∀ i, z i ∈ E) ∧ z ≠ 0 ∧ (∑ i, (b i : ℂ) * z i ^ 2) = 0 := by
    let z : Fin 10 → E := Fin.cons 1 y
    refine ⟨fun i => z i, fun i => (z i).property, ?_, ?_⟩
    · intro hz
      simpa [z] using congrFun hz 0
    have he : (∑ i, Subfield.inclusion h (b i) * z i ^ 2) = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [z, Fin.cons_zero, Fin.cons_succ, one_pow, mul_one]
      simp only [map_mul, map_neg, map_inv₀, mul_assoc, ← Finset.mul_sum] at hy
      have h0 := congrArg (fun w => Subfield.inclusion h (b 0) * w) hy
      rw [← mul_assoc, mul_neg, mul_inv_cancel₀ ((map_ne_zero_iff _ (Subfield.inclusion h).injective).mpr hb),
        neg_one_mul, mul_one] at h0
      exact add_eq_zero_iff_eq_neg.mpr h0.symm
    have hh := congrArg E.subtype he
    rw [map_sum, map_zero] at hh
    simp only [map_mul, map_pow] at hh
    exact hh
  obtain ⟨K₀, hc₀, a₀, hp₀⟩ := seed
  let a : Fin 9 → ℂ := fun i => a₀ i
  let P (K : Subfield ℂ) (a : Fin 9 → K) : Prop :=
    (∀ c : K, c ≠ 0 → ∀ u : Fin 4 → K, (∀ j, u j ≠ 0) →
      ∀ T : (Fin 9 → K) →ₗ[K] ((Fin 4 → Bool) → K),
        ¬ ∀ x, (∑ s : Fin 4 → Bool, (∏ j, if s j then u j else 1) * (T x s) ^ 2) =
          c * ∑ i, a i * x i ^ 2) ∧
    ∀ p q : K, p ≠ 0 → q ≠ 0 →
      IsEmpty (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a) ≃ₐ[K]
        Matrix (Fin 8) (Fin 8) (QuaternionAlgebra K p 0 q))
  let S := {K : Subfield ℂ // Countable K ∧
    ∃ w : Fin 9 → K, (∀ i, (w i : ℂ) = a i) ∧ P K w}
  let s₀ : S := ⟨K₀, hc₀, a₀, fun _ => rfl, hp₀⟩
  have step (s : S) (b : Fin 10 → ℂ) :
      ∃ t : S, s.val ≤ t.val ∧ ((∀ i, b i ∈ s.val) →
        ∃ y : Fin 10 → ℂ, (∀ i, y i ∈ t.val) ∧ y ≠ 0 ∧ (∑ i, b i * y i ^ 2) = 0) := by
    by_cases hb : ∀ i, b i ∈ s.val
    · let B : Fin 10 → s.val := fun i => ⟨b i, hb i⟩
      by_cases h : ∀ x : Fin 10 → s.val, (∑ i, B i * x i ^ 2) = 0 → x = 0
      · obtain ⟨hne, hani, hmiss⟩ := kaplansky_normalize B h
        obtain ⟨hc, w, hw, hp⟩ := s.property
        obtain ⟨E, hE, incl, hp', y, hy⟩ :=
          extend s.val w hp (fun i => -(B 0)⁻¹ * B i.succ) hani hmiss
        exact ⟨⟨E, hE, Subfield.inclusion incl ∘ w, hw, hp'⟩, incl, fun _ =>
          lift_point incl B hne y hy⟩
      · push Not at h
        obtain ⟨x, hx, hx0⟩ := h
        refine ⟨s, le_rfl, fun _ => ⟨fun i => x i, fun i => (x i).property, ?_, ?_⟩⟩
        · intro he
          exact hx0 (funext fun i => Subtype.ext (congrFun he i))
        · have he := congrArg s.val.subtype hx
          rw [map_sum, map_zero] at he
          simp only [map_mul, map_pow] at he
          exact he
    · exact ⟨s, le_rfl, fun h => (hb h).elim⟩
  obtain ⟨f, hm, hu⟩ := schedule s₀ (fun s => s.val) (fun s => s.property.1) step
  let K : ℕ → Subfield ℂ := fun n => (f n).val
  refine ⟨↥(⨆ n, K n : Subfield ℂ), inferInstance, inferInstance, union_field K hm a ?_ ?_ hu⟩
  · obtain ⟨w, hw, _⟩ := (f 0).property.2
    intro i
    rw [← hw i]
    exact (w i).property
  · intro n x hx he
    obtain ⟨w, hw, hp, _⟩ := (f n).property.2
    let v : Fin 9 → K n := fun i => ⟨x i, hx i⟩
    have ani := (split_criterion w).mpr (fun c hc u hu _ _ => hp c hc u hu)
    have hz : (∑ i, w i * v i ^ 2) = 0 := by
      apply (K n).subtype.injective
      rw [map_sum, map_zero]
      simp only [map_mul, map_pow, Subfield.subtype_apply, hw, v]
      exact he
    exact funext fun i => congrArg (K n).subtype (congrFun (ani v hz) i)
