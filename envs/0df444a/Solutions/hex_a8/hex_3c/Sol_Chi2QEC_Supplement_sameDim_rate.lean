-- Prove2me | solution 1 for Chi2QEC.Supplement.sameDim_rate
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:21:45.89816+00:00
-- url     : https://prove2.me/submissions/23874926-eab6-478c-988d-929cdd90fe72

import Mathlib
import Definitions.hex_66.hex_9c.Def_Chi2QEC_SatisfiesKL
import Definitions.hex_4d.hex_e8.Def_Chi2QEC_IsNondegenerate
import Definitions.hex_b7.hex_9f.Def_Chi2QEC_Supplement_rotationError

open Chi2QEC
open Chi2QEC.Supplement

/-- Niu–Chuang–Shapiro, *Hardware-Efficient Bosonic QEC Codes Based on Symmetry Operators*,
arXiv:1709.05302v1, Theorem 2 and its proof, eq. (105), p.16, corrected. Printed: for
nondegenerate `[[n log₂ q, log₂ q, 3]]` codes, `max_q (1/n) = 1/4` is achieved for `q ≥ 4`.

Four clauses, for every `q ≥ 2`:
1. every code `C ≤ (ℂ^q)^{⊗n}` of dimension `q` (one logical qudit, `b = q`, `k = 1`) satisfying
   (23) and nondegenerate for the single-qudit rotation errors (`t = 1`) has `n ≥ 5`;
2. such a code exists with `n = 5`, so the maximum of `1/n` over these codes is `1/5`;
3. the bound (102) at `b = q`, `k = t = 1` forces `n ≥ 4`;
4. at `n = 4` that bound holds if and only if `q ≥ 4`.

**Formalization Note.** The printed theorem is false: by clause 1 no such code has `n = 4`
(quantum Singleton bound), so `1/4` is achieved for no `q`. Clauses 1–2 are the corrected theorem
about codes. Clauses 3–4 are what the printed proof shows about the parameters permitted by
(102), each written as an instance of the sum in (102). -/
theorem solution (q : ℕ) (hq : 2 ≤ q) :
    (∀ (n : ℕ) (C : Submodule ℂ (EuclideanSpace ℂ (QuditIdx n q))),
        Module.finrank ℂ C = q →
        SatisfiesKL C (rotationError n q 1) →
        IsNondegenerate C (rotationError n q 1) → 5 ≤ n) ∧
      (∃ C : Submodule ℂ (EuclideanSpace ℂ (QuditIdx 5 q)),
        Module.finrank ℂ C = q ∧
        SatisfiesKL C (rotationError 5 q 1) ∧
        IsNondegenerate C (rotationError 5 q 1)) ∧
      (∀ n : ℕ,
        (∑ j ∈ Finset.range (1 + 1), n.choose j * (q ^ 2 - 1) ^ j) * q ^ 1 ≤ q ^ n → 4 ≤ n) ∧
      ((∑ j ∈ Finset.range (1 + 1), Nat.choose 4 j * (q ^ 2 - 1) ^ j) * q ^ 1 ≤ q ^ 4 ↔
        4 ≤ q) := by
          have clause1 : (∀ (n : ℕ) (C : Submodule ℂ (EuclideanSpace ℂ (QuditIdx n q))),
                Module.finrank ℂ C = q →
                SatisfiesKL C (rotationError n q 1) →
                IsNondegenerate C (rotationError n q 1) → 5 ≤ n) := by
            intro n C hdim hKL _
            obtain ⟨m, hqdef⟩ : ∃ m, q = m + 2 := ⟨q - 2, by omega⟩
            have : NeZero q := ⟨by omega⟩
            by_contra hn5
            obtain ⟨α, hα⟩ := hKL
            let ψ : Fin q → ℂ := fun t => Complex.exp (2 * Real.pi * Complex.I * ((t : ℕ) : ℂ) / (q : ℂ))
            have hq0 : (q : ℂ) ≠ 0 := by rw [hqdef]; exact_mod_cast (by omega : m + 2 ≠ 0)
            have Pmod : ∀ N : ℕ, Complex.exp (2 * Real.pi * Complex.I * (N : ℂ) / (q : ℂ)) =
                Complex.exp (2 * Real.pi * Complex.I * ((N % q : ℕ) : ℂ) / (q : ℂ)) := by
              intro N
              conv_lhs => rw [← Nat.mod_add_div N q]
              push_cast
              rw [show 2 * Real.pi * Complex.I * ((N % q : ℕ) + (q : ℂ) * (N / q : ℕ)) / (q : ℂ) =
                2 * Real.pi * Complex.I * ((N % q : ℕ) : ℂ) / (q : ℂ) + ((N / q : ℕ) : ℂ) * (2 * Real.pi * Complex.I) by
                  field_simp]
              rw [Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
            have P1 : ∀ s t : Fin q, ψ (s + t) = ψ s * ψ t := by
              intro s t
              simp only [ψ]
              rw [← Complex.exp_add, Fin.val_add, Pmod ((s:ℕ) + (t:ℕ)) |>.symm]
              congr 1; push_cast; ring
            have P2 : ∀ b y : Fin q, Complex.exp (2 * Real.pi * Complex.I * (((b : ℕ) * (y : ℕ) : ℕ) : ℂ) / (q : ℂ)) = ψ (b * y) := by
              intro b y
              simp only [ψ, Fin.val_mul]
              exact Pmod _
            have P0 : ψ 0 = 1 := by simp [ψ]
            have Ppow : ∀ c t : Fin q, ψ (c * t) = (ψ c) ^ (t : ℕ) := by
              intro c t
              rw [← P2, ← Complex.exp_nat_mul]
              congr 1; push_cast; ring
            have P3 : ∀ c : Fin q, ∑ t : Fin q, ψ (c * t) = if c = 0 then (q : ℂ) else 0 := by
              intro c
              split_ifs with hc
              · subst hc; simp [P0]
              · simp_rw [Ppow]
                rw [Fin.sum_univ_eq_sum_range (fun i => ψ c ^ i)]
                have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / q)) q :=
                  Complex.isPrimitiveRoot_exp q (by simp [hqdef])
                have hψc : ψ c = Complex.exp (2 * Real.pi * Complex.I / q) ^ (c : ℕ) := by
                  simp only [ψ]; rw [← Complex.exp_nat_mul]; congr 1; ring
                have hne : ψ c ≠ 1 := by
                  rw [hψc]
                  apply hprim.pow_ne_one_of_pos_of_lt
                  · intro h; exact hc (Fin.ext h)
                  · exact c.isLt
                have hpow : ψ c ^ q = 1 := by
                  rw [hψc, ← pow_mul, Nat.mul_comm, pow_mul, hprim.pow_eq_one, one_pow]
                rw [geom_sum_eq hne, hpow, sub_self, zero_div]
            have P4 : ∀ (n : ℕ) (e : Fin n → Fin q × Fin q) (v : (Fin n → Fin q) → ℂ) (x : Fin n → Fin q),
                (Matrix.mulVec (weylError n q e) v) x = (∏ ℓ, ψ ((e ℓ).2 * (x ℓ - (e ℓ).1))) * v (fun ℓ => x ℓ - (e ℓ).1) := by
              intro n e v x
              simp only [Matrix.mulVec, dotProduct, weylError]
              rw [Finset.sum_eq_single (fun ℓ => x ℓ - (e ℓ).1)]
              · congr 1
                apply Finset.prod_congr rfl
                intro ℓ _
                rw [if_pos (by simp), P2]
              · intro y _ hy
                have : ∃ ℓ, ¬ x ℓ = y ℓ + (e ℓ).1 := by
                  by_contra hc; push Not at hc
                  exact hy (funext fun ℓ => by rw [hc ℓ]; simp)
                obtain ⟨ℓ, hℓ⟩ := this
                rw [Finset.prod_eq_zero (Finset.mem_univ ℓ) (if_neg hℓ), zero_mul]
              · simp
            have Pconj : ∀ t : Fin q, (starRingEnd ℂ) (ψ t) = ψ (-t) := by
              intro t
              have h1 : ψ (-t) * ψ t = 1 := by rw [← P1, neg_add_cancel, P0]
              have h2 : (starRingEnd ℂ) (ψ t) * ψ t = 1 := by
                rw [Complex.conj_mul', Complex.norm_exp]
                simp
              exact mul_right_cancel₀ (left_ne_zero_of_mul_eq_one h1 |> fun _ => by
                intro h; rw [h, mul_zero] at h1; exact zero_ne_one h1) (h2.trans h1.symm)
            have hip : ∀ f g : EuclideanSpace ℂ (QuditIdx n q), inner ℂ f g = ∑ x, (starRingEnd ℂ) (f x) * g x := by
              intro f g; simp [PiLp.inner_apply, mul_comm]
            have hwt : ∀ (ℓ : Fin n) (p : Fin q × Fin q), errorWeight (Pi.single ℓ p : Fin n → Fin q × Fin q) ≤ 1 := by
              intro ℓ p
              unfold errorWeight
              calc _ ≤ ({ℓ} : Finset (Fin n)).card := Finset.card_le_card (by
                      intro a ha
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
                      by_contra hne
                      rw [Finset.mem_singleton] at hne
                      simp [hne] at ha)
                _ = 1 := Finset.card_singleton ℓ
            have hinv : ∀ c : Fin q, ψ (-c) * ψ c = 1 := by intro c; rw [← P1, neg_add_cancel, P0]
            have step : ∀ (ℓ0 ℓ1 : Fin n) (D : Fin n → Fin q),
                (∀ ℓ, ℓ ≠ ℓ0 → ℓ ≠ ℓ1 → D ℓ = 0) → ∀ b0 b1 : Fin q, ∃ κ : ℂ, ∀ u ∈ C, ∀ v ∈ C,
                  ∑ x, ψ (b0 * x ℓ0) * ψ (b1 * x ℓ1) * ((starRingEnd ℂ) (u x) * v (x + D)) =
                    κ * inner ℂ u v := by
              intro ℓ0 ℓ1 D hD b0 b1
              set D0 : Fin n → Fin q := Pi.single ℓ0 (D ℓ0) with hD0
              set D1 : Fin n → Fin q := D - D0 with hD1
              have hD1z : ∀ ℓ, ℓ ≠ ℓ1 → D1 ℓ = 0 := by
                intro ℓ hℓ; simp only [hD1, hD0, Pi.sub_apply, Pi.single_apply]
                split_ifs with h
                · subst h; simp
                · rw [hD ℓ h hℓ, sub_zero]
              have hD01 : D0 + D1 = D := by simp [hD1]
              set e : Fin n → Fin q × Fin q := Pi.single ℓ0 (D ℓ0, -b0) with he
              set e' : Fin n → Fin q × Fin q := Pi.single ℓ1 (-(D1 ℓ1), b1) with he'
              refine ⟨α ⟨e, hwt _ _⟩ ⟨e', hwt _ _⟩ * ψ (-(b1 * D ℓ1)), fun u hu v hv => ?_⟩
              have h := hα ⟨e, hwt _ _⟩ ⟨e', hwt _ _⟩ u hu v hv
              rw [hip, hip] at h
              have hWe : ∀ x, (Matrix.toEuclideanLin (rotationError n q 1 ⟨e, hwt _ _⟩) u) x =
                  ψ (-b0 * (x ℓ0 - D ℓ0)) * u (x - D0) := by
                intro x
                show (Matrix.mulVec (weylError n q e) u.ofLp) x = _
                rw [P4]
                congr 1
                · rw [Finset.prod_eq_single ℓ0]
                  · simp [he]
                  · intro ℓ _ hℓ; simp [he, hℓ, P0]
                  · simp
                · refine congrArg u.ofLp (funext fun ℓ => ?_); simp only [he, hD0, Pi.single_apply, Pi.sub_apply]; split_ifs <;> simp
              have hWe' : ∀ x, (Matrix.toEuclideanLin (rotationError n q 1 ⟨e', hwt _ _⟩) v) x =
                  ψ (b1 * (x ℓ1 + D1 ℓ1)) * v (x + D1) := by
                intro x
                show (Matrix.mulVec (weylError n q e') v.ofLp) x = _
                rw [P4]
                congr 1
                · rw [Finset.prod_eq_single ℓ1]
                  · simp [he']
                  · intro ℓ _ hℓ; simp [he', hℓ, P0]
                  · simp
                · refine congrArg v.ofLp (funext fun ℓ => ?_); simp only [he', Pi.single_apply, Pi.add_apply]; split_ifs with h
                  · subst h; simp
                  · simp [hD1z ℓ h]
              simp only [hWe, hWe'] at h
              rw [← Equiv.sum_comp (Equiv.addRight D0)] at h
              simp only [Equiv.coe_addRight, add_sub_cancel_right] at h
              rw [hip u v, mul_comm (α _ _) _, mul_assoc, ← h, Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => ?_
              have h1 : (y + D0) ℓ0 - D ℓ0 = y ℓ0 := by simp [hD0]
              have h2 : (y + D0) ℓ1 + D1 ℓ1 = y ℓ1 + D ℓ1 := by
                rw [← hD01]; simp only [Pi.add_apply]; abel
              rw [h1, h2, add_assoc, hD01, map_mul, Pconj, mul_add, P1]
              rw [neg_mul, neg_neg]
              linear_combination (-1 : ℂ) * (ψ (b0 * y ℓ0) * ψ (b1 * y ℓ1) * ((starRingEnd ℂ) (u y) * v (y + D))) *
                hinv (b1 * D ℓ1)
            have hind : ∀ (t0 t1 : Fin q), ((if t0 = 0 ∧ t1 = 0 then 1 else 0 : ℂ)) =
                ((q:ℂ)⁻¹)^2 * ∑ b0 : Fin q, ∑ b1 : Fin q, ψ (b0 * t0) * ψ (b1 * t1) := by
              intro t0 t1
              rw [← Finset.sum_mul_sum]
              have e0 : ∑ b : Fin q, ψ (b * t0) = ∑ b : Fin q, ψ (t0 * b) :=
                Finset.sum_congr rfl fun b _ => by rw [mul_comm]
              have e1 : ∑ b : Fin q, ψ (b * t1) = ∑ b : Fin q, ψ (t1 * b) :=
                Finset.sum_congr rfl fun b _ => by rw [mul_comm]
              rw [e0, e1, P3, P3]
              by_cases h0 : t0 = 0 <;> by_cases h1 : t1 = 0 <;> simp [h0, h1] <;> field_simp
            have Good : ∀ (ℓ0 ℓ1 : Fin n) (s0 s1 : Fin q) (D : Fin n → Fin q),
                (∀ ℓ, ℓ ≠ ℓ0 → ℓ ≠ ℓ1 → D ℓ = 0) → ∃ κ : ℂ, ∀ u ∈ C, ∀ v ∈ C,
                ∑ x, (if x ℓ0 = s0 ∧ x ℓ1 = s1 then (starRingEnd ℂ) (u x) * v (x + D) else 0) =
                  κ * inner ℂ u v := by
              intro ℓ0 ℓ1 s0 s1 D hD
              choose κ hκ using step ℓ0 ℓ1 D hD
              refine ⟨((q:ℂ)⁻¹)^2 * ∑ b0, ∑ b1, ψ (-(b0 * s0)) * ψ (-(b1 * s1)) * κ b0 b1,
                fun u hu v hv => ?_⟩
              calc _ = ∑ x, ∑ b0, ∑ b1, ((q:ℂ)⁻¹)^2 * (ψ (-(b0 * s0)) * ψ (-(b1 * s1))) *
                    (ψ (b0 * x ℓ0) * ψ (b1 * x ℓ1) * ((starRingEnd ℂ) (u x) * v (x + D))) := by
                    refine Finset.sum_congr rfl fun x _ => ?_
                    have h := hind (x ℓ0 - s0) (x ℓ1 - s1)
                    simp only [sub_eq_zero] at h
                    rw [show (if x ℓ0 = s0 ∧ x ℓ1 = s1 then (starRingEnd ℂ) (u x) * v (x + D) else 0) =
                        (if x ℓ0 = s0 ∧ x ℓ1 = s1 then (1:ℂ) else 0) * ((starRingEnd ℂ) (u x) * v (x + D))
                        by split_ifs <;> simp, h, Finset.mul_sum, Finset.sum_mul]
                    refine Finset.sum_congr rfl fun b0 _ => ?_
                    rw [Finset.mul_sum, Finset.sum_mul]
                    refine Finset.sum_congr rfl fun b1 _ => ?_
                    rw [mul_sub, mul_sub, sub_eq_add_neg, sub_eq_add_neg, P1, P1]
                    ring
                _ = ∑ b0, ∑ b1, ((q:ℂ)⁻¹)^2 * (ψ (-(b0 * s0)) * ψ (-(b1 * s1))) *
                    ∑ x, (ψ (b0 * x ℓ0) * ψ (b1 * x ℓ1) * ((starRingEnd ℂ) (u x) * v (x + D))) := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun b0 _ => ?_
                    rw [Finset.sum_comm]
                    simp only [Finset.mul_sum]
                _ = ∑ b0, ∑ b1, ((q:ℂ)⁻¹)^2 * (ψ (-(b0 * s0)) * ψ (-(b1 * s1))) *
                    (κ b0 b1 * inner ℂ u v) := by simp only [hκ _ _ u hu v hv]
                _ = _ := by
                    simp only [Finset.mul_sum, Finset.sum_mul]
                    refine Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun b1 _ => ?_
                    ring
            have G4 : ∀ {α β : Type} [Fintype α] [Fintype β] (U V : α → β → ℂ),
                (∀ a a', ∑ b, (starRingEnd ℂ) (U a b) * V a' b = 0) →
                (∀ b b', ∑ a, (starRingEnd ℂ) (U a b) * U a b' = ∑ a, (starRingEnd ℂ) (V a b) * V a b') →
                ∀ a b, U a b = 0 := by
              intro α β _ _ U V hi hii
              set σ : β → β → ℂ := fun b b' => ∑ a, (starRingEnd ℂ) (U a b) * U a b' with hσ
              have hS : ∑ b, ∑ b', σ b b' * (starRingEnd ℂ) (σ b b') = 0 := by
                have e1 : ∑ b, ∑ b', σ b b' * (starRingEnd ℂ) (σ b b') =
                    ∑ b, ∑ b', σ b b' * (starRingEnd ℂ) (∑ a, (starRingEnd ℂ) (V a b) * V a b') := by
                  simp only [hσ, hii]
                rw [e1]
                simp only [hσ, map_sum, map_mul, Complex.conj_conj, Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                apply Finset.sum_eq_zero; intro y _
                rw [Finset.sum_comm]
                apply Finset.sum_eq_zero; intro x1 _
                rw [Finset.sum_comm]
                apply Finset.sum_eq_zero; intro i _
                calc _ = (∑ x, (starRingEnd ℂ) (U i x) * V x1 x) * (U i y * (starRingEnd ℂ) (V x1 y)) := by
                        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intros; ring
                  _ = 0 := by rw [hi i x1, zero_mul]
              have hnn : ∀ b b', σ b b' * (starRingEnd ℂ) (σ b b') = ((Complex.normSq (σ b b') : ℝ) : ℂ) := by
                intro b b'; rw [Complex.mul_conj]
              simp only [hnn] at hS
              have hS' : ∑ b, ∑ b', Complex.normSq (σ b b') = 0 := by exact_mod_cast hS
              have hz : ∀ b b', σ b b' = 0 := by
                intro b b'
                have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => Finset.sum_nonneg
                  (fun b' _ => Complex.normSq_nonneg (σ b b')))).1 hS' b (Finset.mem_univ _)
                have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun b' _ =>
                  Complex.normSq_nonneg (σ b b'))).1 h1 b' (Finset.mem_univ _)
                exact Complex.normSq_eq_zero.1 h2
              intro a b
              have h3 : ∑ a, ((Complex.normSq (U a b) : ℝ) : ℂ) = 0 := by
                rw [← hz b b]; simp only [hσ]
                apply Finset.sum_congr rfl; intro x _
                rw [mul_comm, Complex.mul_conj]
              have h4 : ∑ a, Complex.normSq (U a b) = 0 := by exact_mod_cast h3
              exact Complex.normSq_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
                Complex.normSq_nonneg (U a b))).1 h4 a (Finset.mem_univ _))
            obtain ⟨u, hu, v, hv, huv, huu, hvv⟩ : ∃ u ∈ C, ∃ v ∈ C, inner ℂ u v = 0 ∧
                inner ℂ u u = 1 ∧ inner ℂ v v = 1 := by
              let B := stdOrthonormalBasis ℂ C
              have hlt : 1 < Module.finrank ℂ C := by omega
              refine ⟨(B ⟨0, by omega⟩ : EuclideanSpace ℂ (QuditIdx n q)), (B _).2,
                (B ⟨1, hlt⟩ : EuclideanSpace ℂ (QuditIdx n q)), (B _).2, ?_, ?_, ?_⟩
              · rw [← Submodule.coe_inner]; exact B.orthonormal.2 (by simp [Fin.ext_iff])
              · rw [inner_self_eq_norm_sq_to_K, ← Submodule.coe_norm, B.orthonormal.1]; simp
              · rw [inner_self_eq_norm_sq_to_K, ← Submodule.coe_norm, B.orthonormal.1]; simp
            have hnz : ∀ w : EuclideanSpace ℂ (QuditIdx n q), inner ℂ w w = 1 → ∃ x, w x ≠ 0 := by
              intro w hw
              by_contra h
              push Not at h
              rw [hip] at hw
              simp [h] at hw
            obtain ⟨xu, hxu⟩ := hnz u huu
            obtain ⟨xv, hxv⟩ := hnz v hvv
            rcases (by omega : n = 0 ∨ (1 ≤ n ∧ n ≤ 2) ∨ (3 ≤ n ∧ n ≤ 4)) with h0 | ⟨h1, h2⟩ | ⟨h3, h4⟩
            · subst h0
              have hx : xv = xu := Subsingleton.elim _ _
              rw [hx] at hxv
              rw [hip, Finset.sum_eq_single xu (fun y _ hy => (hy (Subsingleton.elim _ _)).elim)
                (fun h => (h (Finset.mem_univ _)).elim)] at huv
              exact mul_ne_zero (by simpa using hxu) hxv huv
            · set ℓ0 : Fin n := ⟨0, by omega⟩ with hℓ0
              set ℓ1 : Fin n := ⟨n - 1, by omega⟩ with hℓ1
              have hcov : ∀ ℓ : Fin n, ℓ = ℓ0 ∨ ℓ = ℓ1 := by
                intro ℓ; have := ℓ.2; simp only [hℓ0, hℓ1, Fin.ext_iff]; omega
              obtain ⟨κ, hκ⟩ := Good ℓ0 ℓ1 (xu ℓ0) (xu ℓ1) (xv - xu)
                (fun ℓ h0 h1 => ((hcov ℓ).elim h0 h1).elim)
              have h := hκ u hu v hv
              rw [huv, mul_zero, Finset.sum_eq_single xu] at h
              · rw [if_pos ⟨rfl, rfl⟩, add_sub_cancel] at h
                exact mul_ne_zero (by simpa using hxu) hxv h
              · intro y _ hy
                rw [if_neg]
                rintro ⟨e0, e1⟩
                apply hy; funext ℓ; rcases hcov ℓ with rfl | rfl <;> assumption
              · simp
            · set ℓ0 : Fin n := ⟨0, by omega⟩ with hℓ0
              set ℓ1 : Fin n := ⟨1, by omega⟩ with hℓ1
              set ℓ2 : Fin n := ⟨2, by omega⟩ with hℓ2
              set ℓ3 : Fin n := ⟨n - 1, by omega⟩ with hℓ3
              have hA : ∀ ℓ : Fin n, ℓ.val < 2 → ℓ = ℓ0 ∨ ℓ = ℓ1 := by
                intro ℓ h; simp only [hℓ0, hℓ1, Fin.ext_iff]; omega
              have hB : ∀ ℓ : Fin n, ¬ ℓ.val < 2 → ℓ = ℓ2 ∨ ℓ = ℓ3 := by
                intro ℓ h; have := ℓ.2; simp only [hℓ2, hℓ3, Fin.ext_iff]; omega
              have p0 : ℓ0.val < 2 := by simp [hℓ0]
              have p1 : ℓ1.val < 2 := by simp [hℓ1]
              have p2 : ¬ ℓ2.val < 2 := by simp [hℓ2]
              have p3 : ¬ ℓ3.val < 2 := by simp only [hℓ3]; omega
              set e := Equiv.piEquivPiSubtypeProd (fun ℓ : Fin n => ℓ.val < 2) (fun _ => Fin q) with he
              have hsum : ∀ F : (Fin n → Fin q) → ℂ, ∑ x, F x = ∑ a, ∑ b, F (e.symm (a, b)) := by
                intro F; rw [← Equiv.sum_comp e.symm F, Fintype.sum_prod_type]
              have hadd : ∀ a b a' b', e.symm (a, b) + e.symm (a', b') = e.symm (a + a', b + b') := by
                intro a b a' b'; funext ℓ
                simp only [he, Pi.add_apply, Equiv.piEquivPiSubtypeProd_symm_apply]; split_ifs <;> rfl
              have heA : ∀ a b (ℓ : Fin n) (h : ℓ.val < 2), e.symm (a, b) ℓ = a ⟨ℓ, h⟩ := by
                intro a b ℓ h; simp [he, Equiv.piEquivPiSubtypeProd_symm_apply, h]
              have heB : ∀ a b (ℓ : Fin n) (h : ¬ ℓ.val < 2), e.symm (a, b) ℓ = b ⟨ℓ, h⟩ := by
                intro a b ℓ h; simp [he, Equiv.piEquivPiSubtypeProd_symm_apply, h]
              have condA : ∀ a0 a b, (e.symm (a0, b) ℓ0 = a ⟨ℓ0, p0⟩ ∧ e.symm (a0, b) ℓ1 = a ⟨ℓ1, p1⟩) ↔
                  a0 = a := by
                intro a0 a b
                rw [heA _ _ _ p0, heA _ _ _ p1]
                constructor
                · rintro ⟨e0, e1⟩; funext ⟨ℓ, hℓ⟩; rcases hA ℓ hℓ with rfl | rfl
                  · exact e0
                  · exact e1
                · rintro rfl; exact ⟨rfl, rfl⟩
              have condB : ∀ b0 a b, (e.symm (a, b0) ℓ2 = b ⟨ℓ2, p2⟩ ∧ e.symm (a, b0) ℓ3 = b ⟨ℓ3, p3⟩) ↔
                  b0 = b := by
                intro b0 a b
                rw [heB _ _ _ p2, heB _ _ _ p3]
                constructor
                · rintro ⟨e0, e1⟩; funext ⟨ℓ, hℓ⟩; rcases hB ℓ hℓ with rfl | rfl
                  · exact e0
                  · exact e1
                · rintro rfl; exact ⟨rfl, rfl⟩
              set U : _ → _ → ℂ := fun a b => u (e.symm (a, b)) with hU
              set V : _ → _ → ℂ := fun a b => v (e.symm (a, b)) with hV
              have hi : ∀ a a', ∑ b, (starRingEnd ℂ) (U a b) * V a' b = 0 := by
                intro a a'
                obtain ⟨κ, hκ⟩ := Good ℓ0 ℓ1 (a ⟨ℓ0, p0⟩) (a ⟨ℓ1, p1⟩) (e.symm (a' - a, 0)) (by
                  intro ℓ h0 h1
                  have : ¬ ℓ.val < 2 := fun h => (hA ℓ h).elim h0 h1
                  rw [heB _ _ _ this]; rfl)
                have h := hκ u hu v hv
                rw [huv, mul_zero, hsum] at h
                simp only [condA] at h
                rw [Finset.sum_eq_single a (fun a0 _ h => Finset.sum_eq_zero fun b _ => if_neg h)
                  (fun h => (h (Finset.mem_univ _)).elim)] at h
                simp only [if_true, hadd, add_sub_cancel, add_zero] at h
                exact h
              have hii : ∀ b b', ∑ a, (starRingEnd ℂ) (U a b) * U a b' =
                  ∑ a, (starRingEnd ℂ) (V a b) * V a b' := by
                intro b b'
                obtain ⟨κ, hκ⟩ := Good ℓ2 ℓ3 (b ⟨ℓ2, p2⟩) (b ⟨ℓ3, p3⟩) (e.symm (0, b' - b)) (by
                  intro ℓ h0 h1
                  have : ℓ.val < 2 := by by_contra h; exact (hB ℓ h).elim h0 h1
                  rw [heA _ _ _ this]; rfl)
                have hu' := hκ u hu u hu
                have hv' := hκ v hv v hv
                rw [huu, hsum, Finset.sum_comm] at hu'
                rw [hvv, hsum, Finset.sum_comm] at hv'
                simp only [condB] at hu' hv'
                rw [Finset.sum_eq_single b (fun a0 _ h => Finset.sum_eq_zero fun b _ => if_neg h)
                  (fun h => (h (Finset.mem_univ _)).elim)] at hu' hv'
                simp only [if_true, hadd, add_sub_cancel, add_zero] at hu' hv'
                rw [hU, hV]; exact hu'.trans hv'.symm
              have hz := G4 U V hi hii (e xu).1 (e xu).2
              simp only [hU, Prod.mk.eta, Equiv.symm_apply_apply] at hz
              exact hxu hz
          have clause2 : (∃ C : Submodule ℂ (EuclideanSpace ℂ (QuditIdx 5 q)),
                Module.finrank ℂ C = q ∧
                SatisfiesKL C (rotationError 5 q 1) ∧
                IsNondegenerate C (rotationError 5 q 1)) := by
            obtain ⟨m, rfl⟩ : ∃ m, q = m + 2 := ⟨q - 2, by omega⟩
            have comb : ∀ (A B : Fin 5 → Fin (m+2)) (D : Fin (m+2)) (i j : Fin 5),
                (∀ k, k ≠ i → k ≠ j → A k = 0 ∧ B k = 0) →
                (∀ k : Fin 5, B k = A (k - 1) + A (k + 1) - D) → A = 0 ∧ B = 0 ∧ D = 0 := by
              intro A B D i j hS h
              have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
              have e1 : (0:Fin 5) - 1 = 4 := by decide
              have e2 : (1:Fin 5) - 1 = 0 := by decide
              have e3 : (2:Fin 5) - 1 = 1 := by decide
              have e4 : (3:Fin 5) - 1 = 2 := by decide
              have e5 : (4:Fin 5) - 1 = 3 := by decide
              have f1 : (0:Fin 5) + 1 = 1 := by decide
              have f2 : (1:Fin 5) + 1 = 2 := by decide
              have f3 : (2:Fin 5) + 1 = 3 := by decide
              have f4 : (3:Fin 5) + 1 = 4 := by decide
              have f5 : (4:Fin 5) + 1 = 0 := by decide
              rw [e1, f1] at h0; rw [e2, f2] at h1; rw [e3, f3] at h2; rw [e4, f4] at h3; rw [e5, f5] at h4
              have t : ∀ k, k = i ∨ k = j ∨ (A k = 0 ∧ B k = 0) := by
                intro k; by_cases a : k = i; · exact Or.inl a
                by_cases b : k = j; · exact Or.inr (Or.inl b)
                exact Or.inr (Or.inr (hS k a b))
              have t0 := t 0; have t1 := t 1; have t2 := t 2; have t3 := t 3; have t4 := t 4
              have key : A 0 = 0 ∧ A 1 = 0 ∧ A 2 = 0 ∧ A 3 = 0 ∧ A 4 = 0 ∧ B 0 = 0 ∧ B 1 = 0 ∧ B 2 = 0 ∧
                  B 3 = 0 ∧ B 4 = 0 ∧ D = 0 := by
                fin_cases i <;> fin_cases j <;> simp at t0 t1 t2 t3 t4 <;> grind
              refine ⟨?_, ?_, key.2.2.2.2.2.2.2.2.2.2⟩ <;> funext k <;> fin_cases k <;> simp [key]
            have G1 : ∀ {ι κ K : Type} [Fintype ι] [DecidableEq ι] [Fintype K]
                (c : K → EuclideanSpace ℂ ι) (E : κ → Matrix ι ι ℂ) (α : κ → κ → ℂ),
                (∀ h j k l, inner ℂ (Matrix.toEuclideanLin (E h) (c k)) (Matrix.toEuclideanLin (E j) (c l))
                    = α h j * inner ℂ (c k) (c l)) →
                ∀ h j, ∀ u ∈ Submodule.span ℂ (Set.range c), ∀ v ∈ Submodule.span ℂ (Set.range c),
                  inner ℂ (Matrix.toEuclideanLin (E h) u) (Matrix.toEuclideanLin (E j) v) = α h j * inner ℂ u v := by
              intro ι κ K _ _ _ c E α hb h j u hu v hv
              rw [Submodule.mem_span_range_iff_exists_fun] at hu hv
              obtain ⟨a, rfl⟩ := hu
              obtain ⟨b, rfl⟩ := hv
              simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right, hb,
                Finset.mul_sum]
              apply Finset.sum_congr rfl; intro k _; apply Finset.sum_congr rfl; intro l _; ring
            have G2 : ∀ {ι K : Type} [Fintype ι] [Fintype K] (c : K → EuclideanSpace ℂ ι),
                (∀ k, c k ≠ 0) → (∀ k l, k ≠ l → inner ℂ (c k) (c l) = 0) →
                Module.finrank ℂ (Submodule.span ℂ (Set.range c)) = Fintype.card K := by
              intro ι K _ _ c h0 horth
              exact finrank_span_eq_card (linearIndependent_of_ne_zero_of_inner_eq_zero h0 horth)
            have G3 : ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
                (C : Submodule ℂ (EuclideanSpace ℂ ι)) (E : κ → Matrix ι ι ℂ),
                (∀ h j, ∀ u ∈ C, ∀ v ∈ C,
                  inner ℂ (Matrix.toEuclideanLin (E h) u) (Matrix.toEuclideanLin (E j) v) =
                    (if h = j then 1 else 0) * inner ℂ u v) → IsNondegenerate C E := by
              intro ι κ _ _ _ _ C E hKL ψ hψ hn
              have : (Matrix.of fun a b => inner ℂ (Matrix.toEuclideanLin (E a) ψ)
                  (Matrix.toEuclideanLin (E b) ψ) : Matrix κ κ ℂ) = 1 := by
                ext a b
                rw [Matrix.of_apply, hKL a b ψ hψ ψ hψ, inner_self_eq_norm_sq_to_K, hn, Matrix.one_apply]
                simp
              rw [this, Matrix.det_one]; exact one_ne_zero
            let _ : CommRing (Fin (m+2)) := Fin.instCommRing (m+2)
            set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((m+2 : ℕ) : ℂ)) with hωdef
            have hω : IsPrimitiveRoot ω (m+2) := Complex.isPrimitiveRoot_exp (m+2) (by omega)
            let χ : Fin (m+2) → ℂ := fun t => ω ^ t.val
            have hmod : ∀ n : ℕ, ω ^ (n % (m+2)) = ω ^ n := by
              intro n
              conv_rhs => rw [← Nat.mod_add_div n (m+2), pow_add, pow_mul, hω.pow_eq_one, one_pow, mul_one]
            have χadd : ∀ s t, χ (s + t) = χ s * χ t := by
              intro s t; simp only [χ, Fin.val_add, hmod, pow_add]
            have χ0 : χ 0 = 1 := by simp [χ]
            have χneg : ∀ s, χ (-s) * χ s = 1 := by intro s; rw [← χadd, neg_add_cancel, χ0]
            have hnorm : ‖ω‖ = 1 := hω.norm'_eq_one (by omega)
            have χconj : ∀ s, (starRingEnd ℂ) (χ s) = χ (-s) := by
              intro s
              have h1 : (starRingEnd ℂ) (χ s) * χ s = 1 := by
                simp only [χ, map_pow, ← mul_pow, Complex.conj_mul', hnorm]; simp
              linear_combination (χ (-s)) * h1 - (starRingEnd ℂ) (χ s) * χneg s
            have χsum : ∀ c : Fin (m+2), c ≠ 0 → ∑ t, χ (c * t) = 0 := by
              intro c hc
              have hne : χ c ≠ 1 := hω.pow_ne_one_of_pos_of_lt
                (Fin.val_ne_zero_iff.mpr hc) c.isLt
              have hS : ∑ t, χ (c * t) = χ c * ∑ t, χ (c * t) := by
                rw [Finset.mul_sum]
                rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin (m+2))) (fun t => χ (c * t))]
                refine Finset.sum_congr rfl fun t _ => ?_
                simp only [Equiv.coe_addRight, mul_add, mul_one, χadd, mul_comm]
              have : (1 - χ c) * ∑ t, χ (c * t) = 0 := by linear_combination hS
              rcases mul_eq_zero.mp this with h | h
              · exact absurd (sub_eq_zero.mp h).symm hne
              · exact h
            have bigsum : ∀ (c : Fin 5 → Fin (m+2)) (K : Fin (m+2)), (∃ i, c i ≠ 0) →
                ∑ x : Fin 5 → Fin (m+2), χ (∑ i, c i * x i + K) = 0 := by
              rintro c K ⟨i, hi⟩
              have : ∀ x : Fin 5 → Fin (m+2), χ (∑ i, c i * x i + K) = χ K * ∏ i, χ (c i * x i) := by
                intro x; rw [χadd, mul_comm]; congr 1
                simp only [Fin.sum_univ_five, Fin.prod_univ_five, χadd]
              simp_rw [this, ← Finset.mul_sum]
              rw [← Fintype.prod_sum (fun (i : Fin 5) (t : Fin (m+2)) => χ (c i * t))]
              rw [Finset.prod_eq_zero (Finset.mem_univ i) (χsum _ hi), mul_zero]
            have hexp : ∀ n : ℕ, Complex.exp (2 * Real.pi * Complex.I * ((n : ℕ) : ℂ) / ((m+2 : ℕ) : ℂ)) = ω ^ n := by
              intro n; rw [hωdef, ← Complex.exp_nat_mul]; congr 1; ring
            have χmul : ∀ b y : Fin (m+2), ω ^ (b.val * y.val) = χ (b * y) := by
              intro b y; simp only [χ, Fin.val_mul, hmod]
            have act : ∀ (e : Fin 5 → Fin (m+2) × Fin (m+2)) (v : EuclideanSpace ℂ (QuditIdx 5 (m+2)))
                (x : QuditIdx 5 (m+2)),
                (Matrix.toEuclideanLin (weylError 5 (m+2) e) v) x
                  = χ (∑ ℓ, (e ℓ).2 * (x ℓ - (e ℓ).1)) * v (x - fun ℓ => (e ℓ).1) := by
              intro e v x
              rw [Matrix.toEuclideanLin_apply]
              simp only [PiLp.toLp_apply, Matrix.mulVec, dotProduct, weylError]
              rw [Finset.sum_eq_single (x - fun ℓ => (e ℓ).1)]
              · congr 1
                rw [Finset.prod_congr rfl (fun ℓ _ => if_pos (by simp))]
                simp only [hexp, χmul, Pi.sub_apply]
                simp only [Fin.sum_univ_five, Fin.prod_univ_five, χadd]
              · intro y _ hy
                obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ¬ x ℓ = y ℓ + (e ℓ).1 := by
                  by_contra h; push Not at h; apply hy; funext ℓ; simp [h ℓ]
                rw [Finset.prod_eq_zero (Finset.mem_univ ℓ) (if_neg hℓ), zero_mul]
              · simp

            let F : (Fin 5 → Fin (m+2)) → Fin (m+2) := fun y =>
              y 0 * y 1 + y 1 * y 2 + y 2 * y 3 + y 3 * y 4 + y 4 * y 0
            let G : (Fin 5 → Fin (m+2) × Fin (m+2)) → Fin (m+2) → (Fin 5 → Fin (m+2)) → Fin (m+2) :=
              fun e k x => ∑ ℓ, (e ℓ).2 * (x ℓ - (e ℓ).1) +
                (F (fun ℓ => x ℓ - (e ℓ).1) + k * ∑ ℓ, (x ℓ - (e ℓ).1))
            let cw : Fin (m+2) → EuclideanSpace ℂ (QuditIdx 5 (m+2)) := fun k =>
              WithLp.toLp 2 (fun x => χ (F x + k * ∑ ℓ, x ℓ))
            have actc : ∀ e k x, (Matrix.toEuclideanLin (weylError 5 (m+2) e) (cw k)) x = χ (G e k x) := by
              intro e k x; rw [act]; simp only [cw, G, PiLp.toLp_apply, Pi.sub_apply, χadd]; rfl
            have e1 : (0:Fin 5) - 1 = 4 := by decide
            have e2 : (1:Fin 5) - 1 = 0 := by decide
            have e3 : (2:Fin 5) - 1 = 1 := by decide
            have e4 : (3:Fin 5) - 1 = 2 := by decide
            have e5 : (4:Fin 5) - 1 = 3 := by decide
            have f1 : (0:Fin 5) + 1 = 1 := by decide
            have f2 : (1:Fin 5) + 1 = 2 := by decide
            have f3 : (2:Fin 5) + 1 = 3 := by decide
            have f4 : (3:Fin 5) + 1 = 4 := by decide
            have f5 : (4:Fin 5) + 1 = 0 := by decide
            have core : ∀ e e' k l, (∃ p, ∀ i, i ≠ p → e i = (0,0)) → (∃ p, ∀ i, i ≠ p → e' i = (0,0)) →
                inner ℂ (Matrix.toEuclideanLin (weylError 5 (m+2) e) (cw k))
                  (Matrix.toEuclideanLin (weylError 5 (m+2) e') (cw l))
                  = if e = e' ∧ k = l then ((m+2:ℕ):ℂ)^5 else 0 := by
              rintro e e' k l ⟨p, hp⟩ ⟨p', hp'⟩
              rw [PiLp.inner_apply]
              simp only [actc, RCLike.inner_apply', χconj, ← χadd]
              split_ifs with h
              · obtain ⟨rfl, rfl⟩ := h
                simp [χ0]
              · let A : Fin 5 → Fin (m+2) := fun i => (e' i).1 - (e i).1
                let B : Fin 5 → Fin (m+2) := fun i => (e' i).2 - (e i).2
                let D : Fin (m+2) := l - k
                let Cf : Fin 5 → Fin (m+2) := fun i => B i - A (i - 1) - A (i + 1) + D
                have hlin : ∀ x, -G e k x + G e' l x = ∑ i, Cf i * x i + (-G e k 0 + G e' l 0) := by
                  intro x
                  simp only [G, F, Cf, A, B, D, Fin.sum_univ_five, Pi.zero_apply, e1, e2, e3, e4, e5,
                    f1, f2, f3, f4, f5]
                  ring
                rw [Finset.sum_congr rfl (fun x _ => congrArg χ (hlin x))]
                apply bigsum
                by_contra hall
                push Not at hall
                obtain ⟨hA, hB, hD⟩ := comb A B D p p'
                  (fun i h1 h2 => by simp [A, B, hp i h1, hp' i h2])
                  (fun i => by have := hall i; simp only [Cf] at this; linear_combination this)
                apply h
                refine ⟨?_, (sub_eq_zero.mp hD).symm⟩
                funext i
                have h1 := congrFun hA i
                have h2 := congrFun hB i
                simp only [A, B, Pi.zero_apply, sub_eq_zero] at h1 h2
                exact Prod.ext h1.symm h2.symm
            have hW0 : ∀ v, Matrix.toEuclideanLin (weylError 5 (m+2) 0) v = v := by
              intro v; ext x; rw [act]; simp only [Pi.zero_apply, Prod.snd_zero, Prod.fst_zero, zero_mul,
                Finset.sum_const_zero, χ0, one_mul]
              rw [show (x - fun ℓ => (0 : Fin (m+2))) = x from funext fun ℓ => by simp]
            have inner_cw : ∀ k l, inner ℂ (cw k) (cw l) = if k = l then ((m+2:ℕ):ℂ)^5 else 0 := by
              intro k l
              have := core 0 0 k l ⟨0, fun i _ => rfl⟩ ⟨0, fun i _ => rfl⟩
              rw [hW0, hW0] at this
              simpa using this
            have supp : ∀ e : Fin 5 → Fin (m+2) × Fin (m+2), errorWeight e ≤ 1 →
                ∃ p, ∀ i, i ≠ p → e i = (0,0) := by
              intro e he
              unfold errorWeight at he
              by_cases hex : ∃ p, e p ≠ (0,0)
              · obtain ⟨p, hp⟩ := hex
                refine ⟨p, fun i hi => ?_⟩
                by_contra hne
                have hmem : ∀ j, e j ≠ (0,0) → j ∈ Finset.univ.filter
                    (fun ℓ => ((e ℓ).1 : ℕ) ≠ 0 ∨ ((e ℓ).2 : ℕ) ≠ 0) := by
                  intro j hj
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  by_contra hc
                  push Not at hc
                  apply hj
                  ext <;> simp [Fin.ext_iff, hc.1, hc.2]
                exact hi (Finset.card_le_one.mp he i (hmem i hne) p (hmem p hp))
              · push Not at hex
                exact ⟨0, fun i _ => hex i⟩
            have base : ∀ (h j : {e : Fin 5 → Fin (m+2) × Fin (m+2) // errorWeight e ≤ 1}) k l,
                inner ℂ (Matrix.toEuclideanLin (rotationError 5 (m+2) 1 h) (cw k))
                  (Matrix.toEuclideanLin (rotationError 5 (m+2) 1 j) (cw l))
                  = (fun h j => if h = j then (1:ℂ) else 0) h j * inner ℂ (cw k) (cw l) := by
              intro h j k l
              simp only [rotationError]
              rw [core h.1 j.1 k l (supp _ h.2) (supp _ j.2), inner_cw]
              by_cases hhj : h = j
              · subst hhj; simp
              · have : h.1 ≠ j.1 := fun h' => hhj (Subtype.ext h')
                simp [hhj, this]
            have hKL := G1 cw (rotationError 5 (m+2) 1) _ base
            refine ⟨Submodule.span ℂ (Set.range cw), ?_, ⟨_, hKL⟩, G3 _ _ hKL⟩
            rw [G2 cw ?_ ?_]
            · simp
            · intro k hk
              have := inner_cw k k
              rw [hk, inner_zero_left] at this
              simp only [if_true] at this
              have h2 : ((m + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show (m + 2 : ℕ) ≠ 0 by omega)
              exact pow_ne_zero 5 h2 this.symm
            · intro k l hkl
              rw [inner_cw, if_neg hkl]
          have clause34 : (∀ n : ℕ,
                (∑ j ∈ Finset.range (1 + 1), n.choose j * (q ^ 2 - 1) ^ j) * q ^ 1 ≤ q ^ n → 4 ≤ n) ∧
              ((∑ j ∈ Finset.range (1 + 1), Nat.choose 4 j * (q ^ 2 - 1) ^ j) * q ^ 1 ≤ q ^ 4 ↔
                4 ≤ q) := by
            clear clause1 clause2
            obtain ⟨m, rfl⟩ : ∃ m, q = m + 2 := ⟨q - 2, by omega⟩
            have hp : (m + 2) ^ 2 - 1 = m ^ 2 + 4 * m + 3 := by
              have : (m+2)^2 = m^2 + 4*m + 3 + 1 := by ring
              omega
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, hp, Nat.choose_zero_right,
              Nat.choose_one_right, pow_zero, pow_one, zero_add, one_mul]
            refine ⟨fun n hn => ?_, ⟨fun h => ?_, fun h => ?_⟩⟩
            · by_contra hlt
              interval_cases n <;> norm_num at hn <;> nlinarith
            · by_contra hlt
              have : m = 0 ∨ m = 1 := by omega
              rcases this with rfl | rfl <;> norm_num at h
            · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
              nlinarith [sq_nonneg k]
          exact ⟨clause1, clause2, clause34⟩
