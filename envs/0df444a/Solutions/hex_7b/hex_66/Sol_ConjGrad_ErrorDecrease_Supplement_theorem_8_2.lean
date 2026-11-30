-- Prove2me | solution 1 for ConjGrad.ErrorDecrease.Supplement.theorem_8_2
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:22:48.720248+00:00
-- url     : https://prove2.me/submissions/a643318c-5b9f-4683-ac42-e938f2abbe34

import Mathlib
import Definitions.hex_eb.hex_c9.Def_ConjGrad_ErrorDecrease_cgIter

open Matrix

open ConjGrad
open ConjGrad.ErrorDecrease

/-- The unnumbered theorem of §8.2 (Hestenes–Stiefel 1952, p. 421): for a symmetric positive
definite `A` with distinct eigenvalues there is an initial residual `r₀ = k − Ax₀` for which the
cg-method takes `n` active steps and the stability ratios satisfy `aᵢ/aᵢ₋₁ < 1`
(`1 ≤ i ≤ n − 1`), stated at the paper's index `i + 1`. -/
theorem solution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef)
    (hdist : Function.Injective hA.1.eigenvalues) (k : Fin n → ℝ) :
    ∃ x₀ : Fin n → ℝ, (∀ i < n, (cgIter A k x₀ i).r ≠ 0) ∧
      ∀ i : ℕ, i + 1 < n →
        cgAlpha A (cgIter A k x₀ (i + 1)) / cgAlpha A (cgIter A k x₀ i) < 1 := by
          classical
          obtain ⟨lam, hlamdef⟩ : ∃ lam : Fin n → ℝ, lam = hA.1.eigenvalues := ⟨_, rfl⟩
          have hlam_pos : ∀ j, 0 < lam j := fun j => hlamdef ▸ hA.eigenvalues_pos j
          have hlam_inj : Function.Injective lam := hlamdef ▸ hdist
          obtain ⟨D, hDdef⟩ : ∃ D : Matrix (Fin n) (Fin n) ℝ, D = diagonal lam := ⟨_, rfl⟩
          have hDv : ∀ v : Fin n → ℝ, D *ᵥ v = fun j => lam j * v j := by
            intro v; ext j; simp [hDdef, mulVec_diagonal]
          have hDsym : ∀ x y : Fin n → ℝ, (D *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (D *ᵥ y) := by
            intro x y; simp only [hDv, dotProduct]; exact Finset.sum_congr rfl (fun j _ => by ring)
          have hstr : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (k x₀ : Fin n → ℝ) (i : ℕ),
              (cgIter M k x₀ (i+1)).r = (cgIter M k x₀ i).r
                - cgAlpha M (cgIter M k x₀ i) • (M *ᵥ (cgIter M k x₀ i).p) := fun _ _ _ _ => rfl
          have hstp : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (k x₀ : Fin n → ℝ) (i : ℕ),
              (cgIter M k x₀ (i+1)).p = (cgIter M k x₀ (i+1)).r
                + (((cgIter M k x₀ (i+1)).r ⬝ᵥ (cgIter M k x₀ (i+1)).r)
                    / ((cgIter M k x₀ i).r ⬝ᵥ (cgIter M k x₀ i).r)) • (cgIter M k x₀ i).p :=
            fun _ _ _ _ => rfl
          have hst0r : ∀ u, (cgIter D u 0 0).r = u := by intro u; simp [cgIter]
          have hst0p : ∀ u, (cgIter D u 0 0).p = u := by intro u; simp [cgIter]
          have hself_nonneg : ∀ v : Fin n → ℝ, 0 ≤ v ⬝ᵥ v := fun v =>
            Finset.sum_nonneg (fun j _ => mul_self_nonneg (v j))
          have hself_pos : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < v ⬝ᵥ v := fun v hv =>
            lt_of_le_of_ne (hself_nonneg v) (fun h => hv (dotProduct_self_eq_zero.1 h.symm))
          have hpDp_nonneg : ∀ v : Fin n → ℝ, 0 ≤ v ⬝ᵥ (D *ᵥ v) := by
            intro v; rw [hDv]
            exact Finset.sum_nonneg (fun j _ => by
              have := hlam_pos j; nlinarith [mul_self_nonneg (v j)])
          have hpDp_pos : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (D *ᵥ v) := by
            intro v hv
            obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
              by_contra h; push Not at h; exact hv (funext h)
            rw [hDv]
            apply Finset.sum_pos' (fun j _ => by have := hlam_pos j; nlinarith [mul_self_nonneg (v j)])
            exact ⟨j, Finset.mem_univ _, by have := hlam_pos j; have := mul_self_pos.2 hj; nlinarith⟩
          obtain ⟨E, hE⟩ : ∃ E : (Fin n → ℝ) → Polynomial ℝ → Fin n → ℝ,
              ∀ u q j, E u q j = q.eval (lam j) * u j := ⟨fun u q j => q.eval (lam j) * u j, fun _ _ _ => rfl⟩
          have hEX : ∀ u q, D *ᵥ E u q = E u (Polynomial.X * q) := by
            intro u q; rw [hDv]; ext j; simp [hE]; ring
          have key : ∀ (u : Fin n → ℝ) (N : ℕ), (∀ i < N, (cgIter D u 0 i).r ≠ 0) → ∀ i ≤ N,
              ∃ R P : Polynomial ℝ,
              (cgIter D u 0 i).r = E u R ∧ (cgIter D u 0 i).p = E u P ∧
              (∀ l, i < l → R.coeff l = 0) ∧ (∀ l, i < l → P.coeff l = 0) ∧ P.coeff i ≠ 0 ∧
              R.eval 0 = 1 ∧
              (cgIter D u 0 i).r ⬝ᵥ (cgIter D u 0 i).p = (cgIter D u 0 i).r ⬝ᵥ (cgIter D u 0 i).r ∧
              ∀ q : Polynomial ℝ, (∀ l, i ≤ l → q.coeff l = 0) →
                (cgIter D u 0 i).r ⬝ᵥ E u q = 0 ∧ (cgIter D u 0 i).p ⬝ᵥ (D *ᵥ E u q) = 0 := by
            intro u N hN i hi
            induction i with
            | zero =>
              have hq0 : ∀ q : Polynomial ℝ, (∀ l, 0 ≤ l → q.coeff l = 0) → q = 0 := fun q hq =>
                Polynomial.ext (fun l => by simpa using hq l (Nat.zero_le l))
              refine ⟨1, 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · rw [hst0r]; ext j; simp [hE]
              · rw [hst0p]; ext j; simp [hE]
              · intro l hl; simp [Polynomial.coeff_one]; omega
              · intro l hl; simp [Polynomial.coeff_one]; omega
              · simp
              · simp
              · rw [hst0r, hst0p]
              · intro q hq; rw [hq0 q hq]
                have : E u 0 = 0 := by ext j; simp [hE]
                simp [this]
            | succ i ih =>
              obtain ⟨R, P, hR, hP, hRc, hPc, hPi, hR0, hrp, horth⟩ := ih (by omega)
              have hri : (cgIter D u 0 i).r ≠ 0 := hN i (by omega)
              have hr'eq := hstr D u 0 i
              have hp'eq := hstp D u 0 i
              set s := cgIter D u 0 i with hs
              set r' := (cgIter D u 0 (i+1)).r with hr'
              set p' := (cgIter D u 0 (i+1)).p with hp'
              have hrr : 0 < s.r ⬝ᵥ s.r := hself_pos _ hri
              have hpne : s.p ≠ 0 := by
                intro h; rw [h, dotProduct_zero] at hrp; linarith
              have hpDp : 0 < s.p ⬝ᵥ (D *ᵥ s.p) := hpDp_pos _ hpne
              set α := cgAlpha D s with hαdef
              have hα : α * (s.p ⬝ᵥ (D *ᵥ s.p)) = s.r ⬝ᵥ s.r := by
                rw [hαdef]; unfold cgAlpha; field_simp
              have hαpos : 0 < α := by rw [hαdef]; unfold cgAlpha; positivity
              set β := (r' ⬝ᵥ r') / (s.r ⬝ᵥ s.r) with hβ
              set R' := R - Polynomial.C α * (Polynomial.X * P) with hR'def
              set P' := R' + Polynomial.C β * P with hP'def
              have hR' : r' = E u R' := by
                rw [hr'eq, hR, hP, hEX]; ext j; simp [hE, hR'def]; ring
              have hP' : p' = E u P' := by
                rw [hp'eq, hR', hP]; ext j; simp [hE, hP'def]; ring
              have hR'c : ∀ l, i + 1 < l → R'.coeff l = 0 := by
                intro l hl
                obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
                simp [hR'def, Polynomial.coeff_X_mul, hRc _ (show i < l' + 1 by omega), hPc l' (by omega)]
              have hP'c : ∀ l, i + 1 < l → P'.coeff l = 0 := by
                intro l hl
                simp [hP'def, hR'c l hl, hPc l (by omega)]
              have hP'i : P'.coeff (i+1) = -α * P.coeff i := by
                simp [hP'def, hR'def, Polynomial.coeff_X_mul, hRc (i+1) (by omega), hPc (i+1) (by omega)]
              have hdecomp : ∀ q : Polynomial ℝ, (∀ l, i + 1 ≤ l → q.coeff l = 0) →
                  ∃ c : ℝ, ∃ q' : Polynomial ℝ, (∀ l, i ≤ l → q'.coeff l = 0) ∧ E u q = c • s.p + E u q' := by
                intro q hq
                refine ⟨q.coeff i / P.coeff i, q - Polynomial.C (q.coeff i / P.coeff i) * P, ?_, ?_⟩
                · intro l hl
                  rcases Nat.lt_or_ge i l with h | h
                  · simp [hq l (by omega), hPc l h]
                  · have : l = i := by omega
                    subst this
                    simp; field_simp; ring
                · rw [hP]; ext j; simp [hE]; ring
              have hr'q : ∀ q : Polynomial ℝ, (∀ l, i + 1 ≤ l → q.coeff l = 0) → r' ⬝ᵥ E u q = 0 := by
                intro q hq
                obtain ⟨c, q', hq', hEq⟩ := hdecomp q hq
                obtain ⟨h1, h2⟩ := horth q' hq'
                rw [hr'eq, hEq]
                simp only [sub_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul]
                rw [hDsym s.p (E u q'), h2, h1, hDsym s.p s.p, hrp]
                linear_combination (-c) * hα
              have hr'r : r' ⬝ᵥ s.r = 0 := by
                rw [hR]; exact hr'q R (fun l hl => hRc l (by omega))
              have hr'p : r' ⬝ᵥ s.p = 0 := by
                rw [hP]; exact hr'q P (fun l hl => hPc l (by omega))
              have hr'Dp : α * (r' ⬝ᵥ (D *ᵥ s.p)) = - (r' ⬝ᵥ r') := by
                have := congrArg (fun v => r' ⬝ᵥ v) hr'eq
                simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul] at this
                linarith
              refine ⟨R', P', hR', hP', hR'c, hP'c, ?_, ?_, ?_, ?_⟩
              · rw [hP'i]; exact mul_ne_zero (neg_ne_zero.2 hαpos.ne') hPi
              · simp [hR'def, hR0]
              · rw [hp'eq]
                simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hr'p, mul_zero, add_zero]
              · intro q hq
                refine ⟨hr'q q hq, ?_⟩
                obtain ⟨c, q', hq', hEq⟩ := hdecomp q hq
                obtain ⟨h1, h2⟩ := horth q' hq'
                have hXq' : r' ⬝ᵥ E u (Polynomial.X * q') = 0 := by
                  apply hr'q
                  intro l hl
                  obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
                  simp [Polynomial.coeff_X_mul, hq' l' (by omega)]
                rw [hp'eq, hEq]
                simp only [mulVec_add, mulVec_smul, add_dotProduct, smul_dotProduct, dotProduct_add,
                  dotProduct_smul, smul_eq_mul, hEX u q', hXq', h2]
                rw [← hEX u q', h2]
                have hz : α * (c * (r' ⬝ᵥ (D *ᵥ s.p)) + β * (c * (s.p ⬝ᵥ (D *ᵥ s.p)))) = 0 := by
                  rw [hβ]
                  field_simp
                  linear_combination (c * (s.r ⬝ᵥ s.r)) * hr'Dp + (c * (r' ⬝ᵥ r')) * hα
                have := (mul_eq_zero.1 hz).resolve_left hαpos.ne'
                linarith
          have hfacts : ∀ (u : Fin n → ℝ) (N : ℕ), (∀ i < N, (cgIter D u 0 i).r ≠ 0) → ∀ i < N,
              0 < (cgIter D u 0 i).r ⬝ᵥ (cgIter D u 0 i).r ∧
              0 < (cgIter D u 0 i).p ⬝ᵥ (D *ᵥ (cgIter D u 0 i).p) ∧ 0 < cgAlpha D (cgIter D u 0 i) := by
            intro u N hN i hi
            obtain ⟨R, P, hR, hP, hRc, hPc, hPi, hR0, hrp, horth⟩ := key u N hN i hi.le
            have h1 := hself_pos _ (hN i hi)
            have hpne : (cgIter D u 0 i).p ≠ 0 := by
              intro h; rw [h, dotProduct_zero] at hrp; linarith
            have h2 := hpDp_pos _ hpne
            exact ⟨h1, h2, by unfold cgAlpha; positivity⟩
          have hG : ∀ (u : Fin n → ℝ) (N : ℕ), (∀ i < N, (cgIter D u 0 i).r ≠ 0) → ∀ i, i + 1 ≤ N →
              (cgIter D u 0 (i+1)).p ⬝ᵥ (D *ᵥ (cgIter D u 0 (i+1)).p) =
                (cgIter D u 0 (i+1)).r ⬝ᵥ (D *ᵥ (cgIter D u 0 (i+1)).r) -
                ((cgIter D u 0 (i+1)).r ⬝ᵥ (cgIter D u 0 (i+1)).r) ^ 2 /
                  (((cgIter D u 0 i).r ⬝ᵥ (cgIter D u 0 i).r) * cgAlpha D (cgIter D u 0 i)) := by
            intro u N hN i hi
            obtain ⟨R, P, hR, hP, hRc, hPc, hPi, hR0, hrp, horth⟩ := key u N hN i (by omega)
            obtain ⟨R', P', hR', hP', hRc', hPc', hPi', hR0', hrp', horth'⟩ := key u N hN (i+1) hi
            obtain ⟨hrr, hpDp, hα⟩ := hfacts u N hN i (by omega)
            have hr'eq := hstr D u 0 i
            have hp'eq := hstp D u 0 i
            set s := cgIter D u 0 i with hs
            set r' := (cgIter D u 0 (i+1)).r with hr'
            set p' := (cgIter D u 0 (i+1)).p with hp'
            set α := cgAlpha D s with hαdef
            have hr'r : r' ⬝ᵥ s.r = 0 := by
              rw [hR]; exact (horth' R (fun l hl => hRc l (by omega))).1
            have hp'p : p' ⬝ᵥ (D *ᵥ s.p) = 0 := by
              rw [hP]; exact (horth' P (fun l hl => hPc l (by omega))).2
            have hr'Dp : α * (r' ⬝ᵥ (D *ᵥ s.p)) = - (r' ⬝ᵥ r') := by
              have := congrArg (fun v => r' ⬝ᵥ v) hr'eq
              simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul] at this
              linarith
            have e0 : s.p ⬝ᵥ (D *ᵥ p') = 0 := by rw [← hDsym, dotProduct_comm, hp'p]
            have e1 : p' ⬝ᵥ (D *ᵥ p') = r' ⬝ᵥ (D *ᵥ p') := by
              have := congrArg (fun v => v ⬝ᵥ (D *ᵥ p')) hp'eq
              simp only [add_dotProduct, smul_dotProduct, e0, smul_eq_mul, mul_zero, add_zero] at this
              exact this
            rw [e1, hp'eq, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
            have hr'Dp' : r' ⬝ᵥ (D *ᵥ s.p) = - (r' ⬝ᵥ r') / α := by
              field_simp; linarith
            rw [hr'Dp']
            field_simp
            ring
          have hdotc : ∀ f g : ℝ → Fin n → ℝ, ContinuousAt f 0 → ContinuousAt g 0 →
              ContinuousAt (fun t => f t ⬝ᵥ g t) 0 := fun f g hf hg =>
            ContinuousAt.comp (g := fun x : (Fin n → ℝ) × (Fin n → ℝ) => x.1 ⬝ᵥ x.2)
              (f := fun t => (f t, g t)) (x := 0)
              (continuous_fst.dotProduct continuous_snd).continuousAt (hf.prodMk hg)
          have hmulc : ∀ f : ℝ → Fin n → ℝ, ContinuousAt f 0 → ContinuousAt (fun t => D *ᵥ f t) 0 :=
            fun f hf => ContinuousAt.comp (g := fun v : Fin n → ℝ => D *ᵥ v) (f := f) (x := 0)
              (continuous_const.matrix_mulVec continuous_id).continuousAt hf
          have hcont : ∀ (w e : Fin n → ℝ) (N : ℕ), (∀ i < N, (cgIter D w 0 i).r ≠ 0) → ∀ i ≤ N,
              ContinuousAt (fun t : ℝ => (cgIter D (w + t • e) 0 i).r) 0 ∧
              ContinuousAt (fun t : ℝ => (cgIter D (w + t • e) 0 i).p) 0 := by
            intro w e N hN i hi
            have h0 : ∀ j, cgIter D (w + (0:ℝ) • e) 0 j = cgIter D w 0 j := by intro j; simp
            induction i with
            | zero =>
              simp only [hst0r, hst0p]
              exact ⟨(continuous_const.add (continuous_id.smul continuous_const)).continuousAt,
                (continuous_const.add (continuous_id.smul continuous_const)).continuousAt⟩
            | succ i ih =>
              obtain ⟨ihr, ihp⟩ := ih (by omega)
              obtain ⟨hrr, hpDp, hα⟩ := hfacts w N hN i (by omega)
              have hαc : ContinuousAt (fun t : ℝ => cgAlpha D (cgIter D (w + t • e) 0 i)) 0 := by
                unfold cgAlpha
                apply ContinuousAt.div (hdotc _ _ ihr ihr) (hdotc _ _ ihp (hmulc _ ihp))
                simp only [h0]; exact hpDp.ne'
              have hrc : ContinuousAt (fun t : ℝ => (cgIter D (w + t • e) 0 (i+1)).r) 0 := by
                simp only [hstr]
                exact ihr.sub (hαc.smul (hmulc _ ihp))
              refine ⟨hrc, ?_⟩
              simp only [hstp]
              refine hrc.add ((?_ : ContinuousAt (fun t : ℝ => ((cgIter D (w + t • e) 0 (i+1)).r ⬝ᵥ
                (cgIter D (w + t • e) 0 (i+1)).r) / ((cgIter D (w + t • e) 0 i).r ⬝ᵥ
                (cgIter D (w + t • e) 0 i).r)) 0).smul ihp)
              apply ContinuousAt.div (hdotc _ _ hrc hrc) (hdotc _ _ ihr ihr)
              simp only [h0]; exact hrr.ne'
          have hmain : ∀ S : Finset (Fin n), ∃ w : Fin n → ℝ, (∀ j, w j ≠ 0 ↔ j ∈ S) ∧
              (∀ i < S.card, (cgIter D w 0 i).r ≠ 0) ∧
              (∀ i, i + 1 < S.card →
                cgAlpha D (cgIter D w 0 (i+1)) < cgAlpha D (cgIter D w 0 i)) := by
            intro S
            induction S using Finset.induction_on_max_value lam with
            | empty => exact ⟨0, by simp, by simp, by simp⟩
            | insert a S haS hmax ih =>
              obtain ⟨w, hws, hwr, hwα⟩ := ih
              have hlt : ∀ x ∈ S, lam x < lam a := fun x hx =>
                lt_of_le_of_ne (hmax x hx) (fun h => haS (hlam_inj h ▸ hx))
              have hwa : w a = 0 := by by_contra h; exact haS ((hws a).1 h)
              rw [Finset.card_insert_of_notMem haS]
              set m := S.card with hm
              obtain ⟨e, hedef⟩ : ∃ e : Fin n → ℝ, e = Pi.single a 1 := ⟨_, rfl⟩
              have hwte : ∀ t : ℝ, ∀ j, (w + t • e) j = if j = a then t else w j := by
                intro t j; rw [hedef]; by_cases h : j = a
                · subst h; simp [hwa]
                · simp [h]
              have hwt_supp : ∀ t : ℝ, t ≠ 0 → ∀ j, (w + t • e) j ≠ 0 ↔ j ∈ insert a S := by
                intro t ht j; rw [hwte]; by_cases h : j = a
                · simp [h, ht]
                · simp [h, hws j]
              suffices hev : ∀ᶠ t in nhdsWithin (0:ℝ) {0}ᶜ,
                  (∀ i < m + 1, (cgIter D (w + t • e) 0 i).r ≠ 0) ∧
                  (∀ i, i + 1 < m + 1 → cgAlpha D (cgIter D (w + t • e) 0 (i+1)) <
                    cgAlpha D (cgIter D (w + t • e) 0 i)) by
                obtain ⟨t, ht, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
                exact ⟨w + t • e, hwt_supp t ht0, ht.1, ht.2⟩
              have hc := hcont w e m hwr
              have hαc : ∀ i < m, ContinuousAt (fun t : ℝ => cgAlpha D (cgIter D (w + t • e) 0 i)) 0 := by
                intro i hi
                obtain ⟨ihr, ihp⟩ := hc i hi.le
                obtain ⟨hrr, hpDp, hα⟩ := hfacts w m hwr i hi
                unfold cgAlpha
                apply ContinuousAt.div (hdotc _ _ ihr ihr) (hdotc _ _ ihp (hmulc _ ihp))
                simp; exact hpDp.ne'
              have hE1 : ∀ᶠ t in nhds (0:ℝ), ∀ i ∈ Finset.range m, (cgIter D (w + t • e) 0 i).r ≠ 0 := by
                rw [Filter.eventually_all_finset]
                intro i hi
                rw [Finset.mem_range] at hi
                apply ContinuousAt.eventually_ne (hc i hi.le).1
                simpa using hwr i hi
              have hE2 : ∀ᶠ t in nhds (0:ℝ), ∀ i ∈ Finset.range m, i + 1 < m →
                  cgAlpha D (cgIter D (w + t • e) 0 (i+1)) < cgAlpha D (cgIter D (w + t • e) 0 i) := by
                rw [Filter.eventually_all_finset]
                intro i hi
                by_cases him : i + 1 < m
                · have := ContinuousAt.eventually_lt (hαc (i+1) him) (hαc i (by omega))
                    (by simpa using hwα i him)
                  filter_upwards [this] with t ht using fun _ => ht
                · exact Filter.Eventually.of_forall (fun t h => absurd h him)
              have hE3 : ∀ᶠ t in nhdsWithin (0:ℝ) {0}ᶜ, (∀ i < m, (cgIter D (w + t • e) 0 i).r ≠ 0) →
                  (cgIter D (w + t • e) 0 m).r ≠ 0 ∧ (∀ M, M + 1 = m →
                    cgAlpha D (cgIter D (w + t • e) 0 m) < cgAlpha D (cgIter D (w + t • e) 0 M)) := by
                have hrm : ∀ t : ℝ, t ≠ 0 → (∀ i < m, (cgIter D (w + t • e) 0 i).r ≠ 0) →
                    (cgIter D (w + t • e) 0 m).r ≠ 0 := by
                  intro t ht hyp h0
                  obtain ⟨R, P, hR, hP, hRc, hPc, hPi, hR0, hrp, horth⟩ := key (w + t • e) m hyp m le_rfl
                  have hroot : ∀ j : {j // j ∈ insert a S}, R.eval (lam j.1) = 0 := by
                    intro j
                    have := congrFun (hR.symm.trans h0) j.1
                    rw [hE] at this
                    simp only [Pi.zero_apply] at this
                    exact (mul_eq_zero.1 this).resolve_right ((hwt_supp t ht j.1).2 j.2)
                  have hR0' : R = 0 := by
                    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero R
                      (f := fun j : {j // j ∈ insert a S} => lam j.1)
                    · intro x y hxy; exact Subtype.ext (hlam_inj hxy)
                    · exact hroot
                    · rw [Fintype.card_coe, Finset.card_insert_of_notMem haS]
                      have := (Polynomial.natDegree_le_iff_coeff_eq_zero).2 hRc
                      omega
                  rw [hR0'] at hR0; simp at hR0
                rcases Nat.eq_zero_or_pos m with hm0 | hmpos
                · filter_upwards [self_mem_nhdsWithin] with t ht hyp
                  exact ⟨hrm t ht hyp, fun M hM => by omega⟩
                obtain ⟨M, hMm⟩ : ∃ M, M + 1 = m := ⟨m - 1, by omega⟩
                have hF7 : 1 < cgAlpha D (cgIter D w 0 M) * lam a := by
                  obtain ⟨hrr, hpDp, hα⟩ := hfacts w m hwr M (by omega)
                  have hle : (cgIter D w 0 M).p ⬝ᵥ (D *ᵥ (cgIter D w 0 M).p) ≤
                      (cgIter D w 0 M).r ⬝ᵥ (D *ᵥ (cgIter D w 0 M).r) := by
                    rcases M with _ | M'
                    · rw [hst0p, hst0r]
                    · rw [hG w m hwr M' (by omega)]
                      obtain ⟨hrr', -, hα'⟩ := hfacts w m hwr M' (by omega)
                      have : 0 ≤ ((cgIter D w 0 (M'+1)).r ⬝ᵥ (cgIter D w 0 (M'+1)).r) ^ 2 /
                          (((cgIter D w 0 M').r ⬝ᵥ (cgIter D w 0 M').r) * cgAlpha D (cgIter D w 0 M')) := by
                        positivity
                      linarith
                  have hlt2 : (cgIter D w 0 M).r ⬝ᵥ (D *ᵥ (cgIter D w 0 M).r) <
                      lam a * ((cgIter D w 0 M).r ⬝ᵥ (cgIter D w 0 M).r) := by
                    obtain ⟨R, P, hR, -⟩ := key w m hwr M (by omega)
                    have hsupp : ∀ j, j ∉ S → (cgIter D w 0 M).r j = 0 := by
                      intro j hj; rw [hR, hE]
                      have : w j = 0 := by by_contra h; exact hj ((hws j).1 h)
                      rw [this, mul_zero]
                    obtain ⟨j0, hj0⟩ : ∃ j, (cgIter D w 0 M).r j ≠ 0 := by
                      by_contra h; push Not at h; exact hwr M (by omega) (funext h)
                    have hj0S : j0 ∈ S := by by_contra h; exact hj0 (hsupp j0 h)
                    rw [hDv, dotProduct, dotProduct, Finset.mul_sum]
                    apply Finset.sum_lt_sum
                    · intro j _
                      by_cases hj : j ∈ S
                      · have := hlt j hj; nlinarith [mul_self_nonneg ((cgIter D w 0 M).r j)]
                      · rw [hsupp j hj]; simp
                    · exact ⟨j0, Finset.mem_univ _, by
                        have := hlt j0 hj0S; have := mul_self_pos.2 hj0; nlinarith⟩
                  unfold cgAlpha
                  rw [div_mul_eq_mul_div, lt_div_iff₀ hpDp]
                  linarith
                obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = ∑ k ∈ S, ((Lagrange.basis S lam k).eval (lam a) / w k) ^ 2 :=
                  ⟨_, rfl⟩
                have hC : 0 ≤ C := by rw [hCdef]; positivity
                have hrma0 : (cgIter D w 0 m).r a = 0 := by
                  obtain ⟨R, P, hR, -⟩ := key w m hwr m le_rfl
                  rw [hR, hE, hwa, mul_zero]
                have hgc : ContinuousAt (fun t : ℝ => cgAlpha D (cgIter D (w + t • e) 0 M) * lam a
                    - (1 + t ^ 2 * C) - ((cgIter D (w + t • e) 0 m).r a) ^ 2 * (1 + t ^ 2 * C) ^ 2 /
                      ((cgIter D (w + t • e) 0 M).r ⬝ᵥ (cgIter D (w + t • e) 0 M).r)) 0 := by
                  have hra : ContinuousAt (fun t : ℝ => (cgIter D (w + t • e) 0 m).r a) 0 :=
                    ContinuousAt.comp (g := fun v : Fin n → ℝ => v a)
                      (f := fun t : ℝ => (cgIter D (w + t • e) 0 m).r) (x := 0)
                      (continuous_apply a).continuousAt (hc m le_rfl).1
                  have hK : ContinuousAt (fun t : ℝ => 1 + t ^ 2 * C) 0 := by fun_prop
                  obtain ⟨hrr, -, -⟩ := hfacts w m hwr M (by omega)
                  refine (((hαc M (by omega)).mul continuousAt_const).sub hK).sub ?_
                  apply ContinuousAt.div ((hra.pow 2).mul (hK.pow 2))
                    (hdotc _ _ (hc M (by omega)).1 (hc M (by omega)).1)
                  simp only [zero_smul, add_zero]; exact hrr.ne'
                have hg0 : (0:ℝ) < cgAlpha D (cgIter D (w + (0:ℝ) • e) 0 M) * lam a
                    - (1 + (0:ℝ) ^ 2 * C) - ((cgIter D (w + (0:ℝ) • e) 0 m).r a) ^ 2 * (1 + (0:ℝ) ^ 2 * C) ^ 2 /
                      ((cgIter D (w + (0:ℝ) • e) 0 M).r ⬝ᵥ (cgIter D (w + (0:ℝ) • e) 0 M).r) := by
                  simp only [zero_smul, add_zero, hrma0]
                  simp; linarith
                have hg := ContinuousAt.eventually_lt continuousAt_const hgc hg0
                filter_upwards [self_mem_nhdsWithin, hg.filter_mono nhdsWithin_le_nhds] with t ht hgt hyp
                refine ⟨hrm t ht hyp, fun M' hM' => ?_⟩
                have hM'M : M' = M := by omega
                rw [hM'M]
                have hrmne := hrm t ht hyp
                obtain ⟨u, hu⟩ : ∃ u, u = w + t • e := ⟨_, rfl⟩
                rw [← hu] at hrmne hgt hyp ⊢
                have hut : ∀ j, u j = if j = a then t else w j := by rw [hu]; exact hwte t
                obtain ⟨R, P, hR, hP, hRc, hPc, hPi, hR0, hrp, horth⟩ := key u m hyp m le_rfl
                set r := (cgIter D u 0 m).r with hr
                have hsuppm : ∀ j, j ∉ insert a S → r j = 0 := by
                  intro j hj; rw [hR, hE]
                  have : u j = 0 := by
                    rw [hu]; by_contra h; exact hj ((hwt_supp t ht j).1 h)
                  rw [this, mul_zero]
                have hF2 : ∀ k ∈ S, r k = -(t * ((Lagrange.basis S lam k).eval (lam a) / w k)) * r a := by
                  intro k hk
                  have hka : k ≠ a := fun h => haS (h ▸ hk)
                  have hwk : w k ≠ 0 := (hws k).2 hk
                  have hdeg : ∀ l, m ≤ l → (Lagrange.basis S lam k).coeff l = 0 := by
                    intro l hl
                    apply Polynomial.coeff_eq_zero_of_natDegree_lt
                    rw [Lagrange.natDegree_basis hlam_inj.injOn hk]; omega
                  have h0 := (horth _ hdeg).1
                  rw [dotProduct, Finset.sum_eq_add_of_mem k a (Finset.mem_univ _) (Finset.mem_univ _) hka] at h0
                  · rw [hE, hE, Lagrange.eval_basis_self hlam_inj.injOn hk, hut, hut, if_neg hka, if_pos rfl] at h0
                    field_simp
                    linarith
                  · intro c _ hc
                    rw [hE]
                    by_cases hcS : c ∈ S
                    · rw [Lagrange.eval_basis_of_ne (Ne.symm hc.1) hcS]; ring
                    · rw [hut, if_neg hc.2, (show w c = 0 by by_contra h; exact hcS ((hws c).1 h))]; ring
                have hrr : r ⬝ᵥ r = (r a) ^ 2 * (1 + t ^ 2 * C) := by
                  rw [dotProduct, ← Finset.sum_subset (Finset.subset_univ (insert a S))
                    (fun j _ hj => by rw [hsuppm j hj, mul_zero]), Finset.sum_insert haS]
                  rw [Finset.sum_congr rfl (fun k hk => by rw [hF2 k hk]), hCdef, mul_add, mul_one,
                    Finset.mul_sum, Finset.mul_sum]
                  exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl (fun k hk => by ring))
                have hrDr : lam a * (r a) ^ 2 ≤ r ⬝ᵥ (D *ᵥ r) := by
                  rw [hDv, dotProduct]
                  have := Finset.single_le_sum (f := fun j => r j * (lam j * r j))
                    (fun j _ => by have := hlam_pos j; nlinarith [mul_self_nonneg (r j)])
                    (Finset.mem_univ a)
                  nlinarith
                obtain ⟨hrrM, hpDpM, hαM⟩ := hfacts u m hyp M (by omega)
                have hGm := hG u m hyp M (by omega)
                rw [hMm] at hGm
                have hra : r a ≠ 0 := by
                  intro h0
                  apply hrmne
                  apply dotProduct_self_eq_zero.1
                  rw [hrr, h0]; ring
                have hpm : (cgIter D u 0 m).p ≠ 0 := by
                  intro h; rw [h, dotProduct_zero] at hrp
                  exact hrmne (dotProduct_self_eq_zero.1 hrp.symm)
                have hpDpm := hpDp_pos _ hpm
                have hρ : 0 < (r a) ^ 2 := by positivity
                have hK : 0 < 1 + t ^ 2 * C := by positivity
                unfold cgAlpha at hGm ⊢
                rw [← hr] at hGm ⊢
                rw [div_lt_iff₀ hpDpm, hGm, hrr]
                set αM := (cgIter D u 0 M).r ⬝ᵥ (cgIter D u 0 M).r /
                  ((cgIter D u 0 M).p ⬝ᵥ (D *ᵥ (cgIter D u 0 M).p)) with hαMdef
                set rrM := (cgIter D u 0 M).r ⬝ᵥ (cgIter D u 0 M).r with hrrMdef
                have hαM' : 0 < αM := by rw [hαMdef]; positivity
                have heq : αM * (r ⬝ᵥ (D *ᵥ r) - ((r a) ^ 2 * (1 + t ^ 2 * C)) ^ 2 / (rrM * αM)) =
                    αM * (r ⬝ᵥ (D *ᵥ r)) - (r a) ^ 2 * ((r a) ^ 2 * (1 + t ^ 2 * C) ^ 2 / rrM) := by
                  field_simp
                rw [heq]
                have h1 : αM * (lam a * (r a) ^ 2) ≤ αM * (r ⬝ᵥ (D *ᵥ r)) :=
                  mul_le_mul_of_nonneg_left hrDr hαM'.le
                have h2 : 0 < (r a) ^ 2 * (αM * lam a - (1 + t ^ 2 * C) -
                    (r a) ^ 2 * (1 + t ^ 2 * C) ^ 2 / rrM) := mul_pos hρ (by unfold cgAlpha at hgt; exact hgt)
                have h3 : (r a) ^ 2 * (αM * lam a - (1 + t ^ 2 * C) -
                    (r a) ^ 2 * (1 + t ^ 2 * C) ^ 2 / rrM) = αM * (lam a * (r a) ^ 2) - (r a) ^ 2 * (1 + t ^ 2 * C)
                    - (r a) ^ 2 * ((r a) ^ 2 * (1 + t ^ 2 * C) ^ 2 / rrM) := by ring
                rw [h3] at h2
                linarith [h1, h2]
              filter_upwards [hE1.filter_mono nhdsWithin_le_nhds, hE2.filter_mono nhdsWithin_le_nhds, hE3]
                with t h1 h2 h3
              have h1' : ∀ i < m, (cgIter D (w + t • e) 0 i).r ≠ 0 := fun i hi =>
                h1 i (Finset.mem_range.2 hi)
              obtain ⟨h3a, h3b⟩ := h3 h1'
              refine ⟨fun i hi => ?_, fun i hi => ?_⟩
              · rcases Nat.lt_or_ge i m with h | h
                · exact h1' i h
                · have : i = m := by omega
                  subst this; exact h3a
              · rcases Nat.lt_or_ge (i+1) m with h | h
                · exact h2 i (Finset.mem_range.2 (by omega)) h
                · have : i + 1 = m := by omega
                  rw [this]; exact h3b i this
          obtain ⟨w, hws, hwr, hwα⟩ := hmain Finset.univ
          rw [Finset.card_univ, Fintype.card_fin] at hwr hwα
          obtain ⟨U, hUdef⟩ : ∃ U : Matrix (Fin n) (Fin n) ℝ,
              U = Matrix.of (fun i j => hA.1.eigenvectorBasis j i) := ⟨_, rfl⟩
          have hAU : A * U = U * D := by
            ext i j
            have := congrFun (hA.1.mulVec_eigenvectorBasis j) i
            simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
            rw [hDdef, mul_diagonal, mul_apply]
            simp only [hUdef, of_apply]
            rw [this, hlamdef]; ring
          have hUU : Uᵀ * U = 1 := by
            ext i j
            rw [mul_apply, one_apply]
            have := (orthonormal_iff_ite.1 hA.1.eigenvectorBasis.orthonormal) i j
            rw [EuclideanSpace.inner_eq_star_dotProduct] at this
            simp only [hUdef, transpose_apply, of_apply]
            rw [← this, dotProduct]
            simp [mul_comm]
          have hdotU : ∀ v v' : Fin n → ℝ, (U *ᵥ v) ⬝ᵥ (U *ᵥ v') = v ⬝ᵥ v' := by
            intro v v'
            rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hUU, one_mulVec]
          have hAUv : ∀ v, A *ᵥ (U *ᵥ v) = U *ᵥ (D *ᵥ v) := by
            intro v; rw [mulVec_mulVec, hAU, ← mulVec_mulVec]
          have hUinj : ∀ v, U *ᵥ v = 0 → v = 0 := fun v h =>
            dotProduct_self_eq_zero.1 (by rw [← hdotU, h, dotProduct_zero])
          have hdet : IsUnit A.det := (hA.det_pos).ne'.isUnit
          obtain ⟨x0, hx0⟩ : ∃ x0 : Fin n → ℝ, x0 = A⁻¹ *ᵥ (k - U *ᵥ w) := ⟨_, rfl⟩
          have hr0 : k - A *ᵥ x0 = U *ᵥ w := by
            rw [hx0, mulVec_mulVec, mul_nonsing_inv A hdet, one_mulVec]; abel
          have htr : ∀ i, (cgIter A k x0 i).r = U *ᵥ (cgIter D w 0 i).r ∧
              (cgIter A k x0 i).p = U *ᵥ (cgIter D w 0 i).p ∧
              cgAlpha A (cgIter A k x0 i) = cgAlpha D (cgIter D w 0 i) := by
            intro i
            induction i with
            | zero =>
              have h1 : (cgIter A k x0 0).r = k - A *ᵥ x0 := rfl
              have h2 : (cgIter A k x0 0).p = k - A *ᵥ x0 := rfl
              refine ⟨by rw [h1, hr0, hst0r], by rw [h2, hr0, hst0p], ?_⟩
              unfold cgAlpha; rw [h1, h2, hr0, hst0r, hst0p, hAUv, hdotU, hdotU]
            | succ i ih =>
              obtain ⟨ihr, ihp, iha⟩ := ih
              have hr' : (cgIter A k x0 (i+1)).r = U *ᵥ (cgIter D w 0 (i+1)).r := by
                rw [hstr A, hstr D, ihr, ihp, iha, mulVec_sub, mulVec_smul, hAUv]
              have hp' : (cgIter A k x0 (i+1)).p = U *ᵥ (cgIter D w 0 (i+1)).p := by
                rw [hstp A, hstp D, hr', ihr, ihp, hdotU, hdotU, mulVec_add, mulVec_smul]
              refine ⟨hr', hp', ?_⟩
              unfold cgAlpha; rw [hr', hp', hAUv, hdotU, hdotU]
          refine ⟨x0, fun i hi h => ?_, fun i hi => ?_⟩
          · rw [(htr i).1] at h; exact hwr i hi (hUinj _ h)
          · rw [(htr (i+1)).2.2, (htr i).2.2]
            obtain ⟨-, -, hα⟩ := hfacts w n hwr i (by omega)
            rw [div_lt_one hα]; exact hwα i hi
