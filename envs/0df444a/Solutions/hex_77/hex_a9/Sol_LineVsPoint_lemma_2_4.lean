-- Prove2me | solution 1 for LineVsPoint.lemma_2_4
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T21:27:29.878116+00:00
-- url     : https://prove2.me/submissions/82f1b3cf-b493-4b26-9a01-0e07a31ed0ab

import Definitions.hex_5c.hex_9b.Def_LineVsPoint_LineTable
import Definitions.hex_bf.hex_dc.Def_LineVsPoint_lineRestrict

set_option autoImplicit false

universe u

namespace L24Aux
open MvPolynomial LineVsPoint

variable {F : Type u} [Field F]

lemma aeval_aeval {σ τ A : Type*} [CommRing A] [Algebra F A] (f : σ → MvPolynomial τ F)
    (g : τ → A) (p : MvPolynomial σ F) :
    aeval g (aeval f p) = aeval (fun i => aeval g (f i)) p := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

lemma ev0 (P : MvPolynomial (Fin 2) F) :
    Polynomial.eval 0 (finSuccEquiv F 1 P) = aeval ![(0 : MvPolynomial (Fin 1) F), X 0] P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [finSuccEquiv_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, hp, map_mul]
    congr 1
    fin_cases i
    · simp [finSuccEquiv_X_zero]
    · simp only [Fin.mk_one, aeval_X]
      rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, finSuccEquiv_X_succ]
      simp

lemma dvd0 (P : MvPolynomial (Fin 2) F) (h : aeval ![(0 : MvPolynomial (Fin 1) F), X 0] P = 0) :
    X 0 ∣ P := by
  have h1 : Polynomial.X ∣ finSuccEquiv F 1 P := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, ev0, h]
  obtain ⟨Q, hQ⟩ := h1
  refine ⟨(finSuccEquiv F 1).symm Q, ?_⟩
  apply (finSuccEquiv F 1).injective
  rw [hQ, map_mul, AlgEquiv.apply_symm_apply, finSuccEquiv_X_zero]

lemma inj1 : Function.Injective
    (aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial F)) : MvPolynomial (Fin 1) F →ₐ[F] _) := by
  have hc : (Polynomial.aeval (X 0 : MvPolynomial (Fin 1) F)).comp
      (aeval fun _ : Fin 1 => (Polynomial.X : Polynomial F)) = AlgHom.id F _ := by
    ext i
    fin_cases i
    simp
  have : Function.LeftInverse (Polynomial.aeval (X 0 : MvPolynomial (Fin 1) F))
      (aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial F))) := by
    intro p
    rw [← AlgHom.comp_apply, hc]
    rfl
  exact this.injective

/-- The linear form cutting out the line `a + t u`. -/
noncomputable def ell (a u : Fin 2 → F) : MvPolynomial (Fin 2) F :=
  C (u 0) * (X 1 - C (a 1)) - C (u 1) * (X 0 - C (a 0))

lemma factor (a u v : Fin 2 → F) (hδ : u 0 * v 1 - u 1 * v 0 ≠ 0) (R : MvPolynomial (Fin 2) F)
    (hR : lineRestrict a u R = 0) : ∃ S, R = ell a u * S := by
  set δ := u 0 * v 1 - u 1 * v 0 with hδdef
  let σf : Fin 2 → MvPolynomial (Fin 2) F := fun i => C (a i) + C (u i) * X 1 + C (v i) * X 0
  let τf : Fin 2 → MvPolynomial (Fin 2) F :=
    ![C δ⁻¹ * (C (u 0) * (X 1 - C (a 1)) - C (u 1) * (X 0 - C (a 0))),
      C δ⁻¹ * (C (v 1) * (X 0 - C (a 0)) - C (v 0) * (X 1 - C (a 1)))]
  have hinv : (C δ⁻¹ : MvPolynomial (Fin 2) F) * (C (u 0) * C (v 1) - C (u 1) * C (v 0)) = 1 := by
    rw [← map_mul, ← map_mul, ← map_sub, ← map_mul, ← hδdef, inv_mul_cancel₀ hδ, map_one]
  have hround : ∀ P, aeval τf (aeval σf P) = P := by
    intro P
    rw [aeval_aeval]
    have : (fun i => aeval τf (σf i)) = X := by
      funext i
      fin_cases i
      · simp [σf, τf]
        linear_combination (X 0 - C (a 0)) * hinv
      · simp [σf, τf]
        linear_combination (X 1 - C (a 1)) * hinv
    rw [this, aeval_X_left_apply]
  have hP : aeval ![(0 : MvPolynomial (Fin 1) F), X 0] (aeval σf R) = 0 := by
    have h2 : aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial F))
        (aeval ![(0 : MvPolynomial (Fin 1) F), X 0] (aeval σf R)) = 0 := by
      rw [aeval_aeval, aeval_aeval, ← hR]
      unfold lineRestrict
      refine congrArg (fun f => aeval f R) ?_
      funext i
      fin_cases i <;> simp [σf]
    exact inj1 (h2.trans (map_zero _).symm)
  obtain ⟨S', hS'⟩ := dvd0 _ hP
  refine ⟨C δ⁻¹ * aeval τf S', ?_⟩
  have := congrArg (aeval τf) hS'
  rw [hround, map_mul, aeval_X] at this
  rw [this]
  simp only [τf, Matrix.cons_val_zero, ell]
  ring

lemma exists_v (u : Fin 2 → F) (hu : u ≠ 0) : ∃ v : Fin 2 → F, u 0 * v 1 - u 1 * v 0 ≠ 0 := by
  by_cases h0 : u 0 = 0
  · have h1 : u 1 ≠ 0 := by
      intro h1; apply hu; funext i; fin_cases i <;> simp [h0, h1]
    exact ⟨![1, 0], by simp [h0, h1]⟩
  · exact ⟨![0, 1], by simp [h0]⟩

lemma ell_restrict_eval (a u b w : Fin 2 → F) (h : lineRestrict b w (ell a u) = 0) (t : F) :
    u 0 * (b 1 + t * w 1 - a 1) = u 1 * (b 0 + t * w 0 - a 0) := by
  have := congrArg (Polynomial.eval t) h
  simp [lineRestrict, ell] at this
  linear_combination this

lemma mem_range_of (a u : Fin 2 → F) (hu : u ≠ 0) (x : Fin 2 → F)
    (hx : u 0 * (x 1 - a 1) = u 1 * (x 0 - a 0)) :
    x ∈ Set.range (fun t : F => a + t • u) := by
  by_cases h0 : u 0 = 0
  · have h1 : u 1 ≠ 0 := by
      intro h1; apply hu; funext i; fin_cases i <;> simp [h0, h1]
    have hx0 : x 0 = a 0 := by
      rw [h0, zero_mul] at hx
      have := (mul_eq_zero.1 hx.symm).resolve_left h1
      linear_combination this
    refine ⟨(x 1 - a 1) / u 1, ?_⟩
    funext i
    fin_cases i
    · simp [h0, hx0]
    · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
  · refine ⟨(x 0 - a 0) / u 0, ?_⟩
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination (-1 : F) * hx

lemma line_eq [Fintype F] (π : LinePar F 2) (L L' : Line F 2)
    (h : lineRestrict (π.a L') (π.u L') (ell (π.a L) (π.u L)) = 0) : L' = L := by
  have hinj : ∀ M : Line F 2, Function.Injective (fun t : F => π.a M + t • π.u M) := by
    intro M t s hts
    exact smul_left_injective F (π.u_ne M) (add_left_cancel hts)
  apply AffFlat.ext
  have hsub : L'.carrier ⊆ L.carrier := by
    rw [π.range_eq L', π.range_eq L]
    rintro x ⟨t, rfl⟩
    apply mem_range_of _ _ (π.u_ne L)
    have := ell_restrict_eval _ _ _ _ h t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination this
  refine Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)
  rw [π.range_eq L', π.range_eq L, Set.ncard_range_of_injective (hinj L),
    Set.ncard_range_of_injective (hinj L')]

lemma ell_props (a u : Fin 2 → F) (hu : u ≠ 0) : ell a u ≠ 0 ∧ 1 ≤ (ell a u).totalDegree := by
  obtain ⟨v, hv⟩ := exists_v u hu
  have ha : eval a (ell a u) = 0 := by simp [ell]
  have hb : eval (a + v) (ell a u) ≠ 0 := by
    simp only [ell, map_sub, map_mul, eval_C, eval_X, Pi.add_apply]
    intro h; apply hv; linear_combination h
  refine ⟨fun h => hb (by rw [h, map_zero]), ?_⟩
  by_contra hd
  push Not at hd
  have hc := totalDegree_eq_zero_iff_eq_C.1 (by omega : (ell a u).totalDegree = 0)
  apply hb
  rw [hc, eval_C]
  rw [hc, eval_C] at ha
  exact ha

theorem main [Fintype F] (π : LinePar F 2) :
    ∀ (D : ℕ) (R : MvPolynomial (Fin 2) F), R.totalDegree ≤ D → ∀ U : Finset (Line F 2),
      D < U.card → (∀ L ∈ U, lineRestrict (π.a L) (π.u L) R = 0) → R = 0 := by
  classical
  intro D
  induction D with
  | zero =>
    intro R hR U hU hL
    obtain ⟨L, hLU⟩ := Finset.card_pos.1 hU
    have hc : R = C (R.coeff 0) := totalDegree_eq_zero_iff_eq_C.1 (by omega)
    have := hL L hLU
    rw [hc] at this ⊢
    simp [lineRestrict] at this
    simp [this]
  | succ n ih =>
    intro R hR U hU hL
    obtain ⟨L, hLU⟩ := Finset.card_pos.1 (by omega : 0 < U.card)
    obtain ⟨v, hv⟩ := exists_v (π.u L) (π.u_ne L)
    obtain ⟨S, hS⟩ := factor (π.a L) (π.u L) v hv R (hL L hLU)
    by_contra hR0
    have hS0 : S ≠ 0 := by
      rintro rfl; rw [mul_zero] at hS; exact hR0 hS
    obtain ⟨hl0, hl1⟩ := ell_props (π.a L) (π.u L) (π.u_ne L)
    have hdeg : S.totalDegree ≤ n := by
      have := totalDegree_mul_of_isDomain hl0 hS0
      rw [← hS] at this
      omega
    refine hS0 (ih S hdeg (U.erase L) (by rw [Finset.card_erase_of_mem hLU]; omega) ?_)
    intro L' hL'
    obtain ⟨hne, hL'U⟩ := Finset.mem_erase.1 hL'
    have h0 := hL L' hL'U
    rw [hS] at h0
    unfold lineRestrict at h0
    rw [map_mul] at h0
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd (line_eq π L L' h) hne
    · exact h

end L24Aux

theorem solution :
    ∀ (F : Type u) [Field F] [Fintype F] (π : LineVsPoint.LinePar F 2)
      (R : MvPolynomial (Fin 2) F) (D : ℕ),
      R.totalDegree ≤ D → ∀ U : Finset (LineVsPoint.Line F 2), D < U.card →
      (∀ L ∈ U, LineVsPoint.lineRestrict (π.a L) (π.u L) R = 0) → R = 0 := by
  intro F _ _ π R D hR U hU hL
  exact L24Aux.main π D R hR U hU hL

