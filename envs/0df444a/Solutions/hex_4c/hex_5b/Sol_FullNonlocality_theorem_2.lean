-- Prove2me | solution 1 for FullNonlocality.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T06:54:34.399564+00:00
-- url     : https://prove2.me/submissions/06db97b0-6834-4cd3-b5e3-3cb261cdbc3f

import Mathlib
import Definitions.hex_81.hex_76.Def_FullNonlocality_QuantumBehaviour
import Definitions.hex_0b.hex_da.Def_FullNonlocality_Antidistinguishable
import Definitions.hex_b6.hex_4d.Def_FullNonlocality_CondOp

set_option autoImplicit false

open Matrix BellDetEff.TwoParty
open scoped Kronecker ComplexOrder MatrixOrder

namespace FullNonlocality

private theorem det_sum {n n' m m' : ℕ}
    (α : Fin n → Fin m) (β : Fin n' → Fin m') (x : Fin n) (y : Fin n') :
    ∑ a, ∑ b, deterministic α β a b x y = 1 := by
  classical
  simp [deterministic, ite_and, eq_comm]

private theorem fully_iff {n n' m m' : ℕ}
    (p : Fin m → Fin m' → Fin n → Fin n' → ℝ) (hp : IsBehaviour p) :
    IsFullyNonlocal p ↔
      ∀ (α : Fin n → Fin m) (β : Fin n' → Fin m'), ∃ x y, p (α x) (β y) x y = 0 := by
  classical
  constructor
  · intro h α β
    by_contra! hpos
    let f : Fin n × Fin n' → ℝ := fun i => p (α i.1) (β i.2) i.1 i.2
    let s := insert (1 / 2 : ℝ) (Finset.univ.image f)
    have hs : s.Nonempty := Finset.insert_nonempty _ _
    let q := s.min' hs
    have hq : 0 < q := by
      have hh := s.min'_mem hs
      rcases Finset.mem_insert.mp hh with hh | hh
      · rw [show q = 1 / 2 from hh]; norm_num
      · obtain ⟨⟨x, y⟩, _, he⟩ := Finset.mem_image.mp hh
        rw [show q = f (x, y) from he.symm]
        exact lt_of_le_of_ne (hp.1 _ _ _ _) (Ne.symm (hpos x y))
    have hqle : q ≤ 1 / 2 := s.min'_le _ (Finset.mem_insert_self _ _)
    let d := deterministic α β
    let r := fun a b x y => (p a b x y - q * d a b x y) / (1 - q)
    have hlocal : IsLocal d := by
      refine ⟨fun a b => if a = α ∧ b = β then 1 else 0, ⟨?_, ?_⟩, ?_⟩
      · intro a b
        dsimp
        split <;> norm_num
      · simp [Finset.sum_ite_irrel, ite_and]
      · funext a b x y
        simp [localMix, ite_and, Finset.sum_ite_irrel, d]
    have hr : IsBehaviour r := by
      refine ⟨?_, ?_⟩
      · intro a b x y
        apply div_nonneg _ (by linarith)
        change 0 ≤ p a b x y - q * (if α x = a ∧ β y = b then 1 else 0)
        split
        · rename_i he
          rw [← he.1, ← he.2, mul_one, sub_nonneg]
          exact s.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_univ (x, y))))
        · simpa using hp.1 a b x y
      · intro x y
        dsimp [r]
        simp_rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hp.2, det_sum α β, mul_one, div_self (by linarith)]
    have hmem : q ∈ LocalWeights p := by
      refine ⟨hq.le, by linarith, d, r, hlocal, hr, ?_⟩
      intro a b x y
      dsimp [r]
      rw [← mul_div_assoc, mul_comm (1 - q), mul_div_cancel_right₀ _ (by linarith : 1 - q ≠ 0)]
      ring
    have hle := le_csSup (show BddAbove (LocalWeights p) from ⟨1, fun _ hw => hw.2.1⟩) hmem
    exact (not_le_of_gt hq) (h.2 ▸ hle)
  · intro h
    refine ⟨hp, ?_⟩
    have hzero : ∀ q ∈ LocalWeights p, q = 0 := by
      rintro q ⟨hq, hq', _, r, ⟨w, hw, rfl⟩, hr, he⟩
      by_contra hn
      have hex : ∃ α β, 0 < w α β := by
        by_contra! hz
        have hh : ∑ α, ∑ β, w α β ≤ 0 :=
          Finset.sum_nonpos fun α _ => Finset.sum_nonpos fun β _ => hz α β
        linarith [hw.2]
      obtain ⟨α, β, hw'⟩ := hex
      obtain ⟨x, y, hxy⟩ := h α β
      have hterm : w α β ≤ localMix w (α x) (β y) x y := by
        have hnn : ∀ (a : Fin n → Fin m) (b : Fin n' → Fin m'),
            0 ≤ w a b * deterministic a b (α x) (β y) x y := by
          intro a b
          apply mul_nonneg (hw.1 a b)
          simp [deterministic, apply_ite]
        calc
          w α β = w α β * deterministic α β (α x) (β y) x y := by simp [deterministic]
          _ ≤ ∑ b, w α b * deterministic α b (α x) (β y) x y :=
            Finset.single_le_sum (fun b _ => hnn α b) (Finset.mem_univ β)
          _ ≤ _ := Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => hnn a b)
            (Finset.mem_univ α)
      have hmul := mul_pos (lt_of_le_of_ne hq (Ne.symm hn)) (hw'.trans_le hterm)
      have hnn := mul_nonneg (sub_nonneg.mpr hq') (hr.1 (α x) (β y) x y)
      linarith [he (α x) (β y) x y]
    by_cases hex : (LocalWeights p).Nonempty
    · have hh : LocalWeights p = {0} := Set.eq_singleton_iff_unique_mem.mpr
        ⟨by obtain ⟨q, hq⟩ := hex; rwa [← hzero q hq], hzero⟩
      simp [localContent, hh]
    · simp [localContent, Set.not_nonempty_iff_eq_empty.mp hex]

private theorem trace_product_psd {ι : Type} [Fintype ι] [DecidableEq ι]
    {P Q : Matrix ι ι ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) : 0 ≤ (P * Q).trace := by
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP.nonneg
  rw [mul_assoc, Matrix.trace_mul_comm]
  exact (hQ.mul_mul_conjTranspose_same R).trace_nonneg

private theorem trace_cond {ιA ιB : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιB]
    (ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ)
    (E : Matrix ιA ιA ℂ) (F : Matrix ιB ιB ℂ) :
    (F * condOp ρ E).trace = ((E ⊗ₖ F) * ρ).trace := by
  have hs (a : ιA) (b j : ιB) :
      ((E ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρ) (a, j) (a, b) =
        ∑ i, E a i * ρ (i, j) (a, b) := by
    simp only [mul_apply, kronecker_apply, Fintype.sum_prod_type, one_apply]
    simp_rw [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    simp
  rw [trace, trace, Fintype.sum_prod_type]
  simp only [diag]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply]
  have hc (j : ιB) : condOp ρ E j b = ∑ a, ∑ i, E a i * ρ (i, j) (a, b) := by
    simp only [condOp, hs]
  simp only [hc, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem quantum_behaviour {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] {n n' mA mB : ℕ}
    (ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ) (hρ : IsDensityMatrix ρ)
    (A : Fin n → Fin mA → Matrix ιA ιA ℂ) (B : Fin n' → Fin mB → Matrix ιB ιB ℂ)
    (hA : ∀ x, IsPOVM (A x)) (hB : ∀ y, IsPOVM (B y)) :
    IsBehaviour (quantumBehaviour ρ A B) := by
  refine ⟨fun a b x y => (Complex.nonneg_iff.mp
    (trace_product_psd ((hA x).1 a |>.kronecker ((hB y).1 b)) hρ.1)).1, ?_⟩
  intro x y
  have kr : ∀ E : Matrix ιA ιA ℂ, ∑ b, E ⊗ₖ B y b = E ⊗ₖ 1 := by
    intro E
    rw [← (hB y).2]
    ext i j
    simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.mul_sum]
  have kl : ∑ a, A x a ⊗ₖ (1 : Matrix ιB ιB ℂ) = 1 := by
    rw [← one_kronecker_one, ← (hA x).2]
    ext i j
    simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]
  simp only [quantumBehaviour, ← Complex.re_sum, ← trace_sum, ← Finset.sum_mul,
    kr, kl, one_mul, hρ.2, Complex.one_re]

private theorem trace_zero_iff {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] {ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ}
    (hρ : ρ.PosSemidef) {E : Matrix ιA ιA ℂ} {F : Matrix ιB ιB ℂ}
    (hE : E.PosSemidef) (hF : F.PosSemidef) :
    (F * condOp ρ E).trace = 0 ↔ ((E ⊗ₖ F) * ρ).trace.re = 0 := by
  rw [trace_cond]
  have h := (Complex.nonneg_iff.mp (trace_product_psd (hE.kronecker hF) hρ)).2
  constructor
  · intro hz
    simp [hz]
  · intro hz
    exact Complex.ext (by simpa using hz) (by simpa using h.symm)

theorem _root_.solution {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ) (hρ : IsDensityMatrix ρ) :
    IsFullyNonlocalState ρ ↔
      ∃ (n mA : ℕ) (A : Fin n → Fin mA → Matrix ιA ιA ℂ), (∀ x, IsPOVM (A x)) ∧
        ∀ α : Fin n → Fin mA, IsAntidistinguishable (fun x => condOp ρ (A x (α x))) := by
  classical
  constructor
  · rintro ⟨n, n', mA, mB, A, B, hA, hB, hfull⟩
    refine ⟨n, mA, A, hA, fun α => ?_⟩
    have hz := (fully_iff _ hfull.1).mp hfull α
    have hex : ∃ y, ∀ b, ∃ x, quantumBehaviour ρ A B (α x) b x y = 0 := by
      by_contra! hh
      choose β hβ using hh
      obtain ⟨x, y, hp⟩ := hz β
      exact hβ y x hp
    obtain ⟨y, hy⟩ := hex
    choose f hf using hy
    let M : Fin n → Matrix ιB ιB ℂ := fun x => ∑ b, if f b = x then B y b else 0
    refine ⟨M, ⟨fun x => (Finset.sum_nonneg fun b _ => ?_).posSemidef, ?_⟩, fun x => ?_⟩
    · change 0 ≤ (if f b = x then B y b else 0)
      split
      · exact ((hB y).1 b).nonneg
      · exact le_rfl
    · rw [show ∑ x, M x = ∑ b, B y b by dsimp [M]; rw [Finset.sum_comm]; simp, (hB y).2]
    · simp only [M, Finset.sum_mul, trace_sum]
      apply Finset.sum_eq_zero
      intro b _
      split
      · rename_i hb
        subst x
        exact (trace_zero_iff hρ.1 ((hA _).1 _) ((hB y).1 b)).mpr (hf b)
      · simp
  · rintro ⟨n, mA, A, hA, h⟩
    let e := Fintype.equivFin (Fin n → Fin mA)
    choose M hM hz using h
    let B : Fin (Fintype.card (Fin n → Fin mA)) → Fin n → Matrix ιB ιB ℂ :=
      fun y => M (e.symm y)
    refine ⟨n, _, mA, n, A, B, hA, fun y => hM (e.symm y), ?_⟩
    apply (fully_iff _ (quantum_behaviour ρ hρ A B hA fun y => hM (e.symm y))).mpr
    intro α β
    refine ⟨β (e α), e α, ?_⟩
    exact (trace_zero_iff hρ.1 ((hA _).1 _) ((hM (e.symm (e α))).1 _)).mp (by
      simpa [B] using hz α (β (e α)))

end FullNonlocality
