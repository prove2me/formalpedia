-- Prove2me | solution 1 for SharpQCap.lemma_S4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:15:43.844711+00:00
-- url     : https://prove2.me/submissions/23fb0c55-3e7f-41e0-a5b0-900542132628

import Mathlib
import Definitions.hex_4c.hex_de.Def_SharpQCap_Boolean
import Definitions.hex_a5.hex_61.Def_SharpQCap_Placements

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Matrix

namespace SharpQCap
namespace S4

section Abstract

variable {R C X Y Z Ex Ey : Type} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  [Fintype Ex] [DecidableEq Ex] [Fintype Ey] [DecidableEq Ey]

/-- isometry of a column block of a matrix with orthonormal columns -/
lemma block_iso (Ux : Matrix (R × Ex) (C × X) ℂ) (hUx : Uxᴴ * Ux = 1) (c : C) (γ : X → ℂ) :
    ∑ k, ‖∑ xp, Ux k (c, xp) * γ xp‖ ^ 2 = ∑ xp, ‖γ xp‖ ^ 2 := by
  have h1 : ∀ k, (‖∑ xp, Ux k (c, xp) * γ xp‖ ^ 2 : ℝ) =
      ((∑ xp, Ux k (c, xp) * γ xp) * star (∑ xp, Ux k (c, xp) * γ xp)).re := by
    intro k
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have h2 : ∀ xp, (‖γ xp‖ ^ 2 : ℝ) = (γ xp * star (γ xp)).re := by
    intro xp
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp only [h1, h2]
  rw [← Complex.re_sum, ← Complex.re_sum]
  congr 1
  simp only [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  have h3 : ∀ xp xp', ∑ k, Ux k (c, xp) * star (Ux k (c, xp')) = if xp = xp' then 1 else 0 := by
    intro xp xp'
    have := congrFun (congrFun hUx (c, xp')) (c, xp)
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [Matrix.conjTranspose_apply] at this
    rw [show (∑ k, Ux k (c, xp) * star (Ux k (c, xp'))) = ∑ k, star (Ux k (c, xp')) * Ux k (c, xp)
      from Finset.sum_congr rfl (fun k _ => mul_comm _ _), this]
    by_cases h : xp = xp'
    · subst h; simp
    · rw [if_neg (fun h' => h (Prod.ext_iff.mp h').2.symm), if_neg h]
  calc ∑ k, ∑ xp', ∑ xp, Ux k (c, xp) * γ xp * (star (Ux k (c, xp')) * star (γ xp'))
      = ∑ xp', ∑ xp, ∑ k, Ux k (c, xp) * γ xp * (star (Ux k (c, xp')) * star (γ xp')) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun xp' _ => ?_)
        rw [Finset.sum_comm]
    _ = ∑ xp', ∑ xp, γ xp * star (γ xp') * ∑ k, Ux k (c, xp) * star (Ux k (c, xp')) := by
        refine Finset.sum_congr rfl (fun xp' _ => Finset.sum_congr rfl (fun xp _ => ?_))
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        ring
    _ = ∑ xp, γ xp * star (γ xp) := by
        refine Finset.sum_congr rfl (fun xp' _ => ?_)
        simp only [h3, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

end Abstract

section KC

variable {R C X Y Z Ex Ey : Type} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  [Fintype Ex] [DecidableEq Ex] [Fintype Ey] [DecidableEq Ey]

lemma cs_sum {T : Type} [Fintype T] (a b : T → ℂ) :
    ‖∑ t, a t * star (b t)‖ ≤ Real.sqrt (∑ t, ‖a t‖ ^ 2) * Real.sqrt (∑ t, ‖b t‖ ^ 2) := by
  calc ‖∑ t, a t * star (b t)‖ ≤ ∑ t, ‖a t‖ * ‖b t‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl (fun t _ => ?_)
        rw [norm_mul, norm_star]
    _ ≤ Real.sqrt (∑ t, ‖a t‖ ^ 2) * Real.sqrt (∑ t, ‖b t‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _

lemma kc_bound (Ux : Matrix (R × Ex) (C × X) ℂ) (hUx : Uxᴴ * Ux = 1)
    (Uy : Matrix (R × Ey) (C × Y) ℂ) (hUy : Uyᴴ * Uy = 1)
    (α : Ex → Y → Z → ℂ) (β : Ey → X → Z → ℂ) :
    ‖∑ r, ∑ c, ∑ xp, ∑ yp, ∑ z, (∑ e, Ux (r, e) (c, xp) * star (α e yp z)) *
        (∑ f, star (Uy (r, f) (c, yp)) * β f xp z)‖ ≤
      (Fintype.card C : ℝ) * Real.sqrt (∑ e, ∑ yp, ∑ z, ‖α e yp z‖ ^ 2) *
        Real.sqrt (∑ f, ∑ xp, ∑ z, ‖β f xp z‖ ^ 2) := by
  set A : C → Z → (R × Ex) × Ey → ℂ := fun c z t =>
    ∑ xp, Ux t.1 (c, xp) * β t.2 xp z with hA
  set Bv : C → Z → (R × Ex) × Ey → ℂ := fun c z t =>
    ∑ yp, Uy (t.1.1, t.2) (c, yp) * α t.1.2 yp z with hB
  -- rearrangement
  have hre : ∑ r, ∑ c, ∑ xp, ∑ yp, ∑ z, (∑ e, Ux (r, e) (c, xp) * star (α e yp z)) *
        (∑ f, star (Uy (r, f) (c, yp)) * β f xp z) =
      ∑ c, ∑ z, ∑ t, A c z t * star (Bv c z t) := by
    simp only [hA, hB, Finset.sum_mul, Finset.mul_sum, star_sum, star_mul', Fintype.sum_prod_type]
    let σ : (R × C × X × Y × Z × Ey × Ex) ≃ (C × Z × R × Ex × Ey × Y × X) :=
      { toFun := fun t => (t.2.1, t.2.2.2.2.1, t.1, t.2.2.2.2.2.2, t.2.2.2.2.2.1, t.2.2.2.1, t.2.2.1)
        invFun := fun s => (s.2.2.1, s.1, s.2.2.2.2.2.2, s.2.2.2.2.2.1, s.2.1, s.2.2.2.2.1, s.2.2.2.1)
        left_inv := fun t => rfl
        right_inv := fun t => rfl }
    have key := Fintype.sum_equiv σ
      (fun t : (R × C × X × Y × Z × Ey × Ex) =>
        Ux (t.1, t.2.2.2.2.2.2) (t.2.1, t.2.2.1) * star (α t.2.2.2.2.2.2 t.2.2.2.1 t.2.2.2.2.1) *
          (star (Uy (t.1, t.2.2.2.2.2.1) (t.2.1, t.2.2.2.1)) * β t.2.2.2.2.2.1 t.2.2.1 t.2.2.2.2.1))
      (fun s : (C × Z × R × Ex × Ey × Y × X) =>
        Ux (s.2.2.1, s.2.2.2.1) (s.1, s.2.2.2.2.2.2) * β s.2.2.2.2.1 s.2.2.2.2.2.2 s.2.1 *
          (star (Uy (s.2.2.1, s.2.2.2.2.1) (s.1, s.2.2.2.2.2.1)) *
            star (α s.2.2.2.1 s.2.2.2.2.2.1 s.2.1)))
      (fun t => by simp only [σ, Equiv.coe_fn_mk]; ring)
    simp only [Fintype.sum_prod_type] at key
    exact key
  rw [hre]
  set na : Z → ℝ := fun z => Real.sqrt (∑ e, ∑ yp, ‖α e yp z‖ ^ 2) with hna
  set nb : Z → ℝ := fun z => Real.sqrt (∑ f, ∑ xp, ‖β f xp z‖ ^ 2) with hnb
  have hA2 : ∀ c z, ∑ t, ‖A c z t‖ ^ 2 = ∑ f, ∑ xp, ‖β f xp z‖ ^ 2 := by
    intro c z
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun f _ => ?_)
    exact block_iso Ux hUx c (fun xp => β f xp z)
  have hB2 : ∀ c z, ∑ t, ‖Bv c z t‖ ^ 2 = ∑ e, ∑ yp, ‖α e yp z‖ ^ 2 := by
    intro c z
    let τ : (R × Ex) × Ey ≃ Ex × (R × Ey) :=
      { toFun := fun t => (t.1.2, (t.1.1, t.2))
        invFun := fun s => ((s.2.1, s.1), s.2.2)
        left_inv := fun t => rfl
        right_inv := fun s => rfl }
    rw [Fintype.sum_equiv τ (fun t => ‖Bv c z t‖ ^ 2) (fun s : Ex × (R × Ey) =>
      ‖∑ yp, Uy s.2 (c, yp) * α s.1 yp z‖ ^ 2) (fun t => rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    exact block_iso Uy hUy c (fun yp => α e yp z)
  have hT : ∀ c z, ‖∑ t, A c z t * star (Bv c z t)‖ ≤ nb z * na z := by
    intro c z
    have := cs_sum (A c z) (Bv c z)
    rw [hA2, hB2] at this
    exact this
  calc ‖∑ c, ∑ z, ∑ t, A c z t * star (Bv c z t)‖
      ≤ ∑ c : C, ∑ z, nb z * na z := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun c _ => ?_))
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun z _ => hT c z))
    _ = (Fintype.card C : ℝ) * ∑ z, nb z * na z := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (Fintype.card C : ℝ) * (Real.sqrt (∑ z, nb z ^ 2) * Real.sqrt (∑ z, na z ^ 2)) := by
        apply mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (Nat.cast_nonneg _)
    _ = (Fintype.card C : ℝ) * Real.sqrt (∑ e, ∑ yp, ∑ z, ‖α e yp z‖ ^ 2) *
        Real.sqrt (∑ f, ∑ xp, ∑ z, ‖β f xp z‖ ^ 2) := by
        have e1 : ∑ z, nb z ^ 2 = ∑ f, ∑ xp, ∑ z, ‖β f xp z‖ ^ 2 := by
          simp only [hnb]
          rw [show (∑ z, Real.sqrt (∑ f, ∑ xp, ‖β f xp z‖ ^ 2) ^ 2) =
              ∑ z, ∑ f, ∑ xp, ‖β f xp z‖ ^ 2 from Finset.sum_congr rfl (fun z _ =>
                Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))))]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun f _ => ?_)
          rw [Finset.sum_comm]
        have e2 : ∑ z, na z ^ 2 = ∑ e, ∑ yp, ∑ z, ‖α e yp z‖ ^ 2 := by
          simp only [hna]
          rw [show (∑ z, Real.sqrt (∑ e, ∑ yp, ‖α e yp z‖ ^ 2) ^ 2) =
              ∑ z, ∑ e, ∑ yp, ‖α e yp z‖ ^ 2 from Finset.sum_congr rfl (fun z _ =>
                Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))))]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun e _ => ?_)
          rw [Finset.sum_comm]
        rw [e1, e2]
        ring

end KC

section Vec

variable {m k : Type} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]

/-- squared norm of a vector -/
noncomputable def nsq (v : m → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

/-- inner product -/
def ip (a b : m → ℂ) : ℂ := ∑ i, star (a i) * b i

lemma nsq_nonneg (v : m → ℂ) : 0 ≤ nsq v := Finset.sum_nonneg (fun _ _ => by positivity)

lemma ip_self (a : m → ℂ) : ip a a = (nsq a : ℂ) := by
  unfold ip nsq
  push_cast
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  ring

lemma ip_cs (a b : m → ℂ) : ‖ip a b‖ ≤ Real.sqrt (nsq a) * Real.sqrt (nsq b) := by
  unfold ip nsq
  have h := cs_sum b a
  rw [mul_comm (Real.sqrt _)]
  calc ‖∑ i, star (a i) * b i‖ = ‖∑ i, b i * star (a i)‖ := by
        congr 1
        exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    _ ≤ _ := h

lemma ip_adj (A : Matrix m k ℂ) (w : k → ℂ) (u : m → ℂ) :
    ip (A *ᵥ w) u = ip w (Aᴴ *ᵥ u) := by
  unfold ip
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul',
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

lemma coiso_adj_nsq (Xm : Matrix m k ℂ) (hX : Xm * Xmᴴ = 1) (u : m → ℂ) :
    nsq (Xmᴴ *ᵥ u) = nsq u := by
  have h : ip (Xmᴴ *ᵥ u) (Xmᴴ *ᵥ u) = ip u u := by
    rw [ip_adj, Matrix.conjTranspose_conjTranspose, Matrix.mulVec_mulVec, hX, Matrix.one_mulVec]
  rw [ip_self, ip_self] at h
  exact_mod_cast h

lemma coiso_nsq_le (Xm : Matrix m k ℂ) (hX : Xm * Xmᴴ = 1) (w : k → ℂ) :
    nsq (Xm *ᵥ w) ≤ nsq w := by
  have h1 : ip (Xm *ᵥ w) (Xm *ᵥ w) = ip w (Xmᴴ *ᵥ (Xm *ᵥ w)) := ip_adj _ _ _
  rw [ip_self] at h1
  have h2 := ip_cs w (Xmᴴ *ᵥ (Xm *ᵥ w))
  rw [← h1, coiso_adj_nsq Xm hX, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (nsq_nonneg _)] at h2
  have hs := Real.sq_sqrt (nsq_nonneg (Xm *ᵥ w))
  have hs2 := Real.sqrt_nonneg (nsq (Xm *ᵥ w))
  have hs3 := Real.sqrt_nonneg (nsq w)
  have : Real.sqrt (nsq (Xm *ᵥ w)) ≤ Real.sqrt (nsq w) := by
    rcases eq_or_lt_of_le hs2 with h0 | hpos
    · rw [← h0]; exact hs3
    · nlinarith
  have := Real.sqrt_le_sqrt_iff (nsq_nonneg w) |>.mp this
  exact this

end Vec

section AbsProj

variable {R C X Y Z Ex Ey : Type} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  [Fintype Ex] [DecidableEq Ex] [Fintype Ey] [DecidableEq Ey]
  (M : ℕ) (Ux : Matrix (R × Ex) (C × X) ℂ) (Uy : Matrix (R × Ey) (C × Y) ℂ)

noncomputable def sM : ℂ := (((Real.sqrt M)⁻¹ : ℝ) : ℂ)

lemma sM_sq : star (sM M) * sM M = (M : ℂ)⁻¹ := by
  unfold sM
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (Nat.cast_nonneg M)]
  push_cast
  rfl

noncomputable def Ptx : Matrix (R × C × X × Y × Z) (R × C × X × Y × Z) ℂ :=
  Matrix.of fun t t' => if t.2.2.2.1 = t'.2.2.2.1 ∧ t.2.2.2.2 = t'.2.2.2.2 then
    (M : ℂ)⁻¹ * ∑ e, star (Ux (t.1, e) (t.2.1, t.2.2.1)) * Ux (t'.1, e) (t'.2.1, t'.2.2.1) else 0

noncomputable def Pty : Matrix (R × C × X × Y × Z) (R × C × X × Y × Z) ℂ :=
  Matrix.of fun t t' => if t.2.2.1 = t'.2.2.1 ∧ t.2.2.2.2 = t'.2.2.2.2 then
    (M : ℂ)⁻¹ * ∑ f, star (Uy (t.1, f) (t.2.1, t.2.2.2.1)) * Uy (t'.1, f) (t'.2.1, t'.2.2.2.1) else 0

noncomputable def Xm : Matrix (Ex × Y × Z) (R × C × X × Y × Z) ℂ :=
  Matrix.of fun a t => if t.2.2.2.1 = a.2.1 ∧ t.2.2.2.2 = a.2.2 then
    sM M * Ux (t.1, a.1) (t.2.1, t.2.2.1) else 0

noncomputable def Ym : Matrix (Ey × X × Z) (R × C × X × Y × Z) ℂ :=
  Matrix.of fun a t => if t.2.2.1 = a.2.1 ∧ t.2.2.2.2 = a.2.2 then
    sM M * Uy (t.1, a.1) (t.2.1, t.2.2.2.1) else 0

lemma Ptx_eq : Ptx (Z := Z) (Y := Y) M Ux =
    (Xm (Z := Z) (Y := Y) M Ux)ᴴ * Xm (Z := Z) (Y := Y) M Ux := by
  refine Matrix.ext (fun t t' => ?_)
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, Ptx, Xm, Matrix.of_apply, Fintype.sum_prod_type]
  by_cases h : t.2.2.2.1 = t'.2.2.2.1 ∧ t.2.2.2.2 = t'.2.2.2.2
  · rw [if_pos h, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [Finset.sum_eq_single t.2.2.2.1, Finset.sum_eq_single t.2.2.2.2]
    · rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨h.1.symm, h.2.symm⟩, star_mul', ← sM_sq M]
      ring
    · intro b _ hb
      rw [if_neg (fun h' => hb h'.2.symm)]
      simp
    · simp
    · intro b _ hb
      apply Finset.sum_eq_zero
      intro z _
      rw [if_neg (fun h' => hb h'.1.symm)]
      simp
    · simp
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro e _
    apply Finset.sum_eq_zero
    intro yp _
    apply Finset.sum_eq_zero
    intro z _
    by_cases h1 : t.2.2.2.1 = yp ∧ t.2.2.2.2 = z
    · have h2 : ¬(t'.2.2.2.1 = yp ∧ t'.2.2.2.2 = z) :=
        fun h2 => h ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
      rw [if_neg h2]
      simp
    · rw [if_neg h1]
      simp

end AbsProj

section AbsProj2

variable {R C X Y Z Ex Ey : Type} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  [Fintype Ex] [DecidableEq Ex] [Fintype Ey] [DecidableEq Ey]
  (M : ℕ) (Ux : Matrix (R × Ex) (C × X) ℂ) (Uy : Matrix (R × Ey) (C × Y) ℂ)

lemma Pty_eq : Pty (Z := Z) (X := X) M Uy =
    (Ym (Z := Z) (X := X) M Uy)ᴴ * Ym (Z := Z) (X := X) M Uy := by
  refine Matrix.ext (fun t t' => ?_)
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, Pty, Ym, Matrix.of_apply, Fintype.sum_prod_type]
  by_cases h : t.2.2.1 = t'.2.2.1 ∧ t.2.2.2.2 = t'.2.2.2.2
  · rw [if_pos h, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun f _ => ?_)
    rw [Finset.sum_eq_single t.2.2.1, Finset.sum_eq_single t.2.2.2.2]
    · rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨h.1.symm, h.2.symm⟩, star_mul', ← sM_sq M]
      ring
    · intro b _ hb
      rw [if_neg (fun h' => hb h'.2.symm)]
      simp
    · simp
    · intro b _ hb
      apply Finset.sum_eq_zero
      intro z _
      rw [if_neg (fun h' => hb h'.1.symm)]
      simp
    · simp
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro e _
    apply Finset.sum_eq_zero
    intro xp _
    apply Finset.sum_eq_zero
    intro z _
    by_cases h1 : t.2.2.1 = xp ∧ t.2.2.2.2 = z
    · have h2 : ¬(t'.2.2.1 = xp ∧ t'.2.2.2.2 = z) :=
        fun h2 => h ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
      rw [if_neg h2]
      simp
    · rw [if_neg h1]
      simp

lemma Xm_coiso (hU2 : Ux * Uxᴴ = 1) (hM : 1 ≤ M) (hR : Fintype.card R = M) :
    Xm (Z := Z) (Y := Y) M Ux * (Xm (Z := Z) (Y := Y) M Ux)ᴴ = 1 := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  refine Matrix.ext (fun a a' => ?_)
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Xm, Matrix.of_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  have h1 : ∀ (r : R) (c : C) (xp : X), ∑ yp : Y, ∑ z : Z,
      (if yp = a.2.1 ∧ z = a.2.2 then sM M * Ux (r, a.1) (c, xp) else 0) *
        star (if yp = a'.2.1 ∧ z = a'.2.2 then sM M * Ux (r, a'.1) (c, xp) else 0) =
      if a.2.1 = a'.2.1 ∧ a.2.2 = a'.2.2 then
        (M : ℂ)⁻¹ * (Ux (r, a.1) (c, xp) * star (Ux (r, a'.1) (c, xp))) else 0 := by
    intro r c xp
    rw [Finset.sum_eq_single a.2.1, Finset.sum_eq_single a.2.2]
    · rw [if_pos ⟨rfl, rfl⟩]
      by_cases h : a.2.1 = a'.2.1 ∧ a.2.2 = a'.2.2
      · rw [if_pos h, if_pos h, star_mul', ← sM_sq M]
        ring
      · rw [if_neg h, if_neg h]
        simp
    · intro b _ hb
      rw [if_neg (fun h' => hb h'.2)]
      simp
    · simp
    · intro b _ hb
      apply Finset.sum_eq_zero
      intro z _
      rw [if_neg (fun h' => hb h'.1)]
      simp
    · simp
  simp only [h1]
  have h2 : ∀ r : R, ∑ c : C, ∑ xp : X, Ux (r, a.1) (c, xp) * star (Ux (r, a'.1) (c, xp)) =
      if a.1 = a'.1 then 1 else 0 := by
    intro r
    have := congrFun (congrFun hU2 (r, a.1)) (r, a'.1)
    rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type] at this
    simp only [Matrix.conjTranspose_apply] at this
    rw [this]
    by_cases h : a.1 = a'.1
    · rw [if_pos (by rw [h]), if_pos h]
    · rw [if_neg (fun h' => h (Prod.ext_iff.mp h').2), if_neg h]
  by_cases h : a.2.1 = a'.2.1 ∧ a.2.2 = a'.2.2
  · simp only [if_pos h]
    simp only [← Finset.mul_sum, h2, Finset.sum_ite_irrel, Finset.sum_const, Finset.card_univ]
    by_cases he : a.1 = a'.1
    · have haa : a = a' := Prod.ext he (Prod.ext h.1 h.2)
      rw [if_pos haa]
      simp only [he, if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      rw [hR]
      field_simp
    · rw [if_neg he, if_neg (fun h' => he (congrArg Prod.fst h'))]
      simp
  · simp only [if_neg h, Finset.sum_const_zero]
    rw [if_neg (fun h' => h ⟨congrArg (fun q => q.2.1) h', congrArg (fun q => q.2.2) h'⟩)]

lemma Ym_coiso (hU2 : Uy * Uyᴴ = 1) (hM : 1 ≤ M) (hR : Fintype.card R = M) :
    Ym (Z := Z) (X := X) M Uy * (Ym (Z := Z) (X := X) M Uy)ᴴ = 1 := by
  refine Matrix.ext (fun a a' => ?_)
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Ym, Matrix.of_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  have h1 : ∀ (r : R) (c : C), ∑ xp : X, ∑ yp : Y, ∑ z : Z,
      (if xp = a.2.1 ∧ z = a.2.2 then sM M * Uy (r, a.1) (c, yp) else 0) *
        star (if xp = a'.2.1 ∧ z = a'.2.2 then sM M * Uy (r, a'.1) (c, yp) else 0) =
      if a.2.1 = a'.2.1 ∧ a.2.2 = a'.2.2 then
        (M : ℂ)⁻¹ * ∑ yp : Y, (Uy (r, a.1) (c, yp) * star (Uy (r, a'.1) (c, yp))) else 0 := by
    intro r c
    rw [Finset.sum_eq_single a.2.1]
    · have h3 : ∀ yp : Y, ∑ z : Z,
          (if a.2.1 = a.2.1 ∧ z = a.2.2 then sM M * Uy (r, a.1) (c, yp) else 0) *
            star (if a.2.1 = a'.2.1 ∧ z = a'.2.2 then sM M * Uy (r, a'.1) (c, yp) else 0) =
          if a.2.1 = a'.2.1 ∧ a.2.2 = a'.2.2 then
            (M : ℂ)⁻¹ * (Uy (r, a.1) (c, yp) * star (Uy (r, a'.1) (c, yp))) else 0 := by
        intro yp
        rw [Finset.sum_eq_single a.2.2]
        · rw [if_pos ⟨rfl, rfl⟩]
          by_cases h : a.2.1 = a'.2.1 ∧ a.2.2 = a'.2.2
          · rw [if_pos h, if_pos h, star_mul', ← sM_sq M]
            ring
          · rw [if_neg h, if_neg h]
            simp
        · intro b _ hb
          rw [if_neg (fun h' => hb h'.2)]
          simp
        · simp
      rw [Finset.sum_congr rfl (fun yp _ => h3 yp)]
      by_cases h : a.2.1 = a'.2.1 ∧ a.2.2 = a'.2.2
      · simp only [if_pos h, Finset.mul_sum]
      · simp only [if_neg h, Finset.sum_const_zero]
    · intro b _ hb
      apply Finset.sum_eq_zero
      intro yp _
      apply Finset.sum_eq_zero
      intro z _
      rw [if_neg (fun h' => hb h'.1)]
      simp
    · simp
  simp only [h1]
  have h2 : ∀ r : R, ∑ c : C, ∑ yp : Y, Uy (r, a.1) (c, yp) * star (Uy (r, a'.1) (c, yp)) =
      if a.1 = a'.1 then 1 else 0 := by
    intro r
    have := congrFun (congrFun hU2 (r, a.1)) (r, a'.1)
    rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type] at this
    simp only [Matrix.conjTranspose_apply] at this
    rw [this]
    by_cases h : a.1 = a'.1
    · rw [if_pos (by rw [h]), if_pos h]
    · rw [if_neg (fun h' => h (Prod.ext_iff.mp h').2), if_neg h]
  by_cases h : a.2.1 = a'.2.1 ∧ a.2.2 = a'.2.2
  · simp only [if_pos h]
    simp only [← Finset.mul_sum, h2, Finset.sum_ite_irrel, Finset.sum_const, Finset.card_univ]
    by_cases he : a.1 = a'.1
    · have haa : a = a' := Prod.ext he (Prod.ext h.1 h.2)
      rw [if_pos haa]
      simp only [he, if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      rw [hR]
      have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
      field_simp
    · rw [if_neg he, if_neg (fun h' => he (congrArg Prod.fst h'))]
      simp
  · simp only [if_neg h, Finset.sum_const_zero]
    rw [if_neg (fun h' => h ⟨congrArg (fun q => q.2.1) h', congrArg (fun q => q.2.2) h'⟩)]

lemma XmAdj_apply (α : Ex × Y × Z → ℂ) (t : R × C × X × Y × Z) :
    ((Xm (Z := Z) (Y := Y) M Ux)ᴴ *ᵥ α) t =
      star (sM M) * ∑ e, star (Ux (t.1, e) (t.2.1, t.2.2.1)) * α (e, t.2.2.2.1, t.2.2.2.2) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Xm, Matrix.of_apply,
    Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Finset.sum_eq_single t.2.2.2.1, Finset.sum_eq_single t.2.2.2.2]
  · rw [if_pos ⟨rfl, rfl⟩, star_mul']
    ring
  · intro b _ hb
    rw [if_neg (fun h' => hb h'.2.symm)]
    simp
  · simp
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro z _
    rw [if_neg (fun h' => hb h'.1.symm)]
    simp
  · simp

lemma YmAdj_apply (β : Ey × X × Z → ℂ) (t : R × C × X × Y × Z) :
    ((Ym (Z := Z) (X := X) M Uy)ᴴ *ᵥ β) t =
      star (sM M) * ∑ f, star (Uy (t.1, f) (t.2.1, t.2.2.2.1)) * β (f, t.2.2.1, t.2.2.2.2) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Ym, Matrix.of_apply,
    Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  rw [Finset.sum_eq_single t.2.2.1, Finset.sum_eq_single t.2.2.2.2]
  · rw [if_pos ⟨rfl, rfl⟩, star_mul']
    ring
  · intro b _ hb
    rw [if_neg (fun h' => hb h'.2.symm)]
    simp
  · simp
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro z _
    rw [if_neg (fun h' => hb h'.1.symm)]
    simp
  · simp

lemma bilin (α : Ex × Y × Z → ℂ) (β : Ey × X × Z → ℂ) :
    ip ((Xm (Z := Z) (Y := Y) M Ux)ᴴ *ᵥ α) ((Ym (Z := Z) (X := X) M Uy)ᴴ *ᵥ β) =
      (M : ℂ)⁻¹ * ∑ r, ∑ c, ∑ xp, ∑ yp, ∑ z,
        (∑ e, Ux (r, e) (c, xp) * star (α (e, yp, z))) *
          (∑ f, star (Uy (r, f) (c, yp)) * β (f, xp, z)) := by
  unfold ip
  simp only [XmAdj_apply, YmAdj_apply, Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun xp _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun yp _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [star_mul', star_star, star_sum]
  simp only [star_mul', star_star]
  rw [← sM_sq M]
  have : star (sM M) = sM M := by
    unfold sM
    rw [Complex.star_def, Complex.conj_ofReal]
  rw [this]
  ring_nf

lemma nsq_prod3 {E1 E2 E3 : Type} [Fintype E1] [Fintype E2] [Fintype E3] (w : E1 × E2 × E3 → ℂ) :
    ∑ e, ∑ y, ∑ z, ‖w (e, y, z)‖ ^ 2 = nsq w := by
  unfold nsq
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Fintype.sum_prod_type]

lemma abs_bound (hUx : Uxᴴ * Ux = 1 ∧ Ux * Uxᴴ = 1) (hUy : Uyᴴ * Uy = 1 ∧ Uy * Uyᴴ = 1)
    (hM : 1 ≤ M) (hR : Fintype.card R = M) (v : R × C × X × Y × Z → ℂ) :
    Real.sqrt (nsq ((Ptx (Z := Z) (Y := Y) M Ux * Pty (Z := Z) (X := X) M Uy) *ᵥ v)) ≤
      min 1 ((Fintype.card C : ℝ) / M) * Real.sqrt (nsq v) := by
  have hX := Xm_coiso (Z := Z) (Y := Y) M Ux hUx.2 hM hR
  have hY := Ym_coiso (Z := Z) (X := X) M Uy hUy.2 hM hR
  rw [Ptx_eq, Pty_eq]
  set X0 := Xm (Z := Z) (Y := Y) M Ux with hX0
  set Y0 := Ym (Z := Z) (X := X) M Uy with hY0
  set a := Y0 *ᵥ v with ha_def
  set b := X0 *ᵥ (Y0ᴴ *ᵥ a) with hb_def
  have hPv : (X0ᴴ * X0 * (Y0ᴴ * Y0)) *ᵥ v = X0ᴴ *ᵥ b := by
    rw [hb_def, ha_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    simp only [Matrix.mul_assoc]
  rw [hPv, coiso_adj_nsq X0 hX]
  have ha : nsq a ≤ nsq v := coiso_nsq_le Y0 hY v
  have hb1 : nsq b ≤ nsq a := by
    calc nsq b ≤ nsq (Y0ᴴ *ᵥ a) := coiso_nsq_le X0 hX _
      _ = nsq a := coiso_adj_nsq Y0 hY a
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hb2 : Real.sqrt (nsq b) ≤ ((Fintype.card C : ℝ) / M) * Real.sqrt (nsq a) := by
    have e1 : ip (X0ᴴ *ᵥ b) (Y0ᴴ *ᵥ a) = ip b b := by
      rw [ip_adj, Matrix.conjTranspose_conjTranspose]
    have hbl := bilin M Ux Uy b a
    have hkc := kc_bound Ux hUx.1 Uy hUy.1 (fun e yp z => b (e, yp, z)) (fun f xp z => a (f, xp, z))
    rw [nsq_prod3, nsq_prod3] at hkc
    rw [e1, ip_self] at hbl
    have h3 : nsq b ≤ ((Fintype.card C : ℝ) / M) * Real.sqrt (nsq b) * Real.sqrt (nsq a) := by
      have := congrArg (fun z : ℂ => ‖z‖) hbl
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (nsq_nonneg _), norm_mul, norm_inv,
        Complex.norm_natCast] at this
      refine (le_of_eq this).trans ?_
      calc (M : ℝ)⁻¹ * ‖∑ r, ∑ c, ∑ xp, ∑ yp, ∑ z, (∑ e, Ux (r, e) (c, xp) * star (b (e, yp, z))) *
            (∑ f, star (Uy (r, f) (c, yp)) * a (f, xp, z))‖
          ≤ (M : ℝ)⁻¹ * ((Fintype.card C : ℝ) * Real.sqrt (nsq b) * Real.sqrt (nsq a)) :=
            mul_le_mul_of_nonneg_left hkc (by positivity)
        _ = ((Fintype.card C : ℝ) / M) * Real.sqrt (nsq b) * Real.sqrt (nsq a) := by ring
    have hsb := Real.sq_sqrt (nsq_nonneg b)
    have hsb0 := Real.sqrt_nonneg (nsq b)
    have hsa0 := Real.sqrt_nonneg (nsq a)
    rcases eq_or_lt_of_le hsb0 with h0 | hpos
    · rw [← h0]
      positivity
    · have : Real.sqrt (nsq b) * Real.sqrt (nsq b) ≤
          Real.sqrt (nsq b) * (((Fintype.card C : ℝ) / M) * Real.sqrt (nsq a)) := by
        nlinarith
      exact le_of_mul_le_mul_left this hpos
  have hsa : Real.sqrt (nsq a) ≤ Real.sqrt (nsq v) := Real.sqrt_le_sqrt ha
  have hsb : Real.sqrt (nsq b) ≤ Real.sqrt (nsq a) := Real.sqrt_le_sqrt hb1
  rw [min_mul_of_nonneg _ _ (Real.sqrt_nonneg _), one_mul]
  apply le_min (hsb.trans hsa)
  exact hb2.trans (mul_le_mul_of_nonneg_left hsa (by positivity))

end AbsProj2

section Transfer

variable {B : Type} [Fintype B] [DecidableEq B] {n : ℕ} (M : ℕ)
  (G E : (Fin n → Bool) → Type) [∀ x, Fintype (G x)] [∀ x, DecidableEq (G x)]
  [∀ x, Fintype (E x)] [∀ x, DecidableEq (E x)] (x y : Fin n → Bool) (hxy : x ≠ y)

abbrev Ag := {j : Fin n // x j = y j}
abbrev Dg := {j : Fin n // ¬ x j = y j}
abbrev Gr := (w : {w : {z : Fin n → Bool // z ≠ x} // w ≠ ⟨y, Ne.symm hxy⟩}) → G w.1.1

def mergeE : (Fin n → B) ≃ (Ag x y → B) × (Dg x y → B) :=
  Equiv.piEquivPiSubtypeProd (fun j => x j = y j) (fun _ => B)

lemma bool_ne (a b : Bool) (h : ¬ a = b) : b = !a := by
  cases a <;> cases b <;> simp_all

def selSplit : (Fin n → Bool → B) ≃ (Fin n → B) × (Fin n → B) where
  toFun b := (selectB x b, unselectB x b)
  invFun p := fun j t => if t = x j then p.1 j else p.2 j
  left_inv b := by
    funext j t
    by_cases h : t = x j
    · subst h
      simp [selectB]
    · have ht : t = !x j := bool_ne (x j) t (fun h' => h h'.symm)
      simp [h, unselectB, ht]
  right_inv p := by
    ext j
    · simp [selectB]
    · simp [unselectB]

def gsplit : ((z : Fin n → Bool) → G z) ≃ G x × G y × Gr G x y hxy :=
  (Equiv.piSplitAt x G).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.piSplitAt (⟨y, Ne.symm hxy⟩ : {z : Fin n → Bool // z ≠ x})
      (fun z : {z : Fin n → Bool // z ≠ x} => G z.1)))

def rearr {A1 A2 A3 A4 A5 A6 A7 A8 : Type} :
    A1 × ((A2 × A3) × (A4 × A5)) × (A6 × A7 × A8) ≃ A1 × A2 × (A3 × A6) × (A5 × A7) × (A4 × A8) where
  toFun t := (t.1, t.2.1.1.1, (t.2.1.1.2, t.2.2.1), (t.2.1.2.2, t.2.2.2.1), (t.2.1.2.1, t.2.2.2.2))
  invFun s := (s.1, ((s.2.1, s.2.2.1.1), (s.2.2.2.2.1, s.2.2.2.1.1)),
    (s.2.2.1.2, s.2.2.2.1.2, s.2.2.2.2.2))
  left_inv t := rfl
  right_inv s := rfl

def Psi : Htot n M B G ≃ Fin M × (Ag x y → B) × ((Dg x y → B) × G x) × ((Dg x y → B) × G y) ×
    ((Ag x y → B) × Gr G x y hxy) :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr
    ((selSplit x).trans (Equiv.prodCongr (mergeE x y) (mergeE x y))) (gsplit G x y hxy))).trans rearr

lemma Psi_apply (p : Htot n M B G) :
    Psi M G x y hxy p = (p.1, (mergeE x y (selectB x p.2.1)).1,
      ((mergeE x y (selectB x p.2.1)).2, p.2.2 x),
      ((mergeE x y (unselectB x p.2.1)).2, p.2.2 y),
      ((mergeE x y (unselectB x p.2.1)).1,
        fun w : {w : {z : Fin n → Bool // z ≠ x} // w ≠ ⟨y, Ne.symm hxy⟩} => p.2.2 w.1.1)) := rfl

lemma sel_x_eq (b : Fin n → Bool → B) :
    (mergeE x y).symm ((mergeE x y (selectB x b)).1, (mergeE x y (selectB x b)).2) = selectB x b := by
  rw [Prod.mk.eta, Equiv.symm_apply_apply]

lemma sel_y_eq (b : Fin n → Bool → B) :
    (mergeE x y).symm ((mergeE x y (selectB x b)).1, (mergeE x y (unselectB x b)).2) =
      selectB y b := by
  funext j
  simp only [mergeE, Equiv.piEquivPiSubtypeProd, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
  by_cases h : x j = y j
  · simp [h, selectB]
  · have := bool_ne (x j) (y j) h
    simp [h, selectB, unselectB, this]

lemma unsel_y_eq (b : Fin n → Bool → B) :
    unselectB y b =
      (mergeE x y).symm ((mergeE x y (unselectB x b)).1, (mergeE x y (selectB x b)).2) := by
  funext j
  simp only [mergeE, Equiv.piEquivPiSubtypeProd, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
  by_cases h : x j = y j
  · simp [h, unselectB]
  · have := bool_ne (x j) (y j) h
    simp [h, selectB, unselectB, this]

lemma g_x_iff (g g' : (z : Fin n → Bool) → G z) :
    (∀ z, z ≠ x → g z = g' z) ↔
      (g y = g' y ∧ (fun w : {w : {z : Fin n → Bool // z ≠ x} // w ≠ ⟨y, Ne.symm hxy⟩} => g w.1.1) =
        (fun w : {w : {z : Fin n → Bool // z ≠ x} // w ≠ ⟨y, Ne.symm hxy⟩} => g' w.1.1)) := by
  constructor
  · intro h
    exact ⟨h y (Ne.symm hxy), funext (fun w => h w.1.1 w.1.2)⟩
  · rintro ⟨h1, h2⟩ z hz
    by_cases hzy : z = y
    · subst hzy
      exact h1
    · have := congrFun h2 ⟨⟨z, hz⟩, fun h => hzy (congrArg Subtype.val h)⟩
      exact this

lemma g_y_iff (g g' : (z : Fin n → Bool) → G z) :
    (∀ z, z ≠ y → g z = g' z) ↔
      (g x = g' x ∧ (fun w : {w : {z : Fin n → Bool // z ≠ x} // w ≠ ⟨y, Ne.symm hxy⟩} => g w.1.1) =
        (fun w : {w : {z : Fin n → Bool // z ≠ x} // w ≠ ⟨y, Ne.symm hxy⟩} => g' w.1.1)) := by
  constructor
  · intro h
    refine ⟨h x hxy, funext (fun w => h w.1.1 ?_)⟩
    intro h'
    exact w.2 (Subtype.ext h')
  · rintro ⟨h1, h2⟩ z hz
    by_cases hzx : z = x
    · subst hzx
      exact h1
    · have := congrFun h2 ⟨⟨z, hzx⟩, fun h => hz (congrArg Subtype.val h)⟩
      exact this

end Transfer

section Transfer2

variable {B : Type} [Fintype B] [DecidableEq B] {n : ℕ} (M : ℕ)
  (G E : (Fin n → Bool) → Type) [∀ x, Fintype (G x)] [∀ x, DecidableEq (G x)]
  [∀ x, Fintype (E x)] [∀ x, DecidableEq (E x)]
  (U : ∀ x, Matrix (Fin M × E x) ((Fin n → B) × G x) ℂ) (x y : Fin n → Bool) (hxy : x ≠ y)

def colE (z : Fin n → Bool) : (Ag x y → B) × ((Dg x y → B) × G z) ≃ (Fin n → B) × G z :=
  (Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr (mergeE x y).symm (Equiv.refl _))

lemma colE_apply (z : Fin n → Bool) (q : (Ag x y → B) × ((Dg x y → B) × G z)) :
    colE G x y z q = ((mergeE x y).symm (q.1, q.2.1), q.2.2) := rfl

def Uxp : Matrix (Fin M × E x) ((Ag x y → B) × ((Dg x y → B) × G x)) ℂ :=
  (U x).submatrix (Equiv.refl _) (colE G x y x)

def Uyp : Matrix (Fin M × E y) ((Ag x y → B) × ((Dg x y → B) × G y)) ℂ :=
  (U y).submatrix (Equiv.refl _) (colE G x y y)

lemma unit_sub {K L L' : Type} [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]
    [Fintype L'] [DecidableEq L'] (V : Matrix K L ℂ) (e : L' ≃ L) (h : Vᴴ * V = 1 ∧ V * Vᴴ = 1) :
    (V.submatrix (Equiv.refl K) e)ᴴ * V.submatrix (Equiv.refl K) e = 1 ∧
      V.submatrix (Equiv.refl K) e * (V.submatrix (Equiv.refl K) e)ᴴ = 1 := by
  constructor
  · rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, h.1, Matrix.submatrix_one_equiv]
  · rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, h.2]
    exact Matrix.submatrix_one_equiv (Equiv.refl K)

lemma Px_entry (p p' : Htot n M B G) :
    placementProj G E U x p p' =
      Ptx (Z := (Ag x y → B) × Gr G x y hxy) (Y := (Dg x y → B) × G y) M (Uxp M G E U x y)
        (Psi M G x y hxy p) (Psi M G x y hxy p') := by
  unfold placementProj Ptx
  rw [Matrix.of_apply, Matrix.of_apply, Psi_apply, Psi_apply]
  simp only
  have hc : (unselectB x p.2.1 = unselectB x p'.2.1 ∧ ∀ z, z ≠ x → p.2.2 z = p'.2.2 z) ↔
      (((mergeE x y (unselectB x p.2.1)).2, p.2.2 y) = ((mergeE x y (unselectB x p'.2.1)).2, p'.2.2 y) ∧
        ((mergeE x y (unselectB x p.2.1)).1,
          fun w : {w : {z : Fin n → Bool // z ≠ x} // w ≠ ⟨y, Ne.symm hxy⟩} => p.2.2 w.1.1) =
        ((mergeE x y (unselectB x p'.2.1)).1,
          fun w : {w : {z : Fin n → Bool // z ≠ x} // w ≠ ⟨y, Ne.symm hxy⟩} => p'.2.2 w.1.1)) := by
    rw [g_x_iff G x y hxy, Prod.mk.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rw [h1]
      exact ⟨⟨rfl, h2⟩, ⟨rfl, h3⟩⟩
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      refine ⟨?_, h2, h4⟩
      apply (mergeE x y).injective
      exact Prod.ext h3 h1
  have hv : ∀ (q : Fin M × (Fin n → Bool → B) × ((z : Fin n → Bool) → G z)) (e : E x),
      Uxp M G E U x y (q.1, e) ((mergeE x y (selectB x q.2.1)).1,
        ((mergeE x y (selectB x q.2.1)).2, q.2.2 x)) = U x (q.1, e) (selectB x q.2.1, q.2.2 x) := by
    intro q e
    simp only [Uxp, Matrix.submatrix_apply, Equiv.refl_apply, colE_apply]
    rw [sel_x_eq]
  by_cases h : unselectB x p.2.1 = unselectB x p'.2.1 ∧ ∀ z, z ≠ x → p.2.2 z = p'.2.2 z
  · rw [if_pos h, if_pos (hc.mp h)]
    congr 1
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [hv p e, hv p' e]
  · rw [if_neg h, if_neg (fun h' => h (hc.mpr h'))]

lemma Py_entry (p p' : Htot n M B G) :
    placementProj G E U y p p' =
      Pty (Z := (Ag x y → B) × Gr G x y hxy) (X := (Dg x y → B) × G x) M (Uyp M G E U x y)
        (Psi M G x y hxy p) (Psi M G x y hxy p') := by
  unfold placementProj Pty
  rw [Matrix.of_apply, Matrix.of_apply, Psi_apply, Psi_apply]
  simp only
  have hc : (unselectB y p.2.1 = unselectB y p'.2.1 ∧ ∀ z, z ≠ y → p.2.2 z = p'.2.2 z) ↔
      (((mergeE x y (selectB x p.2.1)).2, p.2.2 x) = ((mergeE x y (selectB x p'.2.1)).2, p'.2.2 x) ∧
        ((mergeE x y (unselectB x p.2.1)).1,
          fun w : {w : {z : Fin n → Bool // z ≠ x} // w ≠ ⟨y, Ne.symm hxy⟩} => p.2.2 w.1.1) =
        ((mergeE x y (unselectB x p'.2.1)).1,
          fun w : {w : {z : Fin n → Bool // z ≠ x} // w ≠ ⟨y, Ne.symm hxy⟩} => p'.2.2 w.1.1)) := by
    rw [g_y_iff G x y hxy, Prod.mk.injEq, Prod.mk.injEq, unsel_y_eq x y p.2.1, unsel_y_eq x y p'.2.1]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h1' := (Prod.mk.injEq _ _ _ _).mp ((mergeE x y).symm.injective h1)
      exact ⟨⟨h1'.2, h2⟩, ⟨h1'.1, h3⟩⟩
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      refine ⟨?_, h2, h4⟩
      rw [h1, h3]
  have hv : ∀ (q : Fin M × (Fin n → Bool → B) × ((z : Fin n → Bool) → G z)) (f : E y),
      Uyp M G E U x y (q.1, f) ((mergeE x y (selectB x q.2.1)).1,
        ((mergeE x y (unselectB x q.2.1)).2, q.2.2 y)) = U y (q.1, f) (selectB y q.2.1, q.2.2 y) := by
    intro q f
    simp only [Uyp, Matrix.submatrix_apply, Equiv.refl_apply, colE_apply]
    rw [sel_y_eq]
  by_cases h : unselectB y p.2.1 = unselectB y p'.2.1 ∧ ∀ z, z ≠ y → p.2.2 z = p'.2.2 z
  · rw [if_pos h, if_pos (hc.mp h)]
    congr 1
    refine Finset.sum_congr rfl (fun f _ => ?_)
    rw [hv p f, hv p' f]
  · rw [if_neg h, if_neg (fun h' => h (hc.mpr h'))]

end Transfer2

section Final

lemma submatrix_mulVec_equiv' {H T : Type} [Fintype H] [Fintype T] (A : Matrix T T ℂ) (e : H ≃ T)
    (v : H → ℂ) : (A.submatrix e e) *ᵥ v = (A *ᵥ (v ∘ e.symm)) ∘ e := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp]
  exact Fintype.sum_equiv e _ _ (fun q => by rw [Equiv.symm_apply_apply])

lemma nsq_comp_equiv {H T : Type} [Fintype H] [Fintype T] (f : T → ℂ) (e : H ≃ T) :
    nsq (f ∘ e) = nsq f := by
  unfold nsq
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

lemma nsq_comp_symm {H T : Type} [Fintype H] [Fintype T] (v : H → ℂ) (e : H ≃ T) :
    nsq (v ∘ e.symm) = nsq v := by
  unfold nsq
  exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)

lemma norm_clm_eq {H : Type} [Fintype H] [DecidableEq H] (A : Matrix H H ℂ)
    (w : EuclideanSpace ℂ H) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A w‖ = Real.sqrt (nsq (A *ᵥ w.ofLp)) := by
  rw [EuclideanSpace.norm_eq]
  rfl

lemma norm_eq_nsq {H : Type} [Fintype H] (w : EuclideanSpace ℂ H) :
    ‖w‖ = Real.sqrt (nsq w.ofLp) := by
  rw [EuclideanSpace.norm_eq]
  rfl

theorem main_S4 {B : Type} [Fintype B] [DecidableEq B] (n M : ℕ)
    (G E : (Fin n → Bool) → Type) [∀ x, Fintype (G x)] [∀ x, DecidableEq (G x)]
    [∀ x, Fintype (E x)] [∀ x, DecidableEq (E x)]
    (U : ∀ x, Matrix (Fin M × E x) ((Fin n → B) × G x) ℂ)
    (hU : ∀ x, (U x)ᴴ * U x = 1 ∧ U x * (U x)ᴴ = 1)
    (x y : Fin n → Bool) (hxy : x ≠ y) :
    opNormC (placementProj G E U x * placementProj G E U y) ≤
      min 1 ((Fintype.card B : ℝ) ^ agree x y / M) := by
  have hc0 : 0 ≤ min 1 ((Fintype.card B : ℝ) ^ agree x y / M) :=
    le_min zero_le_one (by positivity)
  rcases Nat.eq_zero_or_pos M with hM0 | hMpos
  · subst hM0
    unfold opNormC
    apply ContinuousLinearMap.opNorm_le_bound _ hc0
    intro w
    have hE : IsEmpty (Htot n 0 B G) := inferInstance
    rw [norm_clm_eq, norm_eq_nsq]
    unfold nsq
    simp [Finset.univ_eq_empty]
  · have hM : 1 ≤ M := hMpos
    have hPx : placementProj G E U x =
        (Ptx (Z := (Ag x y → B) × Gr G x y hxy) (Y := (Dg x y → B) × G y) M
          (Uxp M G E U x y)).submatrix (Psi M G x y hxy) (Psi M G x y hxy) :=
      Matrix.ext (fun p p' => Px_entry M G E U x y hxy p p')
    have hPy : placementProj G E U y =
        (Pty (Z := (Ag x y → B) × Gr G x y hxy) (X := (Dg x y → B) × G x) M
          (Uyp M G E U x y)).submatrix (Psi M G x y hxy) (Psi M G x y hxy) :=
      Matrix.ext (fun p p' => Py_entry M G E U x y hxy p p')
    rw [hPx, hPy, Matrix.submatrix_mul_equiv]
    have hcard : (Fintype.card (Ag x y → B) : ℝ) = (Fintype.card B : ℝ) ^ agree x y := by
      rw [Fintype.card_fun, Fintype.card_subtype]
      push_cast
      rfl
    rw [← hcard]
    unfold opNormC
    apply ContinuousLinearMap.opNorm_le_bound _ (by rw [hcard]; exact hc0)
    intro w
    rw [norm_clm_eq, norm_eq_nsq, submatrix_mulVec_equiv', nsq_comp_equiv]
    have hb := abs_bound (Z := (Ag x y → B) × Gr G x y hxy) M (Uxp M G E U x y) (Uyp M G E U x y)
      (unit_sub (U x) (colE G x y x) (hU x)) (unit_sub (U y) (colE G x y y) (hU y)) hM
      (Fintype.card_fin M) (w.ofLp ∘ (Psi M G x y hxy).symm)
    rw [nsq_comp_symm] at hb
    exact hb

end Final

end S4
end SharpQCap

open SharpQCap
/-- **Lemma S4.** Overlap of two decoder placements: `‖P_x P_y‖ ≤ min{1, |B|^{s(x,y)}/M}`. -/
theorem solution {B : Type} [Fintype B] [DecidableEq B] (n M : ℕ)
    (G E : (Fin n → Bool) → Type) [∀ x, Fintype (G x)] [∀ x, DecidableEq (G x)]
    [∀ x, Fintype (E x)] [∀ x, DecidableEq (E x)]
    (U : ∀ x, Matrix (Fin M × E x) ((Fin n → B) × G x) ℂ)
    (hU : ∀ x, (U x)ᴴ * U x = 1 ∧ U x * (U x)ᴴ = 1)
    (x y : Fin n → Bool) (hxy : x ≠ y) :
    opNormC (placementProj G E U x * placementProj G E U y) ≤
      min 1 ((Fintype.card B : ℝ) ^ agree x y / M) :=
  SharpQCap.S4.main_S4 n M G E U hU x y hxy
