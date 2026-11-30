-- Prove2me | solution 1 for FourBlockIP350.Main.Supplement.residue_convex_extensible
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:11:24.393717+00:00
-- url     : https://prove2.me/submissions/ccac2d78-c1ca-4c13-bd5d-742d56da183a

import Mathlib
import Definitions.hex_e7.hex_1c.Def_FourBlockIP350_Main_Decomposition
import Definitions.hex_21.hex_b7.Def_FourBlockIP350_Main_Penalty
import Definitions.hex_97.hex_30.Def_FourBlockIP350_Main_Supplement_SeparableIP
import Theorems.hex_43.hex_50.Thm_FourBlockIP350_Main_Supplement_two_point_majorization
import Theorems.hex_8d.hex_ed.Thm_FourBlockIP350_Main_coarse_convex_extension

namespace FourBlockIP350.Main.PEN2

open FourBlockIP350.Main
open scoped BigOperators

/-- sign of a coordinate -/
def sgn {V : Type} (δ : V → ℤ) (j : V) : ℤ := if δ j < 0 then -1 else 1

lemma sgn_sq {V : Type} (δ : V → ℤ) (j : V) : sgn δ j * sgn δ j = 1 := by
  unfold sgn; split_ifs <;> norm_num

lemma sgn_mul_self {V : Type} (δ : V → ℤ) (j : V) : sgn δ j * δ j = |δ j| := by
  unfold sgn; split_ifs with h
  · rw [abs_of_neg h]; ring
  · rw [abs_of_nonneg (not_lt.mp h)]; ring

lemma abs_sgn {V : Type} (δ : V → ℤ) (j : V) : |sgn δ j| = 1 := by
  unfold sgn; split_ifs <;> norm_num

/-- the sign-flipped n-fold -/
def flip {k n : ℕ} (Q : NFold k n) (δ : LocalCol k n → ℤ) : NFold k n :=
  ⟨fun i a b => sgn δ (i, b) * Q.B i a b, fun i a b => sgn δ (i, b) * Q.D i a b⟩

lemma flip_matrix {k n : ℕ} (Q : NFold k n) (δ : LocalCol k n → ℤ) (r : BlockRow k n)
    (j : LocalCol k n) : (flip Q δ).matrix r j = sgn δ j * Q.matrix r j := by
  obtain ⟨o, a⟩ := r
  obtain ⟨i, b⟩ := j
  cases o with
  | none => simp [NFold.matrix, flip]
  | some i' =>
    simp only [NFold.matrix, flip]
    split_ifs with h
    · subst h; rfl
    · simp

lemma flip_bounded {k n Δ : ℕ} (Q : NFold k n) (hQ : Q.Bounded Δ) (δ : LocalCol k n → ℤ) :
    (flip Q δ).Bounded Δ := by
  intro i a b
  simp only [flip, abs_mul, abs_sgn, one_mul]
  exact hQ i a b

theorem conformal_bisection' {k n Δ N : ℕ} (hN : 0 < N) (hdil : UniformDilation k Δ N)
    (hn : 0 < n)
    (Q : NFold k n) (hQ : Q.Bounded Δ)
    (δ : LocalCol k n → ℤ) (w : BlockRow k n → ℤ)
    (heq : Q.matrix.mulVec δ = (2 * (N : ℤ)) • w) :
    ∃ δ' δ'' : LocalCol k n → ℤ,
      δ = δ' + δ'' ∧ Conformal δ' δ ∧ Conformal δ'' δ ∧
      Q.matrix.mulVec δ' = (N : ℤ) • w ∧ Q.matrix.mulVec δ'' = (N : ℤ) • w := by
  classical
  set Q' := flip Q δ with hQ'
  have hidp := hdil n hn Q' (flip_bounded Q hQ δ) w
  set z : LocalCol k n → ℤ := fun j => |δ j| with hz
  have hmul' : ∀ r, ∑ j, Q'.matrix r j * z j = 2 * (N : ℤ) * w r := by
    intro r
    have h1 := congrFun heq r
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1
    rw [← h1]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hQ', flip_matrix, hz]
    dsimp only
    rw [← sgn_mul_self]
    linear_combination (Q.matrix r j * δ j) * sgn_sq δ j
  have hmem : (fun j => (z j : ℝ) / 2) ∈ DilationPolyhedron Q' N w := by
    refine ⟨fun j => ?_, fun r => ?_⟩
    · show (0:ℝ) ≤ ((|δ j| : ℤ) : ℝ) / 2
      positivity
    · have := hmul' r
      have h2 : (∑ j, (Q'.matrix r j : ℝ) * ((z j : ℝ) / 2)) =
          ((∑ j, Q'.matrix r j * z j : ℤ) : ℝ) / 2 := by
        push_cast; rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun j _ => by ring)
      rw [h2, this]; push_cast; ring
  have hzx : (fun j => (z j : ℝ)) = ((2:ℕ) : ℝ) • (fun j => (z j : ℝ) / 2) := by
    funext j; simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
  obtain ⟨v, hvP, hvsum⟩ := hidp 2 (by norm_num) z ⟨_, hmem, hzx⟩
  -- integer facts about v
  have hvnn : ∀ i j, 0 ≤ v i j := by
    intro i j
    have : (0:ℝ) ≤ (v i j : ℝ) := (hvP i).1 j
    exact_mod_cast this
  have hveq : ∀ i r, ∑ j, Q'.matrix r j * v i j = (N : ℤ) * w r := by
    intro i r
    have : ∑ j, (Q'.matrix r j : ℝ) * (v i j : ℝ) = (N : ℝ) * (w r : ℝ) := (hvP i).2 r
    exact_mod_cast this
  have hv01 : ∀ j, v 0 j + v 1 j = z j := by
    intro j
    have := congrFun hvsum j
    simpa [Fin.sum_univ_two] using this
  refine ⟨fun j => sgn δ j * v 0 j, fun j => sgn δ j * v 1 j, ?_, ?_, ?_, ?_, ?_⟩
  · funext j
    simp only [Pi.add_apply]
    rw [← mul_add, hv01, hz]
    dsimp only
    rw [← sgn_mul_self, ← mul_assoc, sgn_sq, one_mul]
  · intro j
    have h0 := hvnn 0 j; have h1 := hvnn 1 j; have hs := hv01 j
    simp only [hz] at hs
    refine ⟨?_, ?_⟩
    · have : sgn δ j * v 0 j * δ j = v 0 j * |δ j| := by
        rw [← sgn_mul_self]
        ring
      rw [this]; positivity
    · rw [abs_mul, abs_sgn, one_mul, abs_of_nonneg h0]; linarith
  · intro j
    have h0 := hvnn 0 j; have h1 := hvnn 1 j; have hs := hv01 j
    simp only [hz] at hs
    refine ⟨?_, ?_⟩
    · have : sgn δ j * v 1 j * δ j = v 1 j * |δ j| := by
        rw [← sgn_mul_self]
        ring
      rw [this]; positivity
    · rw [abs_mul, abs_sgn, one_mul, abs_of_nonneg h1]; linarith
  · funext r
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [← hveq 0 r]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hQ', flip_matrix]; ring
  · funext r
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [← hveq 1 r]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hQ', flip_matrix]; ring

end FourBlockIP350.Main.PEN2


namespace FourBlockIP350.Main.PEN2

open FourBlockIP350.Main
open scoped BigOperators

theorem transfer {K n Δ N : ℕ} (hN : 0 < N)
    (hdil : UniformDilation K Δ N) {R V : Type} [Fintype R] [Fintype V]
    (A : Matrix R V ℤ) (ψ : R → BlockRow K (n+1)) (φ : V → LocalCol K (n+1))
    (hψ : Function.Injective ψ) (hφ : Function.Injective φ)
    (hbd : ∀ r v, |A r v| ≤ (Δ:ℤ))
    (hdiag : ∀ r v i a, ψ r = (some i, a) → (φ v).1 ≠ i → A r v = 0)
    (δ : V → ℤ) (w : R → ℤ) (heq : A.mulVec δ = (2 * (N:ℤ)) • w) :
    ∃ δ' δ'' : V → ℤ, δ = δ' + δ'' ∧ Conformal δ' δ ∧ Conformal δ'' δ ∧
      A.mulVec δ' = (N:ℤ) • w ∧ A.mulVec δ'' = (N:ℤ) • w := by
  classical
  let ext : BlockRow K (n+1) → LocalCol K (n+1) → ℤ := fun r' j' =>
    if h : ∃ p : R × V, ψ p.1 = r' ∧ φ p.2 = j' then A h.choose.1 h.choose.2 else 0
  have ext_ap : ∀ r v, ext (ψ r) (φ v) = A r v := by
    intro r v
    have h : ∃ p : R × V, ψ p.1 = ψ r ∧ φ p.2 = φ v := ⟨(r, v), rfl, rfl⟩
    simp only [ext, dif_pos h]
    obtain ⟨h1, h2⟩ := h.choose_spec
    rw [hψ h1, hφ h2]
  have ext_off_col : ∀ r' j', j' ∉ Set.range φ → ext r' j' = 0 := by
    intro r' j' hj
    simp only [ext]; rw [dif_neg]; rintro ⟨p, -, hp⟩; exact hj ⟨p.2, hp⟩
  have ext_off_row : ∀ r' j', r' ∉ Set.range ψ → ext r' j' = 0 := by
    intro r' j' hj
    simp only [ext]; rw [dif_neg]; rintro ⟨p, hp, -⟩; exact hj ⟨p.1, hp⟩
  have ext_bd : ∀ r' j', |ext r' j'| ≤ Δ := by
    intro r' j'; simp only [ext]; split_ifs with h
    · exact hbd _ _
    · simp
  let Qt : NFold K (n+1) :=
    ⟨fun i a c => ext (none, a) (i, c), fun i a c => ext (some i, a) (i, c)⟩
  have hQt : ∀ r' j', Qt.matrix r' j' = ext r' j' := by
    rintro ⟨o, a⟩ ⟨i, c⟩
    cases o with
    | none => rfl
    | some i' =>
      simp only [NFold.matrix, Qt]
      split_ifs with h
      · subst h; rfl
      · show 0 = ext (some i', a) (i, c)
        simp only [ext]; split_ifs with h'
        · obtain ⟨h1, h2⟩ := h'.choose_spec
          exact (hdiag _ _ i' a h1 (by rw [h2]; exact fun e => h e.symm)).symm
        · rfl
  have hQtb : Qt.Bounded Δ := fun i a b => ⟨ext_bd _ _, ext_bd _ _⟩
  let δt : LocalCol K (n+1) → ℤ := fun j' => if h : ∃ v, φ v = j' then δ h.choose else 0
  have δt_ap : ∀ v, δt (φ v) = δ v := by
    intro v
    have h : ∃ v', φ v' = φ v := ⟨v, rfl⟩
    simp only [δt, dif_pos h]
    rw [hφ h.choose_spec]
  let wt : BlockRow K (n+1) → ℤ := fun r' => if h : ∃ r, ψ r = r' then w h.choose else 0
  have wt_ap : ∀ r, wt (ψ r) = w r := by
    intro r
    have h : ∃ r', ψ r' = ψ r := ⟨r, rfl⟩
    simp only [wt, dif_pos h]
    rw [hψ h.choose_spec]
  have hsum : ∀ (r' : BlockRow K (n+1)) (f : LocalCol K (n+1) → ℤ),
      ∑ j', ext r' j' * f j' = ∑ v, ext r' (φ v) * f (φ v) := by
    intro r' f
    exact (Fintype.sum_of_injective φ hφ (fun v => ext r' (φ v) * f (φ v))
      (fun j' => ext r' j' * f j') (fun j' hj => by rw [ext_off_col r' j' hj, zero_mul])
      (fun v => rfl)).symm
  have heqt : Qt.matrix.mulVec δt = (2 * (N:ℤ)) • wt := by
    funext r'
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hQt]
    by_cases hr : ∃ r, ψ r = r'
    · obtain ⟨r, rfl⟩ := hr
      rw [hsum, wt_ap]
      have := congrFun heq r
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
      rw [← this]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [ext_ap, δt_ap]
    · have h0 : wt r' = 0 := by simp only [wt, dif_neg hr]
      rw [h0, mul_zero]
      refine Finset.sum_eq_zero (fun j' _ => ?_)
      rw [ext_off_row r' j' (by rintro ⟨r, hr'⟩; exact hr ⟨r, hr'⟩), zero_mul]
  obtain ⟨d1, d2, hd, hc1, hc2, hq1, hq2⟩ :=
    conformal_bisection' hN hdil (Nat.succ_pos n) Qt hQtb δt wt heqt
  refine ⟨fun v => d1 (φ v), fun v => d2 (φ v), ?_, ?_, ?_, ?_, ?_⟩
  · funext v
    have := congrFun hd (φ v)
    simpa [δt_ap] using this
  · intro v; have := hc1 (φ v); rwa [δt_ap] at this
  · intro v; have := hc2 (φ v); rwa [δt_ap] at this
  · funext r
    have := congrFun hq1 (ψ r)
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hQt, hsum, wt_ap,
      ext_ap] at this ⊢
    exact this
  · funext r
    have := congrFun hq2 (ψ r)
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hQt, hsum, wt_ap,
      ext_ap] at this ⊢
    exact this

/-- The matrix `[E I]`. -/
def EI {k n : ℕ} (I : FourBlock k n) :
    Matrix (BlockRow k n) (LocalCol k n ⊕ BlockRow k n) ℤ :=
  Matrix.fromCols I.localPart.matrix 1

def padCol {k n K : ℕ} (hK : 2 * k ≤ K) : LocalCol k n ⊕ BlockRow k n → LocalCol K (n+1)
  | Sum.inl (i, a) => (i.castSucc, ⟨a.1, by omega⟩)
  | Sum.inr (some i, a) => (i.castSucc, ⟨k + a.1, by omega⟩)
  | Sum.inr (none, a) => (Fin.last n, ⟨a.1, by omega⟩)

def padRow {k n K : ℕ} (hK : 2 * k ≤ K) : BlockRow k n → BlockRow K (n+1) :=
  fun r => (r.1.map Fin.castSucc, ⟨r.2.1, by omega⟩)

lemma padCol_inj {k n K : ℕ} (hK : 2 * k ≤ K) : Function.Injective (padCol (n := n) hK) := by
  rintro (⟨i, a⟩ | ⟨_ | i, a⟩) (⟨i', a'⟩ | ⟨_ | i', a'⟩) h <;>
    simp only [padCol, Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc, Fin.val_last] at h <;>
    first
    | (obtain ⟨h1, h2⟩ := h
       first
       | (have : i = i' := Fin.ext h1
          have : a = a' := Fin.ext (by omega)
          subst_vars; rfl)
       | (have : a = a' := Fin.ext (by omega)
          subst_vars; rfl)
       | (exfalso; omega))

lemma padRow_inj {k n K : ℕ} (hK : 2 * k ≤ K) : Function.Injective (padRow (n := n) hK) := by
  rintro ⟨o, a⟩ ⟨o', a'⟩ h
  simp only [padRow, Prod.mk.injEq, Fin.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have : a = a' := Fin.ext h2
  have : o = o' := Option.map_injective (Fin.castSucc_injective n) h1
  subst_vars; rfl

theorem bisect_EI {k n K Δ N : ℕ} (hK : 2 * k ≤ K) (hΔ : 0 < Δ) (hN : 0 < N)
    (hdil : UniformDilation K Δ N) (I : FourBlock k n) (hI : I.localPart.Bounded Δ)
    (δ : LocalCol k n ⊕ BlockRow k n → ℤ) (w : BlockRow k n → ℤ)
    (heq : (EI I).mulVec δ = (2 * (N:ℤ)) • w) :
    ∃ δ' δ'' : LocalCol k n ⊕ BlockRow k n → ℤ, δ = δ' + δ'' ∧ Conformal δ' δ ∧
      Conformal δ'' δ ∧ (EI I).mulVec δ' = (N:ℤ) • w ∧ (EI I).mulVec δ'' = (N:ℤ) • w := by
  classical
  refine transfer hN hdil (EI I) (padRow hK) (padCol hK) (padRow_inj hK) (padCol_inj hK)
    ?_ ?_ δ w heq
  · rintro ⟨o, a⟩ (⟨i, b⟩ | ⟨o', b⟩)
    · cases o with
      | none => simpa [EI, NFold.matrix] using (hI i a b).1
      | some i' =>
        simp only [EI, Matrix.fromCols_apply_inl, NFold.matrix]
        split_ifs with h
        · subst h; exact (hI _ a b).2
        · simp
    · simp only [EI, Matrix.fromCols_apply_inr, Matrix.one_apply]
      split_ifs <;> simp <;> omega
  · rintro ⟨o, a⟩ v i a' h hne
    simp only [padRow, Prod.mk.injEq] at h
    obtain ⟨h1, -⟩ := h
    cases o with
    | none => simp at h1
    | some i0 =>
      simp only [Option.map_some, Option.some.injEq] at h1
      subst h1
      rcases v with ⟨i1, b⟩ | ⟨o1, b⟩
      · simp only [padCol] at hne
        simp only [EI, Matrix.fromCols_apply_inl, NFold.matrix]
        rw [if_neg]; intro h; exact hne (by rw [h])
      · simp only [EI, Matrix.fromCols_apply_inr, Matrix.one_apply]
        rw [if_neg]
        intro h
        cases o1 with
        | none => simp at h
        | some i1 =>
          simp only [Prod.mk.injEq, Option.some.injEq] at h
          exact hne (by simp [padCol, h.1])

end FourBlockIP350.Main.PEN2


namespace FourBlockIP350.Main.PEN2

open FourBlockIP350.Main
open scoped BigOperators

lemma conf_bounds (d d1 : ℤ) (h1 : 0 ≤ d1 * d) (h2 : |d1| ≤ |d|) :
    (0 ≤ d → 0 ≤ d1 ∧ d1 ≤ d) ∧ (d ≤ 0 → d ≤ d1 ∧ d1 ≤ 0) := by
  constructor
  · intro hd
    rcases lt_or_eq_of_le hd with hd | hd
    · have : 0 ≤ d1 := by
        by_contra h; push Not at h; nlinarith [mul_neg_of_neg_of_pos h hd]
      rw [abs_of_nonneg this, abs_of_nonneg hd.le] at h2
      exact ⟨this, h2⟩
    · subst hd; simp at h2; subst h2; simp
  · intro hd
    rcases lt_or_eq_of_le hd with hd | hd
    · have : d1 ≤ 0 := by
        by_contra h; push Not at h; nlinarith [mul_neg_of_pos_of_neg h hd]
      rw [abs_of_nonpos this, abs_of_nonpos hd.le] at h2
      exact ⟨by linarith, this⟩
    · subst hd; simp at h2; subst h2; simp

lemma conf_between (s d d1 : ℤ) (h1 : 0 ≤ d1 * d) (h2 : |d1| ≤ |d|) :
    min s (s + d) ≤ s + d1 ∧ s + d1 ≤ max s (s + d) := by
  obtain ⟨hp, hn⟩ := conf_bounds d d1 h1 h2
  rcases le_total 0 d with hd | hd
  · obtain ⟨a, b⟩ := hp hd
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]; constructor <;> linarith
  · obtain ⟨a, b⟩ := hn hd
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]; constructor <;> linarith

lemma abs_conf (s d d1 d2 : ℤ) (hsum : d1 + d2 = d) (h1 : 0 ≤ d1 * d) (h1' : |d1| ≤ |d|)
    (h2 : 0 ≤ d2 * d) (h2' : |d2| ≤ |d|) : |s + d1| + |s + d2| ≤ |s| + |s + d| := by
  obtain ⟨p1, n1⟩ := conf_bounds d d1 h1 h1'
  obtain ⟨p2, n2⟩ := conf_bounds d d2 h2 h2'
  rcases le_total 0 d with hd | hd
  · obtain ⟨a1, b1⟩ := p1 hd
    obtain ⟨a2, b2⟩ := p2 hd
    obtain ⟨e1, -⟩ | ⟨e1, -⟩ := abs_cases (s + d1) <;>
    obtain ⟨e2, -⟩ | ⟨e2, -⟩ := abs_cases (s + d2) <;>
    obtain ⟨e3, -⟩ | ⟨e3, -⟩ := abs_cases s <;>
    obtain ⟨e4, -⟩ | ⟨e4, -⟩ := abs_cases (s + d) <;>
    · rw [e1, e2, e3, e4]
      have := abs_nonneg (s + d1); have := abs_nonneg (s + d2)
      have := abs_nonneg s; have := abs_nonneg (s + d)
      omega
  · obtain ⟨a1, b1⟩ := n1 hd
    obtain ⟨a2, b2⟩ := n2 hd
    obtain ⟨e1, -⟩ | ⟨e1, -⟩ := abs_cases (s + d1) <;>
    obtain ⟨e2, -⟩ | ⟨e2, -⟩ := abs_cases (s + d2) <;>
    obtain ⟨e3, -⟩ | ⟨e3, -⟩ := abs_cases s <;>
    obtain ⟨e4, -⟩ | ⟨e4, -⟩ := abs_cases (s + d) <;>
    · rw [e1, e2, e3, e4]
      have := abs_nonneg (s + d1); have := abs_nonneg (s + d2)
      have := abs_nonneg s; have := abs_nonneg (s + d)
      omega

lemma EI_sumElim {k n : ℕ} (I : FourBlock k n) (x : ZVec k) (y : LocalCol k n → ℤ) :
    (EI I).mulVec (Sum.elim y (residual I x y)) = I.b - I.Z.mulVec x := by
  rw [EI, Matrix.fromCols_mulVec_sumElim, Matrix.one_mulVec]
  unfold residual; abel

lemma resid_of {k n : ℕ} (I : FourBlock k n) (x : ZVec k)
    (v : LocalCol k n ⊕ BlockRow k n → ℤ) (h : (EI I).mulVec v = I.b - I.Z.mulVec x) :
    residual I x (fun j => v (Sum.inl j)) = fun row => v (Sum.inr row) := by
  funext row
  have := congrFun h row
  simp only [EI, Matrix.fromCols_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.sub_apply,
    Function.comp_def] at this
  simp only [residual, Pi.sub_apply]
  linarith

theorem midpoint_core {k n K Δ N : ℕ} (hK : 2 * k ≤ K) (hΔ : 0 < Δ) (hN : 0 < N)
    (hdil : UniformDilation K Δ N) (I : FourBlock k n) (hI : I.localPart.Bounded Δ)
    (r a a2 w : ZVec k) (haw : a + a2 = (2:ℤ) • w)
    (y1 y2 : LocalCol k n → ℤ) (hy1 : LocalBox I y1) (hy2 : LocalBox I y2) :
    ∃ u1 u2 : LocalCol k n → ℤ, LocalBox I u1 ∧ LocalBox I u2 ∧ u1 + u2 = y1 + y2 ∧
      (∀ j, min (y1 j) (y2 j) ≤ u1 j ∧ u1 j ≤ max (y1 j) (y2 j)) ∧
      (∀ j, min (y1 j) (y2 j) ≤ u2 j ∧ u2 j ≤ max (y1 j) (y2 j)) ∧
      ∀ row, |residual I (r + (N:ℤ) • w) u1 row| + |residual I (r + (N:ℤ) • w) u2 row| ≤
        |residual I (r + (N:ℤ) • a) y1 row| + |residual I (r + (N:ℤ) • a2) y2 row| := by
  classical
  set x1 := r + (N:ℤ) • a with hx1
  set x2 := r + (N:ℤ) • a2 with hx2
  set xb := r + (N:ℤ) • w with hxb
  set z1 : LocalCol k n ⊕ BlockRow k n → ℤ := Sum.elim y1 (residual I x1 y1) with hz1
  set z2 : LocalCol k n ⊕ BlockRow k n → ℤ := Sum.elim y2 (residual I x2 y2) with hz2
  have ha : a = (2:ℤ) • w - a2 := by rw [← haw]; abel
  have hx12 : x1 - x2 = (2 * (N:ℤ)) • (w - a2) := by
    rw [hx1, hx2, ha]; funext j; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]; ring
  have hxbx : x1 - (N:ℤ) • (w - a2) = xb := by
    rw [hx1, hxb, ha]; funext j; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]; ring
  have hEδ : (EI I).mulVec (z2 - z1) = (2 * (N:ℤ)) • I.Z.mulVec (w - a2) := by
    rw [Matrix.mulVec_sub, hz1, hz2, EI_sumElim, EI_sumElim, ← Matrix.mulVec_smul, ← hx12,
      Matrix.mulVec_sub]
    abel
  obtain ⟨d1, d2, hd, hc1, hc2, hq1, hq2⟩ :=
    bisect_EI hK hΔ hN hdil I hI (z2 - z1) (I.Z.mulVec (w - a2)) hEδ
  have hEnew : ∀ d, (EI I).mulVec d = (N:ℤ) • I.Z.mulVec (w - a2) →
      (EI I).mulVec (z1 + d) = I.b - I.Z.mulVec xb := by
    intro d hdq
    rw [Matrix.mulVec_add, hz1, EI_sumElim, hdq, ← hxbx, Matrix.mulVec_sub I.Z x1,
      Matrix.mulVec_smul]
    abel
  have hr1 := resid_of I xb _ (hEnew d1 hq1)
  have hr2 := resid_of I xb _ (hEnew d2 hq2)
  have hdj : ∀ j, d1 j + d2 j = z2 j - z1 j := fun j => by
    have := congrFun hd j; simp only [Pi.add_apply, Pi.sub_apply] at this; linarith
  have hbet : ∀ (d : LocalCol k n ⊕ BlockRow k n → ℤ), Conformal d (z2 - z1) → ∀ j,
      min (y1 j) (y2 j) ≤ y1 j + d (Sum.inl j) ∧ y1 j + d (Sum.inl j) ≤ max (y1 j) (y2 j) := by
    intro d hc j
    have := conf_between (y1 j) (y2 j - y1 j) (d (Sum.inl j)) (hc _).1 (hc _).2
    simpa [hz1, hz2] using this
  have hbox : ∀ u : LocalCol k n → ℤ,
      (∀ j, min (y1 j) (y2 j) ≤ u j ∧ u j ≤ max (y1 j) (y2 j)) → LocalBox I u := by
    intro u hu j
    obtain ⟨l1, h1⟩ := hy1 j; obtain ⟨l2, h2⟩ := hy2 j
    obtain ⟨b1, b2⟩ := hu j
    constructor
    · exact le_trans (le_min l1 l2) b1
    · exact le_trans b2 (max_le h1 h2)
  have hb1 := hbet d1 hc1
  have hb2 := hbet d2 hc2
  refine ⟨fun j => y1 j + d1 (Sum.inl j), fun j => y1 j + d2 (Sum.inl j),
    hbox _ hb1, hbox _ hb2, ?_, hb1, hb2, ?_⟩
  · funext j
    have := hdj (Sum.inl j)
    simp only [Pi.add_apply, hz1, hz2, Sum.elim_inl] at this ⊢
    linarith
  · intro row
    have e1 := congrFun hr1 row
    have e2 := congrFun hr2 row
    have h1' : (fun j => (z1 + d1) (Sum.inl j)) = fun j => y1 j + d1 (Sum.inl j) := by
      funext j; simp [hz1]
    have h2' : (fun j => (z1 + d2) (Sum.inl j)) = fun j => y1 j + d2 (Sum.inl j) := by
      funext j; simp [hz1]
    rw [h1'] at e1; rw [h2'] at e2
    rw [e1, e2]
    simp only [Pi.add_apply, hz1, Sum.elim_inr]
    have key := abs_conf (residual I x1 y1 row) (z2 (Sum.inr row) - z1 (Sum.inr row))
      (d1 (Sum.inr row)) (d2 (Sum.inr row)) (hdj _) (hc1 _).1 (hc1 _).2 (hc2 _).1 (hc2 _).2
    simp only [hz1, hz2, Sum.elim_inr] at key
    have : residual I x1 y1 row + (residual I x2 y2 row - residual I x1 y1 row) =
      residual I x2 y2 row := by ring
    rw [this] at key
    exact key

end FourBlockIP350.Main.PEN2


namespace FourBlockIP350.Main.PEN2

open FourBlockIP350.Main
open scoped BigOperators

lemma localBox_finset {k n : ℕ} (I : FourBlock k n) :
    ∃ S : Finset (LocalCol k n → ℤ), ∀ y, y ∈ S ↔ LocalBox I y := by
  refine ⟨Fintype.piFinset (fun j : LocalCol k n =>
    Finset.Icc (lo I (some j.1, j.2)) (hi I (some j.1, j.2))), fun y => ?_⟩
  simp [Fintype.mem_piFinset, Finset.mem_Icc, LocalBox]

lemma localBox_nonempty {k n : ℕ} (I : FourBlock k n) (hbox : GoodBox I) :
    LocalBox I (fun j => lo I (some j.1, j.2)) :=
  fun j => ⟨le_rfl, hbox.2 _⟩

lemma F_attained {k n : ℕ} (I : FourBlock k n) (hbox : GoodBox I) (x : ZVec k) :
    ∃ y, LocalBox I y ∧ (∀ y', LocalBox I y' → penalized I x y ≤ penalized I x y') ∧
      F I x = ((penalized I x y : ℝ) : EReal) := by
  obtain ⟨S, hS⟩ := localBox_finset I
  have hne : S.Nonempty := ⟨_, (hS _).2 (localBox_nonempty I hbox)⟩
  obtain ⟨y, hyS, hmin⟩ := S.exists_min_image (penalized I x) hne
  have hy := (hS y).1 hyS
  have hmin' : ∀ y', LocalBox I y' → penalized I x y ≤ penalized I x y' :=
    fun y' hy' => hmin y' ((hS y').2 hy')
  refine ⟨y, hy, hmin', ?_⟩
  apply IsLeast.csInf_eq
  refine ⟨⟨y, hy, rfl⟩, ?_⟩
  rintro v ⟨y', hy', rfl⟩
  exact EReal.coe_le_coe_iff.mpr (by exact_mod_cast hmin' y' hy')

lemma objective_add {R V : Type} [Fintype V] (P : IntegerProgram R V) (u v : V → ℤ) :
    Objective P (u + v) = Objective P u + Objective P v := by
  unfold Objective; simp [mul_add, Finset.sum_add_distrib]

lemma joinPoint_add {k n : ℕ} (x1 x2 : ZVec k) (y1 y2 : LocalCol k n → ℤ) :
    joinPoint x1 y1 + joinPoint x2 y2 = joinPoint (x1 + x2) (y1 + y2) := by
  funext ⟨o, a⟩; cases o <;> rfl

lemma penaltyCoefficient_nonneg {k n : ℕ} (I : FourBlock k n) (hbox : GoodBox I) :
    0 ≤ penaltyCoefficient I := by
  unfold penaltyCoefficient variation
  have : 0 ≤ ∑ j, |I.c j| * (hi I j - lo I j) :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (hbox.2 j)))
  linarith

theorem periodic_midpoint_gen {k n K Δ N : ℕ} (hK : 2 * k ≤ K) (hΔ : 0 < Δ) (hN : 0 < N)
    (hdil : UniformDilation K Δ N) (I : FourBlock k n) (hI : I.localPart.Bounded Δ)
    (hbox : GoodBox I) (r : ZVec k) :
    (∀ v : ZVec k, ∃ t : ℤ, F I (r + (N : ℤ) • v) = ((t : ℝ) : EReal)) ∧
      MidpointConvex (H I N r) := by
  refine ⟨fun v => ?_, ?_⟩
  · obtain ⟨y, -, -, h⟩ := F_attained I hbox (r + (N : ℤ) • v)
    exact ⟨_, h⟩
  · intro a a2 w haw
    obtain ⟨y1, hy1, -, hF1⟩ := F_attained I hbox (r + (N : ℤ) • a)
    obtain ⟨y2, hy2, -, hF2⟩ := F_attained I hbox (r + (N : ℤ) • a2)
    obtain ⟨yb, -, hminb, hFb⟩ := F_attained I hbox (r + (N : ℤ) • w)
    obtain ⟨u1, u2, hu1, hu2, hsum, -, -, hres⟩ :=
      midpoint_core hK hΔ hN hdil I hI r a a2 w haw y1 y2 hy1 hy2
    simp only [H, realF, hF1, hF2, hFb, EReal.toReal_coe]
    have hb1 := hminb u1 hu1
    have hb2 := hminb u2 hu2
    have hobj : Objective I.program (joinPoint (r + (N : ℤ) • w) u1) +
        Objective I.program (joinPoint (r + (N : ℤ) • w) u2) =
        Objective I.program (joinPoint (r + (N : ℤ) • a) y1) +
        Objective I.program (joinPoint (r + (N : ℤ) • a2) y2) := by
      rw [← objective_add, ← objective_add, joinPoint_add, joinPoint_add, hsum]
      congr 2
      have ha : a = (2:ℤ) • w - a2 := by rw [← haw]; abel
      rw [ha]; funext j; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    have hpen : penaltyCoefficient I * ∑ row, |residual I (r + (N : ℤ) • w) u1 row| +
        penaltyCoefficient I * ∑ row, |residual I (r + (N : ℤ) • w) u2 row| ≤
        penaltyCoefficient I * ∑ row, |residual I (r + (N : ℤ) • a) y1 row| +
        penaltyCoefficient I * ∑ row, |residual I (r + (N : ℤ) • a2) y2 row| := by
      rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun row _ => hres row))
        (penaltyCoefficient_nonneg I hbox)
    have hint : 2 * penalized I (r + (N : ℤ) • w) yb ≤
        penalized I (r + (N : ℤ) • a) y1 + penalized I (r + (N : ℤ) • a2) y2 := by
      unfold penalized at hb1 hb2 ⊢
      linarith
    exact_mod_cast hint

end FourBlockIP350.Main.PEN2


namespace FourBlockIP350.Main.PEN2

open FourBlockIP350.Main FourBlockIP350.Main.Supplement
open scoped BigOperators

noncomputable def gK {k n : ℕ} (I : FourBlock k n) (φ : BlockCol k n → ℝ → ℝ) (K : ℝ)
    (x : ZVec k) (y : LocalCol k n → ℤ) : ℝ :=
  Phi φ (joinPoint x y) + K * (resNorm I x y : ℝ)

lemma FK_attained {k n : ℕ} (I : FourBlock k n) (hbox : GoodBox I)
    (φ : BlockCol k n → ℝ → ℝ) (K : ℝ) (x : ZVec k) :
    ∃ y, LocalBox I y ∧ (∀ y', LocalBox I y' → gK I φ K x y ≤ gK I φ K x y') ∧
      FK I φ K x = ((gK I φ K x y : ℝ) : EReal) := by
  obtain ⟨S, hS⟩ := localBox_finset I
  have hne : S.Nonempty := ⟨_, (hS _).2 (localBox_nonempty I hbox)⟩
  obtain ⟨y, hyS, hmin⟩ := S.exists_min_image (gK I φ K x) hne
  have hy := (hS y).1 hyS
  have hmin' : ∀ y', LocalBox I y' → gK I φ K x y ≤ gK I φ K x y' :=
    fun y' hy' => hmin y' ((hS y').2 hy')
  refine ⟨y, hy, hmin', ?_⟩
  apply IsLeast.csInf_eq
  refine ⟨⟨y, hy, rfl⟩, ?_⟩
  rintro v ⟨y', hy', rfl⟩
  exact EReal.coe_le_coe_iff.mpr (hmin' y' hy')

lemma tp_between (ϕ : ℝ → ℝ) (hϕ : ConvexOn ℝ Set.univ ϕ) (a b c d : ℤ) (hs : c + d = a + b)
    (hc : min a b ≤ c ∧ c ≤ max a b) (hd : min a b ≤ d ∧ d ≤ max a b) :
    ϕ (c : ℝ) + ϕ (d : ℝ) ≤ ϕ (a : ℝ) + ϕ (b : ℝ) := by
  apply two_point_majorization ϕ hϕ
  · exact_mod_cast hs.symm
  · constructor
    · have := hc.1; rw [← Int.cast_min]; exact_mod_cast this
    · have := hc.2; rw [← Int.cast_max]; exact_mod_cast this
  · constructor
    · have := hd.1; rw [← Int.cast_min]; exact_mod_cast this
    · have := hd.2; rw [← Int.cast_max]; exact_mod_cast this

theorem B5_gen {k n K Δ N : ℕ} (hK : 2 * k ≤ K) (hΔ : 0 < Δ) (hN : 0 < N)
    (hdil : UniformDilation K Δ N) (I : FourBlock k n) (hI : I.localPart.Bounded Δ)
    (hbox : GoodBox I) (φ : BlockCol k n → ℝ → ℝ) (hφ : SeparableConvex φ)
    (Kp : ℝ) (hKp : 0 < Kp) (r : ZVec k) :
    (∀ v : ZVec k, ∃ t : ℝ, FK I φ Kp (r + (N : ℤ) • v) = (t : EReal)) ∧
      MidpointConvex (HK I φ Kp N r) := by
  refine ⟨fun v => ?_, ?_⟩
  · obtain ⟨y, -, -, h⟩ := FK_attained I hbox φ Kp (r + (N : ℤ) • v)
    exact ⟨_, h⟩
  · intro a a2 w haw
    obtain ⟨y1, hy1, -, hF1⟩ := FK_attained I hbox φ Kp (r + (N : ℤ) • a)
    obtain ⟨y2, hy2, -, hF2⟩ := FK_attained I hbox φ Kp (r + (N : ℤ) • a2)
    obtain ⟨yb, -, hminb, hFb⟩ := FK_attained I hbox φ Kp (r + (N : ℤ) • w)
    obtain ⟨u1, u2, hu1, hu2, hsum, hb1, hb2, hres⟩ :=
      midpoint_core hK hΔ hN hdil I hI r a a2 w haw y1 y2 hy1 hy2
    simp only [HK, hF1, hF2, hFb, EReal.toReal_coe]
    have m1 := hminb u1 hu1
    have m2 := hminb u2 hu2
    have ha : a = (2:ℤ) • w - a2 := by rw [← haw]; abel
    have hphi : Phi φ (joinPoint (r + (N : ℤ) • w) u1) + Phi φ (joinPoint (r + (N : ℤ) • w) u2) ≤
        Phi φ (joinPoint (r + (N : ℤ) • a) y1) + Phi φ (joinPoint (r + (N : ℤ) • a2) y2) := by
      unfold Phi
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun j _ => ?_)
      obtain ⟨o, c⟩ := j
      cases o with
      | none =>
        simp only [joinPoint]
        apply tp_between _ (hφ _)
        · rw [ha]; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
        all_goals
          rw [ha]; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          have hN0 : (0:ℤ) ≤ (N:ℤ) := by positivity
          constructor
          · apply min_le_iff.mpr
            rcases le_total (w c) (a2 c) with h | h
            · left; nlinarith [mul_le_mul_of_nonneg_left h hN0]
            · right; nlinarith [mul_le_mul_of_nonneg_left h hN0]
          · apply le_max_iff.mpr
            rcases le_total (w c) (a2 c) with h | h
            · right; nlinarith [mul_le_mul_of_nonneg_left h hN0]
            · left; nlinarith [mul_le_mul_of_nonneg_left h hN0]
      | some i =>
        simp only [joinPoint]
        exact tp_between _ (hφ _) _ _ _ _ (congrFun hsum (i, c)) (hb1 (i, c)) (hb2 (i, c))
    have hres' : (resNorm I (r + (N : ℤ) • w) u1 : ℝ) + resNorm I (r + (N : ℤ) • w) u2 ≤
        resNorm I (r + (N : ℤ) • a) y1 + resNorm I (r + (N : ℤ) • a2) y2 := by
      have : resNorm I (r + (N : ℤ) • w) u1 + resNorm I (r + (N : ℤ) • w) u2 ≤
          resNorm I (r + (N : ℤ) • a) y1 + resNorm I (r + (N : ℤ) • a2) y2 := by
        unfold resNorm
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum (fun row _ => hres row)
      exact_mod_cast this
    unfold gK at m1 m2 ⊢
    nlinarith
end FourBlockIP350.Main.PEN2


open FourBlockIP350.Main FourBlockIP350.Main.Supplement

theorem FourBlockIP350.Main.PEN2.residue_shift {k : ℕ} (N : ℕ) (hN : 0 < N) (q : ZVec k) :
    ∃ r τ : ZVec k, ∀ v : ZVec k,
      q + ((k * N : ℕ) : ℤ) • v = r + (N : ℤ) • (τ + (k : ℤ) • v) := by
  refine ⟨fun j => q j % (N : ℤ), fun j => q j / (N : ℤ), fun v => ?_⟩
  funext j
  have := Int.emod_add_mul_ediv (q j) (N : ℤ)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  linear_combination (-1 : ℤ) * this

theorem solution {k n Δ N : ℕ} (hk : 0 < k) (hn : 0 < n)
    (hΔ : 0 < Δ) (hN : 0 < N) (hdil : UniformDilation (2 * k) Δ N)
    (I : FourBlock k n) (hI : I.localPart.Bounded Δ) (hbox : GoodBox I)
    (φ : BlockCol k n → ℝ → ℝ) (hφ : SeparableConvex φ)
    (K : ℝ) (hK : 0 < K) (q : ZVec k) :
    ConvexExtensible (fun v : ZVec k => (FK I φ K (q + (period k N : ℤ) • v)).toReal) := by
  obtain ⟨r, τ, hrt⟩ := FourBlockIP350.Main.PEN2.residue_shift N hN q
  have hmid := (FourBlockIP350.Main.PEN2.B5_gen le_rfl hΔ hN hdil I hI hbox φ hφ K hK r).2
  have := coarse_convex_extension hk (HK I φ K N r) hmid τ
  have heq : (fun v : ZVec k => (FK I φ K (q + (period k N : ℤ) • v)).toReal) =
      fun v => HK I φ K N r (τ + (k : ℤ) • v) := by
    funext v
    simp only [HK, period]
    rw [hrt v]
  rw [heq]; exact this
