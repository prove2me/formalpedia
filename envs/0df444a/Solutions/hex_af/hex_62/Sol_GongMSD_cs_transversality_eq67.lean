-- Prove2me | solution 1 for GongMSD.cs_transversality_eq67
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:53:26.885871+00:00
-- url     : https://prove2.me/submissions/19e4ebd1-d967-4000-9584-84d733f46d4d

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions
import Theorems.hex_1f.hex_c0.Thm_GongMSD_lemma_A_1
import Theorems.hex_09.hex_9e.Thm_GongMSD_gate_packaging

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

open GongMSD

namespace G67

abbrev F4 := BinField 2

lemma card_F4 : Fintype.card (F4) = 4 := by
  rw [Fintype.card_eq_nat_card]; exact GaloisField.card 2 2 (by norm_num)

lemma two_eq_zero_F4 : (2 : F4) = 0 := by
  have := CharTwo.add_self_eq_zero (1 : F4); rw [← this]; norm_num

lemma cube_F4 (x : F4) (hx : x ≠ 0) : x ^ 3 = 1 := by
  have h := FiniteField.pow_card_sub_one_eq_one x hx; rwa [card_F4] at h

lemma tr_formula (x : F4) : algebraMap (ZMod 2) (F4) (tr x) = x + x ^ 2 := by
  unfold tr
  rw [FiniteField.algebraMap_trace_eq_sum_pow, GaloisField.finrank 2 (by norm_num : (2:ℕ) ≠ 0)]
  simp [Finset.sum_range_succ, Nat.card_zmod]

lemma exists_omega : ∃ ω : F4, ω ^ 2 = ω + 1 := by
  have hex : ∃ ω : F4, ω ≠ 0 ∧ ω ≠ 1 := by
    by_contra h
    push_neg at h
    have hsub : (Finset.univ : Finset (F4)) ⊆ {0, 1} := by
      intro x _
      by_cases hx : x = 0
      · simp [hx]
      · simp [h x hx]
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_univ, card_F4] at h1
    have h2 : ({0, 1} : Finset (F4)).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨ω, h0, h1⟩ := hex
  refine ⟨ω, ?_⟩
  have h3 := cube_F4 ω h0
  have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination h3
  have hne : ω - 1 ≠ 0 := sub_ne_zero.mpr h1
  have h4 := (mul_eq_zero.mp hfac).resolve_left hne
  linear_combination h4 - (ω + 1) * two_eq_zero_F4

/-- The coordinate map `(a, b) ↦ a + b ω`. -/
def fω (ω : F4) (p : ZMod 2 × ZMod 2) : F4 :=
  algebraMap (ZMod 2) (F4) p.1 + algebraMap (ZMod 2) (F4) p.2 * ω

/-- Multiplication table of `GF(4)` in the basis `(1, ω)`, `ω² = ω + 1`. -/
def mulT (p q : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  (p.1 * q.1 + p.2 * q.2, p.1 * q.2 + p.2 * q.1 + p.2 * q.2)

lemma fω_add (ω : F4) (p q : ZMod 2 × ZMod 2) : fω ω (p + q) = fω ω p + fω ω q := by
  simp only [fω, Prod.fst_add, Prod.snd_add, map_add]; ring

lemma fω_mul (ω : F4) (hω : ω ^ 2 = ω + 1) (p q : ZMod 2 × ZMod 2) :
    fω ω (mulT p q) = fω ω p * fω ω q := by
  simp only [fω, mulT, map_add, map_mul]
  linear_combination (-(algebraMap (ZMod 2) (F4) p.2 * algebraMap (ZMod 2) (F4) q.2)) * hω

lemma bit_sq (a : ZMod 2) : algebraMap (ZMod 2) (F4) a ^ 2 = algebraMap (ZMod 2) (F4) a := by
  rw [← map_pow]; congr 1; fin_cases a <;> rfl

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma fω_eq_zero (ω : F4) (hω : ω ^ 2 = ω + 1) (p : ZMod 2 × ZMod 2) :
    fω ω p = 0 ↔ p = 0 := by
  have hω0 : ω ≠ 0 := by
    intro h; rw [h] at hω; simp at hω
  have hω1 : ω ≠ 1 := by
    intro h; rw [h] at hω; norm_num at hω
    exact one_ne_zero (hω.trans two_eq_zero_F4)
  rcases p with ⟨a, b⟩
  constructor
  · intro h
    simp only [fω] at h
    rcases zmod2_cases b with rfl | rfl
    · simp only [map_zero, zero_mul, add_zero] at h
      have : a = 0 := (algebraMap (ZMod 2) (F4)).injective (by rw [h, map_zero])
      rw [this]; rfl
    · exfalso
      simp only [map_one, one_mul] at h
      rcases zmod2_cases a with rfl | rfl
      · simp only [map_zero, zero_add] at h; exact hω0 h
      · simp only [map_one] at h
        apply hω1
        have h' : ω = -1 := by linear_combination h
        rw [h', neg_eq_iff_add_eq_zero]; exact CharTwo.add_self_eq_zero 1
  · intro h; simp only [Prod.mk_eq_zero] at h; rw [h.1, h.2]; simp [fω]

lemma fω_inj (ω : F4) (hω : ω ^ 2 = ω + 1) : Function.Injective (fω ω) := by
  intro p q h
  have h2 : fω ω (p - q) = 0 := by
    have := fω_add ω (p - q) q
    rw [sub_add_cancel, h] at this
    linear_combination -this
  rw [fω_eq_zero ω hω] at h2
  exact sub_eq_zero.mp h2

lemma fω_surj (ω : F4) (hω : ω ^ 2 = ω + 1) : Function.Surjective (fω ω) := by
  have hb : Function.Bijective (fω ω) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fω_inj ω hω, ?_⟩
    rw [card_F4]; simp [Fintype.card_prod, ZMod.card]
  exact hb.2

lemma tr_fω (ω : F4) (hω : ω ^ 2 = ω + 1) (p : ZMod 2 × ZMod 2) : tr (fω ω p) = p.2 := by
  apply (algebraMap (ZMod 2) (F4)).injective
  rw [tr_formula]
  simp only [fω]
  have hA := bit_sq p.1
  have hB := bit_sq p.2
  set A := algebraMap (ZMod 2) (F4) p.1
  set B := algebraMap (ZMod 2) (F4) p.2
  linear_combination hA + ω ^ 2 * hB + B * hω + (A + B * ω + A * B * ω) * two_eq_zero_F4

lemma toBit_fω (ω : F4) (hω : ω ^ 2 = ω + 1) (p : ZMod 2 × ZMod 2) :
    toBit (fω ω p ^ 3) = if p = 0 then 0 else 1 := by
  unfold toBit
  by_cases hp : p = 0
  · have h0 : fω ω p ^ 3 = 0 := by rw [(fω_eq_zero ω hω p).mpr hp]; ring
    rw [if_pos h0, if_pos hp]
  · have h0 : fω ω p ^ 3 ≠ 0 := pow_ne_zero _ (fun h => hp ((fω_eq_zero ω hω p).mp h))
    rw [if_neg h0, if_neg hp]


lemma lift_add (b d : ZMod 2) :
    liftBit 4 (b + d) = liftBit 4 b + liftBit 4 d + 2 * liftBit 4 b * liftBit 4 d := by
  fin_cases b <;> fin_cases d <;> decide

lemma lift_mul (b d : ZMod 2) : liftBit 4 (b * d) = liftBit 4 b * liftBit 4 d := by
  fin_cases b <;> fin_cases d <;> decide

lemma lift_zero : liftBit 4 (0 : ZMod 2) = 0 := by decide

lemma two_lift_add (b d : ZMod 2) : 2 * liftBit 4 (b + d) = 2 * liftBit 4 b + 2 * liftBit 4 d := by
  fin_cases b <;> fin_cases d <;> decide

lemma two_lift_sum {γ : Type*} (s : Finset γ) (c : γ → ZMod 2) :
    2 * ∑ i ∈ s, liftBit 4 (c i) = 2 * liftBit 4 (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [liftBit]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mul_add, ih, two_lift_add]

lemma four_z4 : (2 : ZMod 4) * 2 = 0 := by decide

lemma even_z4 (n : ZMod 4) (h : 2 * n = 0) : ∃ e : ZMod 4, n = 2 * e := by
  revert n; decide

section Cliff

variable {β : Type*} [Fintype β]

/-- Diagonal Clifford exponents mod 4. -/
def Cl (c : (β → ZMod 2) → ZMod 4) : Prop :=
  ∃ (c₀ : ZMod 4) (a : β → ZMod 4) (b : β → β → ZMod 4), ∀ w,
    c w = c₀ + ∑ j, a j * liftBit 4 (w j) + 2 * ∑ j, ∑ l, b j l * liftBit 4 (w j) * liftBit 4 (w l)

lemma cl_iff (c : (β → ZMod 2) → ZMod 4) : IsDiagCliffordExp 4 c ↔ Cl c := by
  unfold IsDiagCliffordExp Cl
  have h1 : ((4 / 4 : ℕ) : ZMod 4) = 1 := by decide
  have h2 : ((4 / 2 : ℕ) : ZMod 4) = 2 := by decide
  simp only [h1, h2, one_mul]

lemma cl_congr {c d : (β → ZMod 2) → ZMod 4} (h : ∀ w, c w = d w) (hd : Cl d) : Cl c := by
  obtain ⟨c₀, a, b, hb⟩ := hd
  exact ⟨c₀, a, b, fun w => (h w).trans (hb w)⟩

lemma cl_const (k : ZMod 4) : Cl (fun _ : β → ZMod 2 => k) :=
  ⟨k, 0, 0, fun w => by simp⟩

lemma cl_add {c d : (β → ZMod 2) → ZMod 4} (hc : Cl c) (hd : Cl d) : Cl (fun w => c w + d w) := by
  obtain ⟨c₀, a, b, hc⟩ := hc
  obtain ⟨d₀, a', b', hd⟩ := hd
  refine ⟨c₀ + d₀, fun j => a j + a' j, fun j l => b j l + b' j l, fun w => ?_⟩
  have e1 : ∑ j, (a j + a' j) * liftBit 4 (w j) =
      ∑ j, a j * liftBit 4 (w j) + ∑ j, a' j * liftBit 4 (w j) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun j _ => by ring)
  have e2 : ∑ j, ∑ l, (b j l + b' j l) * liftBit 4 (w j) * liftBit 4 (w l) =
      ∑ j, ∑ l, b j l * liftBit 4 (w j) * liftBit 4 (w l) +
        ∑ j, ∑ l, b' j l * liftBit 4 (w j) * liftBit 4 (w l) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun l _ => by ring)
  show c w + d w = _
  simp only []
  rw [hc w, hd w, e1, e2]; ring

lemma cl_smul (k : ZMod 4) {c : (β → ZMod 2) → ZMod 4} (hc : Cl c) : Cl (fun w => k * c w) := by
  obtain ⟨c₀, a, b, hc⟩ := hc
  refine ⟨k * c₀, fun j => k * a j, fun j l => k * b j l, fun w => ?_⟩
  have e1 : ∑ j, (k * a j) * liftBit 4 (w j) = k * ∑ j, a j * liftBit 4 (w j) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
  have e2 : ∑ j, ∑ l, (k * b j l) * liftBit 4 (w j) * liftBit 4 (w l) =
      k * ∑ j, ∑ l, b j l * liftBit 4 (w j) * liftBit 4 (w l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun l _ => by ring)
  show k * c w = _
  simp only []
  rw [hc w, e1, e2]; ring

lemma cl_neg {c : (β → ZMod 2) → ZMod 4} (hc : Cl c) : Cl (fun w => -c w) :=
  cl_congr (fun w => by ring) (cl_smul (-1) hc)

lemma cl_sub {c d : (β → ZMod 2) → ZMod 4} (hc : Cl c) (hd : Cl d) : Cl (fun w => c w - d w) :=
  cl_congr (fun w => sub_eq_add_neg _ _) (cl_add hc (cl_neg hd))

lemma cl_sum {γ : Type*} (s : Finset γ) (c : γ → (β → ZMod 2) → ZMod 4) (h : ∀ x ∈ s, Cl (c x)) :
    Cl (fun w => ∑ x ∈ s, c x w) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact cl_congr (fun w => by simp) (cl_const 0)
  | insert a s ha ih =>
    refine cl_congr (fun w => Finset.sum_insert ha) (cl_add (h a (Finset.mem_insert_self a s)) ?_)
    exact ih (fun x hx => h x (Finset.mem_insert_of_mem hx))

lemma cl_var (j : β) : Cl (fun w : β → ZMod 2 => liftBit 4 (w j)) := by
  classical
  refine ⟨0, fun j' => if j' = j then 1 else 0, 0, fun w => ?_⟩
  simp

lemma cl_two_var_var (j l : β) :
    Cl (fun w : β → ZMod 2 => 2 * liftBit 4 (w j) * liftBit 4 (w l)) := by
  classical
  refine ⟨0, 0, fun j' l' => if j' = j then (if l' = l then 1 else 0) else 0, fun w => ?_⟩
  have : ∑ x, ∑ y, (if x = j then (if y = l then (1 : ZMod 4) else 0) else 0) *
      liftBit 4 (w x) * liftBit 4 (w y) = liftBit 4 (w j) * liftBit 4 (w l) := by
    rw [Finset.sum_eq_single j (fun x _ hx => by simp [hx]) (by simp)]
    rw [Finset.sum_eq_single l (fun y _ hy => by simp [hy]) (by simp)]
    simp
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  rw [this]; ring

lemma cl_two_lift_prod (t : ZMod 2) (j l : β) :
    Cl (fun w : β → ZMod 2 => 2 * liftBit 4 (t * w j * w l)) :=
  cl_congr (fun w => by rw [lift_mul, lift_mul]; ring)
    (cl_smul (liftBit 4 t) (cl_two_var_var j l))

lemma cl_lift_lin (s : Finset β) (c : β → ZMod 2) :
    Cl (fun w : β → ZMod 2 => liftBit 4 (∑ j ∈ s, c j * w j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact cl_congr (fun w => by simp [liftBit]) (cl_const 0)
  | insert a s ha ih =>
    have e : ∀ w : β → ZMod 2, liftBit 4 (∑ j ∈ insert a s, c j * w j) =
        liftBit 4 (c a) * liftBit 4 (w a) + liftBit 4 (∑ j ∈ s, c j * w j) +
          ∑ l ∈ s, (liftBit 4 (c a) * liftBit 4 (c l)) * (2 * liftBit 4 (w a) * liftBit 4 (w l)) := by
      intro w
      rw [Finset.sum_insert ha, lift_add, lift_mul]
      have h2 : 2 * liftBit 4 (∑ j ∈ s, c j * w j) =
          ∑ l ∈ s, 2 * (liftBit 4 (c l) * liftBit 4 (w l)) := by
        rw [← two_lift_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun l _ => by rw [lift_mul])
      have h3 : 2 * (liftBit 4 (c a) * liftBit 4 (w a)) * liftBit 4 (∑ j ∈ s, c j * w j) =
          ∑ l ∈ s, (liftBit 4 (c a) * liftBit 4 (c l)) * (2 * liftBit 4 (w a) * liftBit 4 (w l)) := by
        rw [show 2 * (liftBit 4 (c a) * liftBit 4 (w a)) * liftBit 4 (∑ j ∈ s, c j * w j) =
          (liftBit 4 (c a) * liftBit 4 (w a)) * (2 * liftBit 4 (∑ j ∈ s, c j * w j)) by ring, h2,
          Finset.mul_sum]
        exact Finset.sum_congr rfl (fun l _ => by ring)
      rw [← h3]
    refine cl_congr e (cl_add (cl_add (cl_smul _ (cl_var a)) ih) ?_)
    exact cl_sum s _ (fun l _ => cl_smul _ (cl_two_var_var a l))

end Cliff

section F4part

lemma toBit_cube_mul (x y : F4) : toBit ((x * y) ^ 3) = toBit (x ^ 3) * toBit (y ^ 3) := by
  unfold toBit
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  rw [if_neg (pow_ne_zero _ (mul_ne_zero hx hy)), if_neg (pow_ne_zero _ hx),
    if_neg (pow_ne_zero _ hy), one_mul]

lemma algebraMap_toBit_cube (x : F4) : algebraMap (ZMod 2) F4 (toBit (x ^ 3)) = x ^ 3 := by
  unfold toBit
  by_cases hx : x = 0
  · simp [hx]
  · rw [if_neg (pow_ne_zero _ hx), map_one, cube_F4 x hx]

lemma tr_smul' (u : ZMod 2) (K : F4) : tr (algebraMap (ZMod 2) F4 u * K) = u * tr K := by
  unfold tr
  rw [← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]

lemma tr_add' (x y : F4) : tr (x + y) = tr x + tr y := by
  unfold tr; exact map_add _ x y

lemma tr_zero' : tr (0 : F4) = 0 := by unfold tr; exact map_zero _

lemma tr_sum' {γ : Type*} (s : Finset γ) (f : γ → F4) : tr (∑ i ∈ s, f i) = ∑ i ∈ s, tr (f i) := by
  unfold tr; exact map_sum _ f s

lemma z2_idem (x : ZMod 2) : x * x = x := by fin_cases x <;> rfl

lemma sum_z2 {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) : ∑ x, f x = f 0 + f 1 :=
  Fin.sum_univ_two f

variable (ω : F4) (hω : ω ^ 2 = ω + 1)

/-- The field element `w₀ ω + w₁ ω²` of the two bits of row `a`. -/
def zz {m : ℕ} (w : Fin m × Fin 2 → ZMod 2) (a : Fin m) : F4 :=
  algebraMap (ZMod 2) F4 (w (a, 0)) * ω + algebraMap (ZMod 2) F4 (w (a, 1)) * ω ^ 2

include hω in
lemma zz_eq_fω {m : ℕ} (w : Fin m × Fin 2 → ZMod 2) (a : Fin m) :
    zz ω w a = fω ω (w (a, 1), w (a, 0) + w (a, 1)) := by
  unfold zz fω
  simp only [map_add]
  rw [hω]; ring

include hω in
lemma lift_toBit_zz {m : ℕ} (w : Fin m × Fin 2 → ZMod 2) (a : Fin m) :
    liftBit 4 (toBit (zz ω w a ^ 3)) =
      liftBit 4 (w (a, 0)) + liftBit 4 (w (a, 1)) - liftBit 4 (w (a, 0)) * liftBit 4 (w (a, 1)) := by
  rw [zz_eq_fω ω hω, toBit_fω ω hω]
  rcases zmod2_cases (w (a, 0)) with h0 | h0 <;> rcases zmod2_cases (w (a, 1)) with h1 | h1 <;>
    rw [h0, h1] <;> decide

include hω in
lemma zz_sq {m : ℕ} (w : Fin m × Fin 2 → ZMod 2) (a : Fin m) :
    zz ω w a ^ 2 = algebraMap (ZMod 2) F4 (w (a, 0)) * ω ^ 2 +
      algebraMap (ZMod 2) F4 (w (a, 1)) * ω := by
  unfold zz
  have hA := bit_sq (w (a, 0))
  have hB := bit_sq (w (a, 1))
  have h4 : ω ^ 4 = ω := by
    have : ω ^ 4 = (ω ^ 2) ^ 2 := by ring
    rw [this, hω]; linear_combination hω + (ω + 1) * two_eq_zero_F4
  set A := algebraMap (ZMod 2) F4 (w (a, 0))
  set B := algebraMap (ZMod 2) F4 (w (a, 1))
  linear_combination ω ^ 2 * hA + ω ^ 4 * hB + B * h4 + A * B * ω ^ 3 * two_eq_zero_F4

/-- The pair kernel. -/
def Θ (x y c : F4) : ZMod 4 :=
  2 * liftBit 4 (toBit (x ^ 3)) * liftBit 4 (toBit (y ^ 3)) * liftBit 4 (toBit (c ^ 3)) +
    liftBit 4 (tr (x ^ 2 * y * c))

include hω in
lemma Θ_fω (p q r : ZMod 2 × ZMod 2) :
    Θ (fω ω p) (fω ω q) (fω ω r) =
      2 * liftBit 4 (if p = 0 then 0 else 1) * liftBit 4 (if q = 0 then 0 else 1) *
        liftBit 4 (if r = 0 then 0 else 1) + liftBit 4 (mulT (mulT (mulT p p) q) r).2 := by
  unfold Θ
  rw [toBit_fω ω hω, toBit_fω ω hω, toBit_fω ω hω]
  have e : fω ω p ^ 2 * fω ω q * fω ω r = fω ω (mulT (mulT (mulT p p) q) r) := by
    rw [fω_mul ω hω, fω_mul ω hω, fω_mul ω hω, sq]
  rw [e, tr_fω ω hω]

include hω in
lemma Θ_sum (x y : F4) : Θ x y 1 + Θ x y ω + Θ x y (ω ^ 2) = 0 := by
  obtain ⟨p, rfl⟩ := fω_surj ω hω x
  obtain ⟨q, rfl⟩ := fω_surj ω hω y
  have h1 : fω ω (1, 0) = 1 := by simp [fω]
  have h2 : fω ω (0, 1) = ω := by simp [fω]
  have h3 : fω ω (1, 1) = ω ^ 2 := by simp [fω]; rw [hω]; ring
  have e1 : Θ (fω ω p) (fω ω q) 1 = Θ (fω ω p) (fω ω q) (fω ω (1, 0)) := by rw [h1]
  have e2 : Θ (fω ω p) (fω ω q) ω = Θ (fω ω p) (fω ω q) (fω ω (0, 1)) := by rw [h2]
  have e3 : Θ (fω ω p) (fω ω q) (ω ^ 2) = Θ (fω ω p) (fω ω q) (fω ω (1, 1)) := by rw [h3]
  rw [e1, e2, e3, Θ_fω ω hω, Θ_fω ω hω, Θ_fω ω hω]
  clear e1 e2 e3 h1 h2 h3
  revert p q; decide

lemma Θ_zero (x y : F4) : Θ x y 0 = 0 := by
  unfold Θ; simp [toBit, tr_zero', liftBit]


include hω in
lemma cl_two_lift_tr {m : ℕ} (a b : Fin m) (c : F4) :
    Cl (fun w : Fin m × Fin 2 → ZMod 2 => 2 * liftBit 4 (tr (zz ω w a ^ 2 * zz ω w b * c))) := by
  have e : ∀ w : Fin m × Fin 2 → ZMod 2, 2 * liftBit 4 (tr (zz ω w a ^ 2 * zz ω w b * c)) =
      2 * liftBit 4 (tr (ω ^ 2 * ω * c) * w (a, 0) * w (b, 0)) +
      2 * liftBit 4 (tr (ω ^ 2 * ω ^ 2 * c) * w (a, 0) * w (b, 1)) +
      2 * liftBit 4 (tr (ω * ω * c) * w (a, 1) * w (b, 0)) +
      2 * liftBit 4 (tr (ω * ω ^ 2 * c) * w (a, 1) * w (b, 1)) := by
    intro w
    rw [zz_sq ω hω]
    unfold zz
    have hexp : (algebraMap (ZMod 2) F4 (w (a, 0)) * ω ^ 2 + algebraMap (ZMod 2) F4 (w (a, 1)) * ω) *
        (algebraMap (ZMod 2) F4 (w (b, 0)) * ω + algebraMap (ZMod 2) F4 (w (b, 1)) * ω ^ 2) * c =
        algebraMap (ZMod 2) F4 (w (a, 0) * w (b, 0)) * (ω ^ 2 * ω * c) +
        algebraMap (ZMod 2) F4 (w (a, 0) * w (b, 1)) * (ω ^ 2 * ω ^ 2 * c) +
        algebraMap (ZMod 2) F4 (w (a, 1) * w (b, 0)) * (ω * ω * c) +
        algebraMap (ZMod 2) F4 (w (a, 1) * w (b, 1)) * (ω * ω ^ 2 * c) := by
      simp only [map_mul]; ring
    rw [hexp, tr_add', tr_add', tr_add', tr_smul', tr_smul', tr_smul', tr_smul', two_lift_add,
      two_lift_add, two_lift_add]
    simp only [mul_comm (w (a, _) * w (b, _)) _, mul_assoc]
  refine cl_congr e (cl_add (cl_add (cl_add ?_ ?_) ?_) ?_) <;> exact cl_two_lift_prod _ _ _

include hω in
lemma group_sum {ι : Type*} [Fintype ι] (x y : F4) (c : ι → F4) :
    ∑ i, Θ x y (c i) = ∑ p : ZMod 2 × ZMod 2,
      ((Finset.univ.filter (fun i => c i = fω ω p)).card : ZMod 4) * Θ x y (fω ω p) := by
  classical
  set e := Equiv.ofBijective (fω ω) ⟨fω_inj ω hω, fω_surj ω hω⟩ with he
  have hc : ∀ i, c i = fω ω (e.symm (c i)) := by
    intro i
    have : e (e.symm (c i)) = c i := e.apply_symm_apply _
    exact this.symm
  calc ∑ i, Θ x y (c i) = ∑ i, Θ x y (fω ω (e.symm (c i))) :=
        Finset.sum_congr rfl (fun i _ => by rw [← hc i])
    _ = ∑ p, ∑ i ∈ Finset.univ.filter (fun i => e.symm (c i) = p), Θ x y (fω ω p) :=
        (Finset.sum_fiberwise' Finset.univ (fun i => e.symm (c i)) (fun p => Θ x y (fω ω p))).symm
    _ = _ := by
        refine Finset.sum_congr rfl (fun p _ => ?_)
        have hf : Finset.univ.filter (fun i => e.symm (c i) = p) =
            Finset.univ.filter (fun i => c i = fω ω p) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h; rw [hc i, h]
          · intro h; rw [h]; exact e.symm_apply_apply p
        rw [hf, Finset.sum_const, nsmul_eq_mul]

lemma fω_sum (ω : F4) {ι : Type*} (s : Finset ι) (f : ι → ZMod 2 × ZMod 2) :
    fω ω (∑ i ∈ s, f i) = ∑ i ∈ s, fω ω (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fω]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, fω_add, ih]

lemma natCast_even (N : ℕ) (h : (N : ZMod 2) = 0) : 2 * (N : ZMod 4) = 0 := by
  rw [ZMod.natCast_eq_zero_iff] at h
  obtain ⟨t, rfl⟩ := h
  push_cast
  rw [← mul_assoc, four_z4, zero_mul]

include hω in
lemma counts_even {ι : Type*} [Fintype ι] (c : ι → F4) (hc : ∑ i, c i = 0) :
    2 * (((Finset.univ.filter (fun i => c i = fω ω (1, 0))).card : ZMod 4) -
      ((Finset.univ.filter (fun i => c i = fω ω (1, 1))).card : ZMod 4)) = 0 ∧
    2 * (((Finset.univ.filter (fun i => c i = fω ω (0, 1))).card : ZMod 4) -
      ((Finset.univ.filter (fun i => c i = fω ω (1, 1))).card : ZMod 4)) = 0 := by
  classical
  set e := Equiv.ofBijective (fω ω) ⟨fω_inj ω hω, fω_surj ω hω⟩ with he
  have hci : ∀ i, c i = fω ω (e.symm (c i)) := by
    intro i
    have : e (e.symm (c i)) = c i := e.apply_symm_apply _
    exact this.symm
  set n : ZMod 2 × ZMod 2 → ℕ := fun p => (Finset.univ.filter (fun i => c i = fω ω p)).card with hn
  have hfib : ∀ p, Finset.univ.filter (fun i => e.symm (c i) = p) =
      Finset.univ.filter (fun i => c i = fω ω p) := by
    intro p
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; rw [hci i, h]
    · intro h; rw [h]; exact e.symm_apply_apply p
  have hsum : ∑ i, e.symm (c i) = 0 := by
    rw [← fω_eq_zero ω hω, fω_sum]
    rw [← hc]
    exact Finset.sum_congr rfl (fun i _ => (hci i).symm)
  have hsum2 : ∑ p : ZMod 2 × ZMod 2, n p • p = 0 := by
    rw [← hsum, ← Finset.sum_fiberwise' Finset.univ (fun i => e.symm (c i)) (fun p => p)]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finset.sum_const, hfib]
  rw [Fintype.sum_prod_type, sum_z2, sum_z2, sum_z2] at hsum2
  have h1 := congrArg Prod.fst hsum2
  have h2 := congrArg Prod.snd hsum2
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_zero,
    Prod.snd_zero] at h1 h2
  simp only [nsmul_eq_mul, mul_zero, mul_one, zero_add, add_zero] at h1 h2
  have h4 : (4 : ZMod 4) = 0 := by decide
  constructor
  · have hh : ((n (1, 0) + n (1, 1) : ℕ) : ZMod 2) = 0 := by push_cast; exact h1
    have := natCast_even _ hh
    push_cast at this
    linear_combination this - (n (1, 1) : ZMod 4) * h4
  · have hh : ((n (0, 1) + n (1, 1) : ℕ) : ZMod 2) = 0 := by push_cast; exact h2
    have := natCast_even _ hh
    push_cast at this
    linear_combination this - (n (1, 1) : ZMod 4) * h4


include hω in
lemma pair_cl {ι : Type*} [Fintype ι] {m : ℕ} (G : Fin m → ι → F4) (a b : Fin m)
    (hab : ∑ i, G a i * G a i * G b i = 0) :
    Cl (fun w : Fin m × Fin 2 → ZMod 2 => ∑ i, Θ (zz ω w a) (zz ω w b) (G a i * G a i * G b i)) := by
  set c : ι → F4 := fun i => G a i * G a i * G b i with hcdef
  set n : ZMod 2 × ZMod 2 → ZMod 4 :=
    fun p => ((Finset.univ.filter (fun i => c i = fω ω p)).card : ZMod 4) with hn
  obtain ⟨h1, h2⟩ := counts_even ω hω c hab
  obtain ⟨e1, he1⟩ := even_z4 _ h1
  obtain ⟨e2, he2⟩ := even_z4 _ h2
  have hf1 : fω ω (1, 0) = 1 := by simp [fω]
  have hf2 : fω ω (0, 1) = ω := by simp [fω]
  have hf3 : fω ω (1, 1) = ω ^ 2 := by simp [fω]; rw [hω]; ring
  have hf0 : fω ω (0, 0) = 0 := by simp [fω]
  have key : ∀ w : Fin m × Fin 2 → ZMod 2,
      ∑ i, Θ (zz ω w a) (zz ω w b) (c i) =
        e1 * (2 * liftBit 4 (tr (zz ω w a ^ 2 * zz ω w b * 1))) +
        e2 * (2 * liftBit 4 (tr (zz ω w a ^ 2 * zz ω w b * ω))) := by
    intro w
    set x := zz ω w a
    set y := zz ω w b
    rw [group_sum ω hω x y c, Fintype.sum_prod_type, sum_z2, sum_z2, sum_z2]
    show n (0, 0) * Θ x y (fω ω (0, 0)) + n (0, 1) * Θ x y (fω ω (0, 1)) +
      (n (1, 0) * Θ x y (fω ω (1, 0)) + n (1, 1) * Θ x y (fω ω (1, 1))) = _
    rw [hf0, hf1, hf2, hf3, Θ_zero]
    have hs := Θ_sum ω hω x y
    have ht : ∀ z : F4, 2 * Θ x y z = 2 * liftBit 4 (tr (x ^ 2 * y * z)) := by
      intro z; unfold Θ
      have : (2 : ZMod 4) * 2 = 0 := four_z4
      linear_combination (liftBit 4 (toBit (x ^ 3)) * liftBit 4 (toBit (y ^ 3)) *
        liftBit 4 (toBit (z ^ 3))) * this
    have hn10 : n (1, 0) = n (1, 1) + 2 * e1 := by rw [← he1]; ring
    have hn01 : n (0, 1) = n (1, 1) + 2 * e2 := by rw [← he2]; ring
    rw [hn10, hn01]
    rw [show (n (1, 1) + 2 * e2) * Θ x y ω = n (1, 1) * Θ x y ω + e2 * (2 * Θ x y ω) by ring,
      show (n (1, 1) + 2 * e1) * Θ x y 1 = n (1, 1) * Θ x y 1 + e1 * (2 * Θ x y 1) by ring,
      ht 1, ht ω]
    linear_combination n (1, 1) * hs
  exact cl_congr key (cl_add (cl_smul _ (cl_two_lift_tr ω hω a b 1))
    (cl_smul _ (cl_two_lift_tr ω hω a b ω)))


include hω in
lemma csExp_eq {ι : Type*} [Fintype ι] {m : ℕ} (G : Fin m → ι → F4)
    (w : Fin m × Fin 2 → ZMod 2) :
    csExponent ω G w = ∑ i, (liftBit 4 (toBit ((∑ a, zz ω w a * G a i) ^ 3)) -
      liftBit 4 (tr (∑ a, zz ω w a * G a i))) := by
  unfold csExponent binExponent
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hcw : codeword G (fun a => bitsVal ![ω, ω ^ 2] fun j => w (a, j)) i =
      ∑ a, zz ω w a * G a i := by
    simp only [codeword, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, bitsVal, Fin.sum_univ_two,
      zz, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  simp only [sdCoords, hcw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  exact gate_packaging.1 ω hω _

lemma S1_eq {ι : Type*} [Fintype ι] {m : ℕ} (G : Fin m → ι → F4) (w : Fin m × Fin 2 → ZMod 2) :
    ∑ i, ∑ a, liftBit 4 (toBit ((zz ω w a * G a i) ^ 3)) =
      ∑ a, liftBit 4 (toBit (zz ω w a ^ 3)) * ∑ i, liftBit 4 (toBit (G a i ^ 3)) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [toBit_cube_mul, lift_mul]

lemma theta_eq (x y g h : F4) :
    2 * (liftBit 4 (toBit ((x * g) ^ 3)) * liftBit 4 (toBit ((y * h) ^ 3))) +
      liftBit 4 (tr ((x * g) ^ 2 * (y * h))) = Θ x y (g * g * h) := by
  unfold Θ
  have e1 : (x * g) ^ 2 * (y * h) = x ^ 2 * y * (g * g * h) := by ring
  rw [e1, toBit_cube_mul x g, toBit_cube_mul y h, toBit_cube_mul (g * g) h, toBit_cube_mul g g,
    z2_idem]
  simp only [lift_mul]; ring

lemma pair_eq {ι : Type*} [Fintype ι] {m : ℕ} (G : Fin m → ι → F4) (w : Fin m × Fin 2 → ZMod 2) :
    ∑ i, 2 * ∑ a, ∑ b, (if a < b then liftBit 4 (toBit ((zz ω w a * G a i) ^ 3)) *
        liftBit 4 (toBit ((zz ω w b * G b i) ^ 3)) else 0) +
      ∑ i, ∑ a, ∑ b, (if a < b then liftBit 4 (tr ((zz ω w a * G a i) ^ 2 * (zz ω w b * G b i)))
        else 0) =
      ∑ a, ∑ b, (if a < b then ∑ i, Θ (zz ω w a) (zz ω w b) (G a i * G a i * G b i) else 0) := by
  rw [← Finset.sum_add_distrib]
  have hi : ∀ i, 2 * ∑ a, ∑ b, (if a < b then liftBit 4 (toBit ((zz ω w a * G a i) ^ 3)) *
        liftBit 4 (toBit ((zz ω w b * G b i) ^ 3)) else 0) +
      ∑ a, ∑ b, (if a < b then liftBit 4 (tr ((zz ω w a * G a i) ^ 2 * (zz ω w b * G b i)))
        else 0) =
      ∑ a, ∑ b, (if a < b then Θ (zz ω w a) (zz ω w b) (G a i * G a i * G b i) else 0) := by
    intro i
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    by_cases hab : a < b
    · rw [if_pos hab, if_pos hab, if_pos hab, theta_eq]
    · rw [if_neg hab, if_neg hab, if_neg hab]; ring
  rw [Finset.sum_congr rfl (fun i _ => hi i), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  by_cases hab : a < b
  · simp only [if_pos hab]
  · simp only [if_neg hab, Finset.sum_const_zero]

lemma triple_zero {ι : Type*} [Fintype ι] {m : ℕ} (G : Fin m → ι → F4) (k : ℕ) (hG : ThreeOrth G k)
    (w : Fin m × Fin 2 → ZMod 2) :
    ∑ i, 2 * ∑ a, ∑ b, ∑ c, (if a < b ∧ b < c then
      liftBit 4 (tr (zz ω w a * G a i * (zz ω w b * G b i) * (zz ω w c * G c i))) else 0) = 0 := by
  have hre : ∀ i a b c, (if a < b ∧ b < c then
      liftBit 4 (tr (zz ω w a * G a i * (zz ω w b * G b i) * (zz ω w c * G c i))) else (0 : ZMod 4)) =
      (if a < b ∧ b < c then liftBit 4 (tr (zz ω w a * zz ω w b * zz ω w c * (G a i * G b i * G c i)))
        else 0) := by
    intro i a b c
    congr 2
    ring_nf
  simp_rw [hre]
  rw [← Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ a : Fin m, ∑ i, ∑ b, ∑ c, (if a < b ∧ b < c then
      liftBit 4 (tr (zz ω w a * zz ω w b * zz ω w c * (G a i * G b i * G c i))) else (0 : ZMod 4)) =
      ∑ b, ∑ c, ∑ i, (if a < b ∧ b < c then
      liftBit 4 (tr (zz ω w a * zz ω w b * zz ω w c * (G a i * G b i * G c i))) else (0 : ZMod 4)) := by
    intro a
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.sum_comm]
  simp_rw [this, Finset.mul_sum]
  refine Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => Finset.sum_eq_zero
    (fun c _ => ?_)))
  by_cases h : a < b ∧ b < c
  · simp only [if_pos h]
    rw [← Finset.mul_sum, two_lift_sum, ← tr_sum', ← Finset.mul_sum, hG a b c]
    rw [if_neg (fun h' => (ne_of_lt h.1) h'.1), mul_zero, tr_zero', lift_zero, mul_zero]
  · simp only [if_neg h, Finset.sum_const_zero, mul_zero]


lemma S5_cl {ι : Type*} [Fintype ι] {m : ℕ} (G : Fin m → ι → F4) :
    Cl (fun w : Fin m × Fin 2 → ZMod 2 => ∑ i, liftBit 4 (tr (∑ a, zz ω w a * G a i))) := by
  refine cl_sum _ _ (fun i _ => ?_)
  set coef : Fin m × Fin 2 → ZMod 2 := fun x => tr (![ω, ω ^ 2] x.2 * G x.1 i) with hcoef
  refine cl_congr (fun w => ?_) (cl_lift_lin Finset.univ coef)
  congr 1
  rw [tr_sum', Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Fin.sum_univ_two]
  simp only [hcoef, zz, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  rw [add_mul, tr_add', mul_assoc, mul_assoc, tr_smul', tr_smul']
  ring

include hω in
lemma single_cl {ι : Type*} [Fintype ι] {m : ℕ} (G : Fin m → ι → F4) (k : ℕ) (hG : ThreeOrth G k) :
    Cl (fun w : Fin m × Fin 2 → ZMod 2 =>
      ∑ a, liftBit 4 (toBit (zz ω w a ^ 3)) * ∑ i, liftBit 4 (toBit (G a i ^ 3)) -
        ∑ a : Fin m, if a.val < k then liftBit 4 (w (a, 0)) * liftBit 4 (w (a, 1)) else 0) := by
  have hev : ∀ a : Fin m, ∃ e : ZMod 4,
      ∑ i, liftBit 4 (toBit (G a i ^ 3)) + (if a.val < k then 1 else 0) = 2 * e := by
    intro a
    apply even_z4
    have hsum : ∑ i, toBit (G a i ^ 3) = if a.val < k then 1 else 0 := by
      apply (algebraMap (ZMod 2) F4).injective
      rw [map_sum]
      simp only [algebraMap_toBit_cube]
      have := hG a a a
      simp only [true_and] at this
      rw [show (∑ i, G a i ^ 3) = ∑ i, G a i * G a i * G a i by
        exact Finset.sum_congr rfl (fun i _ => by ring), this]
      split_ifs <;> simp
    rw [mul_add, two_lift_sum, hsum]
    split_ifs <;> decide
  choose e he using hev
  have key : ∀ w : Fin m × Fin 2 → ZMod 2,
      ∑ a, liftBit 4 (toBit (zz ω w a ^ 3)) * ∑ i, liftBit 4 (toBit (G a i ^ 3)) -
        ∑ a : Fin m, (if a.val < k then liftBit 4 (w (a, 0)) * liftBit 4 (w (a, 1)) else 0) =
      ∑ a, ((∑ i, liftBit 4 (toBit (G a i ^ 3))) * liftBit 4 (w (a, 0)) +
        (∑ i, liftBit 4 (toBit (G a i ^ 3))) * liftBit 4 (w (a, 1)) -
        e a * (2 * liftBit 4 (w (a, 0)) * liftBit 4 (w (a, 1)))) := by
    intro w
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [lift_toBit_zz ω hω]
    have hea := he a
    split_ifs with hk
    · rw [if_pos hk] at hea
      linear_combination (-(liftBit 4 (w (a, 0)) * liftBit 4 (w (a, 1)))) * hea
    · rw [if_neg hk] at hea
      linear_combination (-(liftBit 4 (w (a, 0)) * liftBit 4 (w (a, 1)))) * hea
  refine cl_congr key (cl_sum _ _ (fun a _ => ?_))
  exact cl_sub (cl_add (cl_smul _ (cl_var _)) (cl_smul _ (cl_var _)))
    (cl_smul _ (cl_two_var_var _ _))

include hω in
theorem implements_of_threeOrth {ι : Type*} [Fintype ι] {m : ℕ} (G : Fin m → ι → F4) (k : ℕ)
    (hG : ThreeOrth G k) :
    ImplementsUpToClifford 4 (csExponent ω G)
      (fun w => ∑ a : Fin m, if a.val < k then liftBit 4 (w (a, 0)) * liftBit 4 (w (a, 1)) else 0) := by
  unfold ImplementsUpToClifford
  rw [cl_iff]
  have key : ∀ w : Fin m × Fin 2 → ZMod 2,
      csExponent ω G w -
        (∑ a : Fin m, if a.val < k then liftBit 4 (w (a, 0)) * liftBit 4 (w (a, 1)) else 0) =
      (∑ a, liftBit 4 (toBit (zz ω w a ^ 3)) * ∑ i, liftBit 4 (toBit (G a i ^ 3)) -
        ∑ a : Fin m, if a.val < k then liftBit 4 (w (a, 0)) * liftBit 4 (w (a, 1)) else 0) +
      ∑ a, ∑ b, (if a < b then ∑ i, Θ (zz ω w a) (zz ω w b) (G a i * G a i * G b i) else 0) -
      ∑ i, liftBit 4 (tr (∑ a, zz ω w a * G a i)) := by
    intro w
    rw [csExp_eq ω hω G w, Finset.sum_sub_distrib]
    have hA : ∀ i, liftBit 4 (toBit ((∑ a, zz ω w a * G a i) ^ 3)) =
        ∑ a, liftBit 4 (toBit ((zz ω w a * G a i) ^ 3)) +
        2 * ∑ a, ∑ b, (if a < b then liftBit 4 (toBit ((zz ω w a * G a i) ^ 3)) *
          liftBit 4 (toBit ((zz ω w b * G b i) ^ 3)) else 0) +
        ∑ a, ∑ b, (if a < b then liftBit 4 (tr ((zz ω w a * G a i) ^ 2 * (zz ω w b * G b i)))
          else 0) +
        2 * ∑ a, ∑ b, ∑ c, (if a < b ∧ b < c then
          liftBit 4 (tr (zz ω w a * G a i * (zz ω w b * G b i) * (zz ω w c * G c i))) else 0) :=
      fun i => lemma_A_1 m (fun a => zz ω w a * G a i)
    rw [Finset.sum_congr rfl (fun i _ => hA i), Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, S1_eq ω G w, triple_zero ω G k hG w]
    rw [show ∀ (A B C D E : ZMod 4), A + B + C + 0 - D - E = (A - E) + (B + C) - D by
      intros; ring, pair_eq ω G w]
  refine cl_congr key (cl_sub (cl_add (single_cl ω hω G k hG) ?_) (S5_cl ω G))
  refine cl_sum _ _ (fun a _ => cl_sum _ _ (fun b _ => ?_))
  by_cases hab : a < b
  · simp only [if_pos hab]
    refine pair_cl ω hω G a b ?_
    rw [hG a a b, if_neg (fun h => (ne_of_lt hab) h.2.1)]
  · simp only [if_neg hab]
    exact cl_const 0


section Decomp

variable {ι : Type*} [Fintype ι] {m : ℕ} (G : Fin m → ι → F4)

/-- single-row part -/
def sing (z : Fin m → F4) : ZMod 4 :=
  ∑ a, liftBit 4 (toBit (z a ^ 3)) * ∑ i, liftBit 4 (toBit (G a i ^ 3))

/-- pair part -/
def prt (z : Fin m → F4) : ZMod 4 :=
  ∑ a, ∑ b, (if a < b then ∑ i, Θ (z a) (z b) (G a i * G a i * G b i) else 0)

/-- triple part -/
def trp (z : Fin m → F4) : ZMod 4 :=
  ∑ a, ∑ b, ∑ c, (if a < b ∧ b < c then
    2 * liftBit 4 (tr (z a * z b * z c * ∑ i, G a i * G b i * G c i)) else 0)

/-- linear part -/
def lin (z : Fin m → F4) : ZMod 4 := ∑ i, liftBit 4 (tr (∑ a, z a * G a i))

lemma triple_eq (w : Fin m × Fin 2 → ZMod 2) :
    ∑ i, 2 * ∑ a, ∑ b, ∑ c, (if a < b ∧ b < c then
      liftBit 4 (tr (zz ω w a * G a i * (zz ω w b * G b i) * (zz ω w c * G c i))) else 0) =
    trp G (zz ω w) := by
  unfold trp
  have hre : ∀ i a b c, (if a < b ∧ b < c then
      liftBit 4 (tr (zz ω w a * G a i * (zz ω w b * G b i) * (zz ω w c * G c i))) else (0 : ZMod 4)) =
      (if a < b ∧ b < c then liftBit 4 (tr (zz ω w a * zz ω w b * zz ω w c * (G a i * G b i * G c i)))
        else 0) := by
    intro i a b c
    congr 2
    ring_nf
  simp_rw [hre]
  rw [← Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ a : Fin m, ∑ i, ∑ b, ∑ c, (if a < b ∧ b < c then
      liftBit 4 (tr (zz ω w a * zz ω w b * zz ω w c * (G a i * G b i * G c i))) else (0 : ZMod 4)) =
      ∑ b, ∑ c, ∑ i, (if a < b ∧ b < c then
      liftBit 4 (tr (zz ω w a * zz ω w b * zz ω w c * (G a i * G b i * G c i))) else (0 : ZMod 4)) := by
    intro a
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.sum_comm]
  simp_rw [this, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl
    (fun c _ => ?_)))
  by_cases h : a < b ∧ b < c
  · simp only [if_pos h]
    rw [← Finset.mul_sum, two_lift_sum, ← tr_sum', ← Finset.mul_sum]
  · simp only [if_neg h, Finset.sum_const_zero, mul_zero]

include hω in
lemma decomp (w : Fin m × Fin 2 → ZMod 2) :
    csExponent ω G w = sing G (zz ω w) + prt G (zz ω w) + trp G (zz ω w) - lin G (zz ω w) := by
  rw [csExp_eq ω hω G w, Finset.sum_sub_distrib]
  have hA : ∀ i, liftBit 4 (toBit ((∑ a, zz ω w a * G a i) ^ 3)) =
      ∑ a, liftBit 4 (toBit ((zz ω w a * G a i) ^ 3)) +
      2 * ∑ a, ∑ b, (if a < b then liftBit 4 (toBit ((zz ω w a * G a i) ^ 3)) *
        liftBit 4 (toBit ((zz ω w b * G b i) ^ 3)) else 0) +
      ∑ a, ∑ b, (if a < b then liftBit 4 (tr ((zz ω w a * G a i) ^ 2 * (zz ω w b * G b i)))
        else 0) +
      2 * ∑ a, ∑ b, ∑ c, (if a < b ∧ b < c then
        liftBit 4 (tr (zz ω w a * G a i * (zz ω w b * G b i) * (zz ω w c * G c i))) else 0) :=
    fun i => lemma_A_1 m (fun a => zz ω w a * G a i)
  rw [Finset.sum_congr rfl (fun i _ => hA i), Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, S1_eq ω G w, triple_eq ω G w]
  rw [show ∀ (A B C D E : ZMod 4), A + B + C + D - E = A + (B + C) + D - E by intros; ring,
    pair_eq ω G w]
  rfl


lemma Θ_zero_left (y c : F4) : Θ 0 y c = 0 := by
  unfold Θ; simp [toBit, tr_zero', liftBit]

lemma Θ_zero_right (x c : F4) : Θ x 0 c = 0 := by
  unfold Θ; simp [toBit, tr_zero', liftBit]

lemma sing_diff (k : ℕ) (z : Fin m → F4) :
    sing G z - sing G (fun a => if a.val < k then z a else 0) =
      ∑ a, (if a.val < k then 0 else
        liftBit 4 (toBit (z a ^ 3)) * ∑ i, liftBit 4 (toBit (G a i ^ 3))) := by
  unfold sing
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  by_cases ha : a.val < k
  · simp only [if_pos ha, sub_self]
  · simp only [if_neg ha]
    simp [toBit, liftBit]

lemma prt_diff (k : ℕ) (z : Fin m → F4) :
    prt G z - prt G (fun a => if a.val < k then z a else 0) =
      ∑ a, ∑ b, (if a < b then (if a.val < k ∧ b.val < k then 0 else
        ∑ i, Θ (z a) (z b) (G a i * G a i * G b i)) else 0) := by
  unfold prt
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  by_cases hab : a < b
  · simp only [if_pos hab]
    by_cases hk : a.val < k ∧ b.val < k
    · simp only [if_pos hk, if_pos hk.1, if_pos hk.2, sub_self]
    · simp only [if_neg hk]
      by_cases ha : a.val < k
      · have hb : ¬ b.val < k := fun hb => hk ⟨ha, hb⟩
        simp only [if_neg hb, Θ_zero_right, Finset.sum_const_zero, sub_zero]
      · simp only [if_neg ha, Θ_zero_left, Finset.sum_const_zero, sub_zero]
  · simp only [if_neg hab, sub_self]

lemma trp_same (k : ℕ) (hC1 : ∀ a b c : Fin m, ¬ (a.val < k ∧ b.val < k ∧ c.val < k) →
    ∑ i, G a i * G b i * G c i = 0) (z : Fin m → F4) :
    trp G z = trp G (fun a => if a.val < k then z a else 0) := by
  unfold trp
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl
    (fun c _ => ?_)))
  by_cases hk : a.val < k ∧ b.val < k ∧ c.val < k
  · simp only [if_pos hk.1, if_pos hk.2.1, if_pos hk.2.2]
  · rw [hC1 a b c hk]
    simp [tr_zero', liftBit]

end Decomp

lemma cl_comp_proj {β : Type*} [Fintype β] (P : β → Prop) [DecidablePred P]
    {c : (β → ZMod 2) → ZMod 4} (hc : Cl c) :
    Cl (fun w => c (fun x => if P x then w x else 0)) := by
  obtain ⟨c₀, a, b, h⟩ := hc
  refine ⟨c₀, fun j => if P j then a j else 0, fun j l => if P j ∧ P l then b j l else 0,
    fun w => ?_⟩
  show c (fun x => if P x then w x else 0) = _
  rw [h]
  have hl : ∀ j, liftBit 4 (if P j then w j else 0) = if P j then liftBit 4 (w j) else 0 := by
    intro j; split_ifs <;> simp [liftBit]
  simp only [hl]
  congr 2
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    split_ifs <;> simp
  · refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun l _ => ?_))
    by_cases hj : P j <;> by_cases hl' : P l <;> simp [hj, hl']

include hω in
theorem nonCliff_of_cond {ι : Type*} [Fintype ι] {m : ℕ} (G : Fin m → ι → F4) (k : ℕ)
    (hC1 : ∀ a b c : Fin m, ¬ (a.val < k ∧ b.val < k ∧ c.val < k) →
      ∑ i, G a i * G b i * G c i = 0) :
    NonCliffordOnLogical 4 (csExponent ω G) (fun j : Fin m × Fin 2 => j.1.val < k) := by
  classical
  set π : (Fin m × Fin 2 → ZMod 2) → (Fin m × Fin 2 → ZMod 2) :=
    fun w x => if x.1.val < k then w x else 0 with hπ
  refine ⟨fun w => csExponent ω G (π w), ?_, ?_⟩
  · intro w w' h
    simp only
    congr 1
    funext x
    simp only [hπ]
    split_ifs with hx
    · exact h x hx
    · rfl
  unfold ImplementsUpToClifford
  rw [cl_iff]
  have hz : ∀ w : Fin m × Fin 2 → ZMod 2,
      zz ω (π w) = fun a => if a.val < k then zz ω w a else 0 := by
    intro w; funext a
    simp only [zz, hπ]
    split_ifs with ha <;> simp
  have hev : ∀ a : Fin m, ¬ a.val < k → ∃ e : ZMod 4,
      ∑ i, liftBit 4 (toBit (G a i ^ 3)) = 2 * e := by
    intro a ha
    apply even_z4
    have hsum : ∑ i, toBit (G a i ^ 3) = 0 := by
      apply (algebraMap (ZMod 2) F4).injective
      rw [map_sum]
      simp only [algebraMap_toBit_cube, map_zero]
      rw [show (∑ i, G a i ^ 3) = ∑ i, G a i * G a i * G a i by
        exact Finset.sum_congr rfl (fun i _ => by ring)]
      exact hC1 a a a (fun h => ha h.1)
    rw [two_lift_sum, hsum]; decide
  have key : ∀ w : Fin m × Fin 2 → ZMod 2, csExponent ω G w - csExponent ω G (π w) =
      ∑ a, (if a.val < k then 0 else
        liftBit 4 (toBit (zz ω w a ^ 3)) * ∑ i, liftBit 4 (toBit (G a i ^ 3))) +
      ∑ a, ∑ b, (if a < b then (if a.val < k ∧ b.val < k then 0 else
        ∑ i, Θ (zz ω w a) (zz ω w b) (G a i * G a i * G b i)) else 0) -
      (lin G (zz ω w) - lin G (zz ω (π w))) := by
    intro w
    rw [decomp ω hω G w, decomp ω hω G (π w), hz w, ← sing_diff G k, ← prt_diff G k,
      ← trp_same G k hC1]
    ring
  refine cl_congr key (cl_sub (cl_add ?_ ?_) (cl_sub (S5_cl ω G) ?_))
  · refine cl_sum _ _ (fun a _ => ?_)
    by_cases ha : a.val < k
    · simp only [if_pos ha]; exact cl_const 0
    · simp only [if_neg ha]
      obtain ⟨e, he⟩ := hev a ha
      refine cl_congr (fun w => by rw [lift_toBit_zz ω hω, he]) ?_
      refine cl_congr (fun w => show _ = e * (2 * liftBit 4 (w (a, 0))) + e * (2 * liftBit 4 (w (a, 1)))
        - e * (2 * liftBit 4 (w (a, 0)) * liftBit 4 (w (a, 1))) by ring) ?_
      exact cl_sub (cl_add (cl_smul _ (cl_smul _ (cl_var _))) (cl_smul _ (cl_smul _ (cl_var _))))
        (cl_smul _ (cl_two_var_var _ _))
  · refine cl_sum _ _ (fun a _ => cl_sum _ _ (fun b _ => ?_))
    by_cases hab : a < b
    · simp only [if_pos hab]
      by_cases hk : a.val < k ∧ b.val < k
      · simp only [if_pos hk]; exact cl_const 0
      · simp only [if_neg hk]
        refine pair_cl ω hω G a b ?_
        exact hC1 a a b (fun h => hk ⟨h.1, h.2.2⟩)
    · simp only [if_neg hab]; exact cl_const 0
  · exact cl_comp_proj (fun x : Fin m × Fin 2 => x.1.val < k) (S5_cl ω G)

end F4part

section Diff

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- Indicator vector of a finite set of variables. -/
def W (S : Finset β) : β → ZMod 2 := fun x => if x ∈ S then 1 else 0

/-- Second difference at `0`. -/
def D2 (c : (β → ZMod 2) → ZMod 4) (s t : β) : ZMod 4 :=
  c (W {s, t}) - c (W {s}) - c (W {t}) + c (W ∅)

/-- Third difference at `0`. -/
def D3 (c : (β → ZMod 2) → ZMod 4) (s t u : β) : ZMod 4 :=
  c (W {s, t, u}) - c (W {s, t}) - c (W {s, u}) - c (W {t, u}) + c (W {s}) + c (W {t}) +
    c (W {u}) - c (W ∅)

lemma lift_W (S : Finset β) (j : β) : liftBit 4 (W S j) = if j ∈ S then 1 else 0 := by
  unfold W; split_ifs <;> decide

/-- Functions of degree at most two (no parity condition). -/
def Q2 (c : (β → ZMod 2) → ZMod 4) : Prop :=
  ∃ (c₀ : ZMod 4) (a : β → ZMod 4) (b : β → β → ZMod 4), ∀ w,
    c w = c₀ + ∑ j, a j * liftBit 4 (w j) + ∑ j, ∑ l, b j l * liftBit 4 (w j) * liftBit 4 (w l)

lemma q2_eval {c : (β → ZMod 2) → ZMod 4} {c₀ : ZMod 4} {a : β → ZMod 4} {b : β → β → ZMod 4}
    (h : ∀ w, c w = c₀ + ∑ j, a j * liftBit 4 (w j) +
      ∑ j, ∑ l, b j l * liftBit 4 (w j) * liftBit 4 (w l)) (S : Finset β) :
    c (W S) = c₀ + ∑ j ∈ S, a j + ∑ j ∈ S, ∑ l ∈ S, b j l := by
  rw [h]
  have e1 : ∑ j, a j * liftBit 4 (W S j) = ∑ j ∈ S, a j := by
    simp only [lift_W, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have e2 : ∑ j, ∑ l, b j l * liftBit 4 (W S j) * liftBit 4 (W S l) = ∑ j ∈ S, ∑ l ∈ S, b j l := by
    have : ∀ j, ∑ l, b j l * liftBit 4 (W S j) * liftBit 4 (W S l) =
        if j ∈ S then ∑ l ∈ S, b j l else 0 := by
      intro j
      by_cases hj : j ∈ S
      · rw [if_pos hj]
        simp only [lift_W, if_pos hj, mul_one, mul_ite, mul_zero]
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      · rw [if_neg hj]
        simp only [lift_W, if_neg hj, mul_zero, zero_mul, Finset.sum_const_zero]
    simp only [this]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [e1, e2]

lemma q2_D3 {c : (β → ZMod 2) → ZMod 4} (hc : Q2 c) (s t u : β) (hst : s ≠ t) (hsu : s ≠ u)
    (htu : t ≠ u) : D3 c s t u = 0 := by
  obtain ⟨c₀, a, b, h⟩ := hc
  unfold D3
  simp only [q2_eval h]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hst, hsu, htu,
    or_self, not_false_eq_true, Finset.sum_singleton, Finset.sum_empty]
  ring

lemma cl_q2 {c : (β → ZMod 2) → ZMod 4} (hc : Cl c) : Q2 c := by
  obtain ⟨c₀, a, b, h⟩ := hc
  refine ⟨c₀, a, fun j l => 2 * b j l, fun w => ?_⟩
  rw [h, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun l _ => by ring)

lemma cl_D2 {c : (β → ZMod 2) → ZMod 4} (hc : Cl c) (s t : β) (hst : s ≠ t) :
    2 * D2 c s t = 0 := by
  obtain ⟨c₀, a, b, h⟩ := hc
  have h' : ∀ w, c w = c₀ + ∑ j, a j * liftBit 4 (w j) +
      ∑ j, ∑ l, (2 * b j l) * liftBit 4 (w j) * liftBit 4 (w l) := by
    intro w; rw [h w, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => by ring)
  unfold D2
  simp only [q2_eval h']
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hst,
    not_false_eq_true, Finset.sum_singleton, Finset.sum_empty]
  have h4 : (4 : ZMod 4) = 0 := by decide
  linear_combination (b s t + b t s) * h4

lemma D3_sub (c d : (β → ZMod 2) → ZMod 4) (s t u : β) :
    D3 (fun w => c w - d w) s t u = D3 c s t u - D3 d s t u := by
  unfold D3; ring

lemma D2_sub (c d : (β → ZMod 2) → ZMod 4) (s t : β) :
    D2 (fun w => c w - d w) s t = D2 c s t - D2 d s t := by
  unfold D2; ring

/-- Toggling an irrelevant first variable kills the differences. -/
lemma D3_toggle (v : (β → ZMod 2) → ZMod 4) (s t u : β) (hst : s ≠ t) (hsu : s ≠ u)
    (hv : ∀ T : Finset β, s ∉ T → v (W (insert s T)) = v (W T)) : D3 v s t u = 0 := by
  unfold D3
  have e1 := hv {t, u} (by simp [hst, hsu])
  have e2 := hv {t} (by simp [hst])
  have e3 := hv {u} (by simp [hsu])
  have e4 := hv ∅ (by simp)
  simp only [Finset.insert_empty] at e4
  rw [e1, e2, e3, e4]; ring

lemma D2_toggle (v : (β → ZMod 2) → ZMod 4) (s t : β) (hst : s ≠ t)
    (hv : ∀ T : Finset β, s ∉ T → v (W (insert s T)) = v (W T)) : D2 v s t = 0 := by
  unfold D2
  have e2 := hv {t} (by simp [hst])
  have e4 := hv ∅ (by simp)
  simp only [Finset.insert_empty] at e4
  rw [e2, e4]; ring

end Diff

section Nec

/-- Per-position exponent. -/
def hh (f : F4) : ZMod 4 := liftBit 4 (toBit (f ^ 3)) - liftBit 4 (tr f)

lemma hh_zero : hh 0 = 0 := by unfold hh; simp [toBit, tr_zero', liftBit]

lemma hh_fω (ω : F4) (hω : ω ^ 2 = ω + 1) (p : ZMod 2 × ZMod 2) :
    hh (fω ω p) = liftBit 4 (if p = 0 then 0 else 1) - liftBit 4 p.2 := by
  unfold hh; rw [toBit_fω ω hω, tr_fω ω hω]

lemma D3id (x y z : F4) :
    hh (x + y + z) - hh (x + y) - hh (x + z) - hh (y + z) + hh x + hh y + hh z - hh 0 =
      2 * liftBit 4 (tr (x * y * z)) := by
  obtain ⟨ω, hω⟩ := exists_omega
  obtain ⟨p, rfl⟩ := fω_surj ω hω x
  obtain ⟨q, rfl⟩ := fω_surj ω hω y
  obtain ⟨r, rfl⟩ := fω_surj ω hω z
  rw [hh_zero, show fω ω p * fω ω q * fω ω r = fω ω (mulT (mulT p q) r) by
    rw [fω_mul ω hω, fω_mul ω hω]]
  simp only [← fω_add]
  simp only [hh_fω ω hω, tr_fω ω hω]
  revert p q r; decide

lemma D2id (x y : F4) :
    2 * (hh (x + y) - hh x - hh y + hh 0) = 2 * liftBit 4 (tr (x ^ 2 * y)) := by
  obtain ⟨ω, hω⟩ := exists_omega
  obtain ⟨p, rfl⟩ := fω_surj ω hω x
  obtain ⟨q, rfl⟩ := fω_surj ω hω y
  rw [hh_zero, show fω ω p ^ 2 * fω ω q = fω ω (mulT (mulT p p) q) by
    rw [fω_mul ω hω, fω_mul ω hω, sq]]
  simp only [← fω_add]
  simp only [hh_fω ω hω, tr_fω ω hω]
  revert p q; decide

lemma tr_nondeg1 (ω : F4) (hω : ω ^ 2 = ω + 1) (S : F4) (h1 : tr S = 0) (h2 : tr (ω * S) = 0) :
    S = 0 := by
  obtain ⟨p, rfl⟩ := fω_surj ω hω S
  have hm : ω * fω ω p = fω ω (mulT (0, 1) p) := by
    rw [fω_mul ω hω]; congr 1; simp [fω]
  rw [hm, tr_fω ω hω] at h2
  rw [tr_fω ω hω] at h1
  rw [fω_eq_zero ω hω]
  clear hm
  revert p; decide

lemma tr_nondeg2 (ω : F4) (hω : ω ^ 2 = ω + 1) (S : F4) (h1 : tr (ω * S) = 0)
    (h2 : tr (ω ^ 2 * S) = 0) : S = 0 := by
  obtain ⟨p, rfl⟩ := fω_surj ω hω S
  have hm : ω * fω ω p = fω ω (mulT (0, 1) p) := by
    rw [fω_mul ω hω]; congr 1; simp [fω]
  have hm2 : ω ^ 2 * fω ω p = fω ω (mulT (1, 1) p) := by
    rw [fω_mul ω hω]; congr 1; simp [fω]; rw [hω]; ring
  rw [hm2, tr_fω ω hω] at h2
  rw [hm, tr_fω ω hω] at h1
  rw [fω_eq_zero ω hω]
  clear hm hm2
  revert p; decide

lemma two_lift_inj (t t' : ZMod 2) (h : 2 * liftBit 4 t = 2 * liftBit 4 t') : t = t' := by
  revert t t'; decide

variable (ω : F4) (hω : ω ^ 2 = ω + 1) {ι : Type*} [Fintype ι] {m : ℕ} (G : Fin m → ι → F4)

lemma sum_zz_W (S : Finset (Fin m × Fin 2)) (i : ι) :
    ∑ a, zz ω (W S) a * G a i = ∑ y ∈ S, ![ω, ω ^ 2] y.2 * G y.1 i := by
  have h1 : ∀ a, zz ω (W S) a * G a i =
      ∑ j : Fin 2, (if (a, j) ∈ S then ![ω, ω ^ 2] j * G a i else 0) := by
    intro a
    unfold zz W
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    split_ifs <;> simp <;> ring
  simp only [h1]
  rw [← Fintype.sum_prod_type' (fun a j => if (a, j) ∈ S then ![ω, ω ^ 2] j * G a i else 0)]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

include hω in
lemma P_W (S : Finset (Fin m × Fin 2)) :
    csExponent ω G (W S) = ∑ i, hh (∑ y ∈ S, ![ω, ω ^ 2] y.2 * G y.1 i) := by
  rw [csExp_eq ω hω G (W S)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [sum_zz_W]; rfl

include hω in
lemma P_D3 (s t u : Fin m × Fin 2) (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u) :
    D3 (csExponent ω G) s t u = 2 * liftBit 4 (tr (![ω, ω ^ 2] s.2 * ![ω, ω ^ 2] t.2 *
      ![ω, ω ^ 2] u.2 * ∑ i, G s.1 i * G t.1 i * G u.1 i)) := by
  unfold D3
  simp only [P_W ω hω G]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hst, hsu, htu,
    or_self, not_false_eq_true, Finset.sum_singleton, Finset.sum_empty]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  rw [Finset.mul_sum, tr_sum', ← two_lift_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← add_assoc, D3id]
  congr 2
  ring

include hω in
lemma P_D2 (s t : Fin m × Fin 2) (hst : s ≠ t) :
    2 * D2 (csExponent ω G) s t = 2 * liftBit 4 (tr (![ω, ω ^ 2] s.2 ^ 2 * ![ω, ω ^ 2] t.2 *
      ∑ i, G s.1 i ^ 2 * G t.1 i)) := by
  unfold D2
  simp only [P_W ω hω G]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hst,
    not_false_eq_true, Finset.sum_singleton, Finset.sum_empty]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  rw [Finset.mul_sum, Finset.mul_sum, tr_sum', ← two_lift_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [D2id]
  congr 2
  ring


lemma D3_swap12 {β : Type*} [DecidableEq β] (c : (β → ZMod 2) → ZMod 4) (s t u : β) :
    D3 c s t u = D3 c t s u := by
  unfold D3
  rw [Finset.insert_comm s t, Finset.pair_comm s t]; ring

lemma D3_swap23 {β : Type*} [DecidableEq β] (c : (β → ZMod 2) → ZMod 4) (s t u : β) :
    D3 c s t u = D3 c s u t := by
  unfold D3
  rw [Finset.pair_comm t u]; ring

lemma tr_omega (ω : F4) (hω : ω ^ 2 = ω + 1) : tr ω = 1 := by
  apply (algebraMap (ZMod 2) F4).injective
  rw [tr_formula, hω, map_one]
  linear_combination two_eq_zero_F4 * ω

include hω in
lemma omega3 : ω ^ 3 = 1 := by
  have hω0 : ω ≠ 0 := by intro h; rw [h] at hω; simp at hω
  exact cube_F4 ω hω0

include hω in
/-- From the second difference on the two bits of row `a`. -/
lemma single_of_D2 (a : Fin m) (t : ZMod 2)
    (h : 2 * D2 (csExponent ω G) (a, 0) (a, 1) = 2 * liftBit 4 t) :
    ∑ i, G a i * G a i * G a i = algebraMap (ZMod 2) F4 t := by
  rw [P_D2 ω hω G (a, 0) (a, 1) (by simp)] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h
  have h3 := omega3 ω hω
  have hK : ω ^ 2 * ω ^ 2 = ω := by linear_combination ω * h3
  rw [hK] at h
  have ht := two_lift_inj _ _ h
  have hsum : ∑ i, G a i ^ 2 * G a i = algebraMap (ZMod 2) F4 (∑ i, toBit (G a i ^ 3)) := by
    rw [map_sum]; simp only [algebraMap_toBit_cube]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [hsum, mul_comm, tr_smul', tr_omega ω hω, mul_one] at ht
  rw [show (∑ i, G a i * G a i * G a i) = ∑ i, G a i ^ 2 * G a i by
    exact Finset.sum_congr rfl (fun i _ => by ring), hsum, ht]

include hω in
lemma pair_of_D3 (a b : Fin m) (hab : a ≠ b)
    (h0 : D3 (csExponent ω G) (a, 0) (a, 1) (b, 0) = 0)
    (h1 : D3 (csExponent ω G) (a, 0) (a, 1) (b, 1) = 0) :
    ∑ i, G a i * G a i * G b i = 0 := by
  have hne : ∀ j : Fin 2, (a, (0 : Fin 2)) ≠ (b, j) := fun j h => hab (congrArg Prod.fst h)
  have hne' : ∀ j : Fin 2, (a, (1 : Fin 2)) ≠ (b, j) := fun j h => hab (congrArg Prod.fst h)
  rw [P_D3 ω hω G _ _ _ (by simp) (hne 0) (hne' 0)] at h0
  rw [P_D3 ω hω G _ _ _ (by simp) (hne 1) (hne' 1)] at h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0 h1
  have h3 := omega3 ω hω
  have k0 : ω * ω ^ 2 * ω = ω := by linear_combination ω * h3
  have k1 : ω * ω ^ 2 * ω ^ 2 = ω ^ 2 := by linear_combination ω ^ 2 * h3
  rw [k0] at h0; rw [k1] at h1
  have t0 := two_lift_inj _ 0 (by rw [h0]; decide)
  have t1 := two_lift_inj _ 0 (by rw [h1]; decide)
  exact tr_nondeg2 ω hω _ t0 t1

include hω in
lemma triple_of_D3 (a b c : Fin m) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h0 : D3 (csExponent ω G) (a, 0) (b, 0) (c, 0) = 0)
    (h1 : D3 (csExponent ω G) (a, 0) (b, 0) (c, 1) = 0) :
    ∑ i, G a i * G b i * G c i = 0 := by
  have n1 : ∀ x y : Fin m, x ≠ y → ∀ j l : Fin 2, (x, j) ≠ (y, l) :=
    fun x y hxy j l h => hxy (congrArg Prod.fst h)
  rw [P_D3 ω hω G _ _ _ (n1 a b hab 0 0) (n1 a c hac 0 0) (n1 b c hbc 0 0)] at h0
  rw [P_D3 ω hω G _ _ _ (n1 a b hab 0 0) (n1 a c hac 0 1) (n1 b c hbc 0 1)] at h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0 h1
  have h3 := omega3 ω hω
  have k0 : ω * ω * ω = 1 := by linear_combination h3
  have k1 : ω * ω * ω ^ 2 = ω := by linear_combination ω * h3
  rw [k0, one_mul] at h0; rw [k1] at h1
  have t0 := two_lift_inj _ 0 (by rw [h0]; decide)
  have t1 := two_lift_inj _ 0 (by rw [h1]; decide)
  exact tr_nondeg1 ω hω _ t0 t1

end Nec

section Q2c

variable {β : Type*} [Fintype β] [DecidableEq β]

lemma q2_congr {c d : (β → ZMod 2) → ZMod 4} (h : ∀ w, c w = d w) (hd : Q2 d) : Q2 c := by
  obtain ⟨c₀, a, b, hb⟩ := hd
  exact ⟨c₀, a, b, fun w => (h w).trans (hb w)⟩

lemma q2_const (k : ZMod 4) : Q2 (fun _ : β → ZMod 2 => k) := ⟨k, 0, 0, fun w => by simp⟩

lemma q2_add {c d : (β → ZMod 2) → ZMod 4} (hc : Q2 c) (hd : Q2 d) : Q2 (fun w => c w + d w) := by
  obtain ⟨c₀, a, b, hc⟩ := hc
  obtain ⟨d₀, a', b', hd⟩ := hd
  refine ⟨c₀ + d₀, fun j => a j + a' j, fun j l => b j l + b' j l, fun w => ?_⟩
  have e1 : ∑ j, (a j + a' j) * liftBit 4 (w j) =
      ∑ j, a j * liftBit 4 (w j) + ∑ j, a' j * liftBit 4 (w j) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun j _ => by ring)
  have e2 : ∑ j, ∑ l, (b j l + b' j l) * liftBit 4 (w j) * liftBit 4 (w l) =
      ∑ j, ∑ l, b j l * liftBit 4 (w j) * liftBit 4 (w l) +
        ∑ j, ∑ l, b' j l * liftBit 4 (w j) * liftBit 4 (w l) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun l _ => by ring)
  show c w + d w = _
  rw [hc w, hd w, e1, e2]; ring

lemma q2_sum {γ : Type*} (s : Finset γ) (c : γ → (β → ZMod 2) → ZMod 4) (h : ∀ x ∈ s, Q2 (c x)) :
    Q2 (fun w => ∑ x ∈ s, c x w) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact q2_congr (fun w => by simp) (q2_const 0)
  | insert a s ha ih =>
    refine q2_congr (fun w => Finset.sum_insert ha) (q2_add (h a (Finset.mem_insert_self a s)) ?_)
    exact ih (fun x hx => h x (Finset.mem_insert_of_mem hx))

lemma q2_prod (j l : β) : Q2 (fun w : β → ZMod 2 => liftBit 4 (w j) * liftBit 4 (w l)) := by
  refine ⟨0, 0, fun j' l' => if j' = j then (if l' = l then 1 else 0) else 0, fun w => ?_⟩
  have : ∑ x, ∑ y, (if x = j then (if y = l then (1 : ZMod 4) else 0) else 0) *
      liftBit 4 (w x) * liftBit 4 (w y) = liftBit 4 (w j) * liftBit 4 (w l) := by
    rw [Finset.sum_eq_single j (fun x _ hx => by simp [hx]) (by simp)]
    rw [Finset.sum_eq_single l (fun y _ hy => by simp [hy]) (by simp)]
    simp
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  rw [this]

end Q2c

end G67

open G67 in
/-- **CS transversality condition** (arXiv:2608.09727v1, Eq. (67), Sec. 4.5, p. 32; proof App. A,
pp. 56-60). For an `F_4` matrix `G` with `k` logical rows, binarized in the self-dual basis
`(ω, ω²)`, let `P` be the exponent (mod 4) of transversal `CS` on `|Σ_a z_a g_a⟩`,
`z_a = x_a ω + y_a ω²`, over all `m` wires. (1) The non-Clifford part of `P` acts only on the
logical wires iff `Σ_i g_{ai} g_{bi} g_{ci} = 0` for all `a, b, c` not all logical (App. A.1).
(2) Transversal `CS` implements `⊗_{a<k} CS(x_a, y_a)` up to Clifford corrections iff Eq. (67). -/
theorem solution (ω : BinField 2) (hω : ω ^ 2 = ω + 1) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {m : ℕ} (G : Fin m → ι → BinField 2) (k : ℕ) (hk : k ≤ m) :
    (NonCliffordOnLogical 4 (csExponent ω G) (fun j : Fin m × Fin 2 => j.1.val < k) ↔
        ∀ a b c : Fin m, ¬ (a.val < k ∧ b.val < k ∧ c.val < k) →
          ∑ i, G a i * G b i * G c i = 0) ∧
      (ImplementsUpToClifford 4 (csExponent ω G)
          (fun w => ∑ a : Fin m, if a.val < k then liftBit 4 (w (a, 0)) * liftBit 4 (w (a, 1)) else 0) ↔
        ThreeOrth G k) := by
  classical
  -- symmetric reductions shared by both parts
  have hpairS : ∀ x y : Fin m, (∑ i, G x i * G y i * G y i) = ∑ i, G y i * G y i * G x i :=
    fun x y => Finset.sum_congr rfl (fun i _ => by ring)
  have hpairS' : ∀ x y : Fin m, (∑ i, G x i * G y i * G x i) = ∑ i, G x i * G x i * G y i :=
    fun x y => Finset.sum_congr rfl (fun i _ => by ring)
  have n1 : ∀ x y : Fin m, x ≠ y → ∀ j l : Fin 2, (x, j) ≠ (y, l) :=
    fun x y hxy j l h => hxy (congrArg Prod.fst h)
  constructor
  · constructor
    · rintro ⟨v, hv, himp⟩
      unfold ImplementsUpToClifford at himp
      rw [cl_iff] at himp
      have htog : ∀ s : Fin m × Fin 2, ¬ s.1.val < k → ∀ T : Finset (Fin m × Fin 2), s ∉ T →
          v (W (insert s T)) = v (W T) := by
        intro s hs T _
        apply hv
        intro j hj
        have hjs : j ≠ s := fun h => hs (h ▸ hj)
        simp [W, Finset.mem_insert, hjs]
      have hD3 : ∀ s t u : Fin m × Fin 2, s ≠ t → s ≠ u → t ≠ u → ¬ s.1.val < k →
          D3 (csExponent ω G) s t u = 0 := by
        intro s t u hst hsu htu hs
        have h1 := q2_D3 (cl_q2 himp) s t u hst hsu htu
        rw [D3_sub, D3_toggle v s t u hst hsu (htog s hs), sub_zero] at h1
        exact h1
      have hD2 : ∀ a : Fin m, ¬ a.val < k →
          2 * D2 (csExponent ω G) (a, 0) (a, 1) = 2 * liftBit 4 0 := by
        intro a ha
        have h1 := cl_D2 himp (a, 0) (a, 1) (by simp)
        rw [D2_sub, D2_toggle v (a, 0) (a, 1) (by simp) (htog (a, 0) ha), sub_zero] at h1
        rw [h1]; decide
      have hpair : ∀ x y : Fin m, x ≠ y → ¬ (x.val < k ∧ y.val < k) →
          ∑ i, G x i * G x i * G y i = 0 := by
        intro x y hxy hxy'
        by_cases hx : x.val < k
        · have hy : ¬ y.val < k := fun h => hxy' ⟨hx, h⟩
          refine pair_of_D3 ω hω G x y hxy ?_ ?_
          · rw [D3_swap23, D3_swap12]
            exact hD3 _ _ _ (n1 y x (Ne.symm hxy) 0 0) (n1 y x (Ne.symm hxy) 0 1) (by simp) hy
          · rw [D3_swap23, D3_swap12]
            exact hD3 _ _ _ (n1 y x (Ne.symm hxy) 1 0) (n1 y x (Ne.symm hxy) 1 1) (by simp) hy
        · refine pair_of_D3 ω hω G x y hxy ?_ ?_
          · exact hD3 _ _ _ (by simp) (n1 x y hxy 0 0) (n1 x y hxy 1 0) hx
          · exact hD3 _ _ _ (by simp) (n1 x y hxy 0 1) (n1 x y hxy 1 1) hx
      intro a b c habc
      by_cases hab : a = b
      · subst hab
        by_cases hac : a = c
        · subst hac
          have ha : ¬ a.val < k := fun h => habc ⟨h, h, h⟩
          rw [single_of_D2 ω hω G a 0 (hD2 a ha), map_zero]
        · exact hpair a c hac (fun h => habc ⟨h.1, h.1, h.2⟩)
      · by_cases hbc : b = c
        · subst hbc
          rw [hpairS]
          exact hpair b a (Ne.symm hab) (fun h => habc ⟨h.2, h.1, h.1⟩)
        · by_cases hac : a = c
          · subst hac
            rw [hpairS']
            exact hpair a b hab (fun h => habc ⟨h.1, h.2, h.1⟩)
          · -- all distinct
            by_cases ha : a.val < k
            · by_cases hb : b.val < k
              · have hc : ¬ c.val < k := fun h => habc ⟨ha, hb, h⟩
                refine triple_of_D3 ω hω G a b c hab hac hbc ?_ ?_
                · rw [D3_swap23, D3_swap12]
                  exact hD3 _ _ _ (n1 c a (Ne.symm hac) 0 0) (n1 c b (Ne.symm hbc) 0 0)
                    (n1 a b hab 0 0) hc
                · rw [D3_swap23, D3_swap12]
                  exact hD3 _ _ _ (n1 c a (Ne.symm hac) 1 0) (n1 c b (Ne.symm hbc) 1 0)
                    (n1 a b hab 0 0) hc
              · refine triple_of_D3 ω hω G a b c hab hac hbc ?_ ?_
                · rw [D3_swap12]
                  exact hD3 _ _ _ (n1 b a (Ne.symm hab) 0 0) (n1 b c hbc 0 0)
                    (n1 a c hac 0 0) hb
                · rw [D3_swap12]
                  exact hD3 _ _ _ (n1 b a (Ne.symm hab) 0 0) (n1 b c hbc 0 1)
                    (n1 a c hac 0 1) hb
            · refine triple_of_D3 ω hω G a b c hab hac hbc ?_ ?_
              · exact hD3 _ _ _ (n1 a b hab 0 0) (n1 a c hac 0 0) (n1 b c hbc 0 0) ha
              · exact hD3 _ _ _ (n1 a b hab 0 0) (n1 a c hac 0 1) (n1 b c hbc 0 1) ha
    · intro hC1
      exact nonCliff_of_cond ω hω G k hC1
  · constructor
    · intro himp
      unfold ImplementsUpToClifford at himp
      rw [cl_iff] at himp
      set L : (Fin m × Fin 2 → ZMod 2) → ZMod 4 := fun w => ∑ a : Fin m,
        if a.val < k then liftBit 4 (w (a, 0)) * liftBit 4 (w (a, 1)) else 0 with hLdef
      have hQL : Q2 L := by
        refine q2_sum _ _ (fun a _ => ?_)
        by_cases ha : a.val < k
        · simp only [if_pos ha]; exact q2_prod _ _
        · simp only [if_neg ha]; exact q2_const 0
      have hD3 : ∀ s t u : Fin m × Fin 2, s ≠ t → s ≠ u → t ≠ u →
          D3 (csExponent ω G) s t u = 0 := by
        intro s t u hst hsu htu
        have h1 := q2_D3 (cl_q2 himp) s t u hst hsu htu
        rw [D3_sub, q2_D3 hQL s t u hst hsu htu, sub_zero] at h1
        exact h1
      have hD2L : ∀ a : Fin m, D2 L (a, 0) (a, 1) = liftBit 4 (if a.val < k then 1 else 0) := by
        intro a
        unfold D2
        simp only [hLdef, lift_W]
        have e1 : ∀ x : Fin m, ((x, (0 : Fin 2)) ∈ ({(a, 0), (a, 1)} : Finset (Fin m × Fin 2))) ↔
            x = a := by intro x; simp
        have e2 : ∀ x : Fin m, ((x, (1 : Fin 2)) ∈ ({(a, 0), (a, 1)} : Finset (Fin m × Fin 2))) ↔
            x = a := by intro x; simp
        simp only [e1, e2, Finset.mem_singleton, Prod.mk.injEq, Finset.notMem_empty]
        simp
        rw [Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (by simp)]
        by_cases ha : a.val < k
        · simp only [if_pos ha, if_true]; decide
        · simp only [if_neg ha]; decide
      intro a b c
      by_cases hab : a = b
      · subst hab
        by_cases hac : a = c
        · subst hac
          simp only [true_and]
          have h1 := cl_D2 himp (a, 0) (a, 1) (by simp)
          rw [D2_sub, mul_sub, sub_eq_zero, hD2L] at h1
          rw [single_of_D2 ω hω G a _ h1]
          split_ifs <;> simp
        · rw [if_neg (fun h => hac h.2.1)]
          exact pair_of_D3 ω hω G a c hac (hD3 _ _ _ (by simp) (n1 a c hac 0 0) (n1 a c hac 1 0))
            (hD3 _ _ _ (by simp) (n1 a c hac 0 1) (n1 a c hac 1 1))
      · rw [if_neg (fun h => hab h.1)]
        by_cases hbc : b = c
        · subst hbc
          rw [hpairS]
          exact pair_of_D3 ω hω G b a (Ne.symm hab)
            (hD3 _ _ _ (by simp) (n1 b a (Ne.symm hab) 0 0) (n1 b a (Ne.symm hab) 1 0))
            (hD3 _ _ _ (by simp) (n1 b a (Ne.symm hab) 0 1) (n1 b a (Ne.symm hab) 1 1))
        · by_cases hac : a = c
          · subst hac
            rw [hpairS']
            exact pair_of_D3 ω hω G a b hab
              (hD3 _ _ _ (by simp) (n1 a b hab 0 0) (n1 a b hab 1 0))
              (hD3 _ _ _ (by simp) (n1 a b hab 0 1) (n1 a b hab 1 1))
          · exact triple_of_D3 ω hω G a b c hab hac hbc
              (hD3 _ _ _ (n1 a b hab 0 0) (n1 a c hac 0 0) (n1 b c hbc 0 0))
              (hD3 _ _ _ (n1 a b hab 0 0) (n1 a c hac 0 1) (n1 b c hbc 0 1))
    · intro hG
      exact implements_of_threeOrth ω hω G k hG
