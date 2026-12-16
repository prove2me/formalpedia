-- Prove2me | solution 1 for ApproxStabilizerRank.clifford_averaging_tensor_power
-- status  : ACCEPTED   (prove)
-- author  : @wdaochen
-- created : 2026-12-15T23:47:03.97215+00:00
-- url     : https://prove2.me/submissions/bb0cb5f3-8a1a-4ea7-9c76-4b8bf3ce1f90

import Definitions.hex_93.hex_34.Def_StabilizerRank

open StabilizerRank
open scoped BigOperators Matrix
noncomputable section

namespace MagicAverage

variable {n k N : ℕ}

abbrev Op (n : ℕ) := Matrix (Bits n) (Bits n) ℂ

def pack (p : Fin k × Fin n ≃ Fin N) : Bits N ≃ (Fin k → Bits n) :=
  (Equiv.arrowCongr p.symm (Equiv.refl Bool)).trans (Equiv.curry _ _ _)

lemma pack_apply (p : Fin k × Fin n ≃ Fin N) (x : Bits N) (i : Fin k) (j : Fin n) :
    pack p x i j = x (p (i,j)) := rfl

lemma pack_prod (p : Fin k × Fin n ≃ Fin N) (f : Fin N → ℂ) :
    ∏ j, f j = ∏ i : Fin k, ∏ j : Fin n, f (p (i,j)) := by
  rw [← Equiv.prod_comp p f, Fintype.prod_prod_type]

def vec (p : Fin k × Fin n ≃ Fin N) (v : Fin k → QState n) : QState N :=
  fun x => ∏ i, v i (pack p x i)

def mat (p : Fin k × Fin n ≃ Fin N) (A : Fin k → Op n) : Op N :=
  Matrix.of fun x y => ∏ i, A i (pack p x i) (pack p y i)

lemma sum_prod {R : Type} [CommSemiring R] (p : Fin k × Fin n ≃ Fin N)
    (f : Fin k → Bits n → R) :
    ∑ x : Bits N, ∏ i, f i (pack p x i) = ∏ i, ∑ b, f i b := by
  rw [Fintype.prod_sum]
  exact Equiv.sum_comp (pack p) (fun x => ∏ i, f i (x i))

lemma mat_mul (p : Fin k × Fin n ≃ Fin N) (A B : Fin k → Op n) :
    mat p A * mat p B = mat p (fun i => A i * B i) := by
  ext x y
  simp only [Matrix.mul_apply, mat, Matrix.of_apply, ← Finset.prod_mul_distrib]
  exact sum_prod p (fun i b => A i (pack p x i) b * B i b (pack p y i))

lemma mat_star (p : Fin k × Fin n ≃ Fin N) (A : Fin k → Op n) :
    star (mat p A) = mat p (fun i => star (A i)) := by
  ext x y
  simp [Matrix.star_apply, mat, star_prod]

lemma mat_vec (p : Fin k × Fin n ≃ Fin N) (A : Fin k → Op n) (v : Fin k → QState n) :
    (mat p A) *ᵥ vec p v = vec p (fun i => A i *ᵥ v i) := by
  funext x
  simp only [Matrix.mulVec, dotProduct, mat, vec, Matrix.of_apply, ← Finset.prod_mul_distrib]
  exact sum_prod p (fun i b => A i (pack p x i) b * v i b)

lemma prod_eq_ite {ι α : Type} [Fintype ι] [DecidableEq α] (x y : ι → α) (f : ι → ℂ) :
    (∏ i, if x i = y i then f i else 0) = if x = y then ∏ i, f i else 0 := by
  by_cases h : x = y
  · simp [h]
  rw [if_neg h]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

lemma mat_one (p : Fin k × Fin n ≃ Fin N) :
    mat p (fun _ => 1) = 1 := by
  ext x y
  simp only [mat, Matrix.of_apply, Matrix.one_apply]
  rw [prod_eq_ite (pack p x) (pack p y) (fun _ => 1)]
  simp

lemma vec_zero (p : Fin k × Fin n ≃ Fin N) :
    vec p (fun _ => zeroState n) = zeroState N := by
  funext x
  change (∏ i, if pack p x i = pack p (fun _ => false) i then (1 : ℂ) else 0) = _
  unfold zeroState
  rw [prod_eq_ite (pack p x) (pack p (fun _ => false)) (fun _ => 1)]
  simp

def bitP (a b x y : Bool) : ℂ :=
  if x = xor a y then (if b && y then -1 else 1) else 0

lemma pauli_prod (a b x y : Bits n) :
    pauliMatrix a b x y = ∏ i, bitP (a i) (b i) (x i) (y i) := by
  unfold bitP
  rw [prod_eq_ite x (fun i => xor (a i) (y i)) (fun i => if b i && y i then -1 else 1)]
  simp only [pauliMatrix, Matrix.of_apply, ← Finset.prod_filter, Finset.prod_const]

lemma mat_pauli (p : Fin k × Fin n ≃ Fin N) (a b : Bits N) :
    mat p (fun i => pauliMatrix (pack p a i) (pack p b i)) = pauliMatrix a b := by
  ext x y
  simp only [mat, Matrix.of_apply, pauli_prod, pack_apply]
  exact (pack_prod p (fun j => bitP (a j) (b j) (x j) (y j))).symm

lemma mat_pauli_mem (p : Fin k × Fin n ≃ Fin N) (A : Fin k → Op n)
    (h : ∀ i, A i ∈ pauliGroupSet n) (d : ℕ) :
    Complex.I ^ d • mat p A ∈ pauliGroupSet N := by
  choose c a b he using (show ∀ i, ∃ (c : Fin 4) (a b : Bits n),
    A i = Complex.I ^ (c : ℕ) • pauliMatrix a b from h)
  refine ⟨⟨(d + ∑ i, (c i : ℕ)) % 4, Nat.mod_lt _ (by decide)⟩, (pack p).symm a,
    (pack p).symm b, ?_⟩
  rw [← mat_pauli p]
  simp only [Equiv.apply_symm_apply]
  ext x y
  simp only [mat, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, he,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← Complex.I_pow_eq_pow_mod, pow_add, mul_assoc]

lemma cliff_mat (p : Fin k × Fin n ≃ Fin N) (A : Fin k → Op n)
    (hA : ∀ i, IsCliffordUnitary (A i)) : IsCliffordUnitary (mat p A) := by
  constructor
  · rw [Matrix.mem_unitaryGroup_iff, mat_star, mat_mul]
    have h : (fun i => A i * star (A i)) = (fun _ => (1 : Op n)) :=
      funext fun i => Matrix.mem_unitaryGroup_iff.mp (hA i).1
    rw [h, mat_one]
  · rintro P ⟨c, a, b, rfl⟩
    rw [← mat_pauli p, Matrix.mul_smul, Matrix.smul_mul, mat_star, mat_mul, mat_mul]
    apply mat_pauli_mem
    intro i
    exact (hA i).2 _ ⟨0, pack p a i, pack p b i, by simp⟩

lemma stab_vec (p : Fin k × Fin n ≃ Fin N) (v : Fin k → QState n)
    (hv : ∀ i, IsStabilizerState (v i)) : IsStabilizerState (vec p v) := by
  choose A hA he using (show ∀ i, ∃ A, IsCliffordUnitary A ∧
    v i = A *ᵥ zeroState n from hv)
  refine ⟨mat p A, cliff_mat p A hA, ?_⟩
  rw [← vec_zero p, mat_vec, ← funext he]


-- The monomial Cliffords fixing the target state.
def ω : ℂ := Complex.exp (Complex.I * (Real.pi : ℂ) / 4)

lemma ω_sq : ω ^ 2 = Complex.I := by
  unfold ω
  rw [sq, ← Complex.exp_add]
  convert Complex.exp_pi_div_two_mul_I using 2
  ring

lemma norm_ω : ‖ω‖ = 1 := by
  simp [ω, Complex.norm_exp, Complex.div_ofReal_re]

def bitT (x : Bool) : ℂ := (if x then ω else 1) / (Real.sqrt 2 : ℂ)

def T (n : ℕ) : QState n := fun x => ∏ i, bitT (x i)

def shift (b : Bits n) : Bits n ≃ Bits n where
  toFun x := fun i => xor (b i) (x i)
  invFun x := fun i => xor (b i) (x i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

lemma shift_twice (b x : Bits n) : shift b (shift b x) = x := (shift b).symm_apply_apply x

lemma shift_comm (b x : Bits n) : shift b x = shift x b := by
  funext i
  exact Bool.xor_comm _ _

lemma shift_eq (b x y : Bits n) : y = shift b x ↔ x = shift b y := by
  constructor <;> rintro rfl <;> exact (shift_twice _ _).symm

def w (b x : Bool) : ℂ := if b then (if x then ω else -Complex.I * ω) else 1

lemma norm_w (b x : Bool) : ‖w b x‖ = 1 := by
  cases b <;> cases x <;> simp [w, norm_ω]

lemma w_bitT (b x : Bool) : w b x * bitT (xor b x) = bitT x := by
  cases b <;> cases x <;> simp [w, bitT]
  rw [← mul_div_assoc, mul_assoc, ← sq, ω_sq, Complex.I_mul_I, neg_div, neg_neg, one_div]
  rw [div_eq_mul_inv]

def rotPow (b a z : Bool) : ℕ :=
  if b then (if a then 1 else 0) + (if z then 2 else 0) else 0

lemma w_pauli (b a z x y : Bool) :
    w b x * bitP a z (xor b x) y = Complex.I ^ rotPow b a z *
      (bitP a (xor z (b && a)) x (xor b y) * w b (xor b y)) := by
  cases b <;> cases a <;> cases z <;> cases x <;> cases y <;>
    norm_num [w, bitP, rotPow, pow_succ, ← mul_assoc, Complex.I_mul_I]

def weight (b x : Bits n) : ℂ := ∏ i, w (b i) (x i)

lemma norm_weight (b x : Bits n) : ‖weight b x‖ = 1 := by
  simp [weight, norm_prod, norm_w]

lemma weight_T (b x : Bits n) : weight b x * T n (shift b x) = T n x := by
  unfold weight T
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => w_bitT (b i) (x i))

def rot (b : Bits n) : Op n := Matrix.of fun x y =>
  if y = shift b x then weight b x else 0

lemma rot_mul (b : Bits n) (A : Op n) (x y : Bits n) :
    (rot b * A) x y = weight b x * A (shift b x) y := by
  simp [Matrix.mul_apply, rot, ite_mul]

lemma mul_rot (b : Bits n) (A : Op n) (x y : Bits n) :
    (A * rot b) x y = A x (shift b y) * weight b (shift b y) := by
  simp only [Matrix.mul_apply, rot, Matrix.of_apply, shift_eq b _ y, mul_ite, mul_zero]
  simp

lemma rot_vec (b : Bits n) (v : QState n) (x : Bits n) :
    (rot b *ᵥ v) x = weight b x * v (shift b x) := by
  simp [Matrix.mulVec, dotProduct, rot, ite_mul]

lemma rot_unitary (b : Bits n) : rot b * star (rot b) = 1 := by
  ext x y
  rw [rot_mul, Matrix.star_apply, Matrix.one_apply]
  change weight b x * star (if shift b x = shift b y then weight b y else 0) = _
  by_cases h : x = y
  · subst y
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_weight]
  · simp [h]

lemma cliff_rot (b : Bits n) : IsCliffordUnitary (rot b) := by
  refine ⟨Matrix.mem_unitaryGroup_iff.mpr (rot_unitary b), ?_⟩
  rintro P ⟨c, a, z, rfl⟩
  let z' : Bits n := fun i => xor (z i) (b i && a i)
  let e := ∑ i, rotPow (b i) (a i) (z i)
  have h : rot b * pauliMatrix a z = Complex.I ^ e • (pauliMatrix a z' * rot b) := by
    ext x y
    rw [rot_mul, Matrix.smul_apply, smul_eq_mul, mul_rot, pauli_prod, pauli_prod]
    unfold weight e
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => w_pauli (b i) (a i) (z i) (x i) (y i))
  refine ⟨⟨(c.val + e) % 4, Nat.mod_lt _ (by decide)⟩, a, z', ?_⟩
  rw [Matrix.mul_smul, h, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc,
    rot_unitary, Matrix.mul_one, smul_smul, ← pow_add, Complex.I_pow_eq_pow_mod]


-- Rank bookkeeping with actual decompositions, including the zero vector.
def Dec (v : QState n) (r : ℕ) : Prop :=
  ∃ (c : Fin r → ℂ) (s : Fin r → QState n), (∀ j, IsStabilizerState (s j)) ∧
    ∀ x, v x = ∑ j, c j * s j x

lemma dec_index {ι : Type} [Fintype ι] (v : QState n) (c : ι → ℂ) (s : ι → QState n)
    (hs : ∀ j, IsStabilizerState (s j)) (he : ∀ x, v x = ∑ j, c j * s j x) :
    Dec v (Fintype.card ι) := by
  let e := (Fintype.equivFin ι).symm
  exact ⟨c ∘ e, s ∘ e, fun j => hs _, fun x =>
    (he x).trans (e.sum_comp (fun i => c i * s i x)).symm⟩

lemma dec_rank (v : QState n) : Dec v (stabRank v) := by
  have h : Dec v (Fintype.card (Bits n)) := by
    apply dec_index v (fun b => v b / weight b b) (fun b => rot b *ᵥ zeroState n)
    · exact fun b => ⟨rot b, cliff_rot b, rfl⟩
    · intro x
      have hz (b : Bits n) : shift b x = (fun _ => false) ↔ x = b := by
        rw [eq_comm, shift_eq, show shift b (fun _ => false) = b by
          funext i; change xor (b i) false = _; simp]
      have hw : weight x x ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_weight]; norm_num)
      simp only [rot_vec, zeroState, hz, mul_ite, mul_one, mul_zero]
      simp [hw]
  exact Nat.sInf_mem (s := {r : ℕ | Dec v r}) ⟨_, h⟩

lemma Dec.rank_le {v : QState n} {r : ℕ} (h : Dec v r) : stabRank v ≤ r :=
  Nat.sInf_le (s := {l : ℕ | Dec v l}) h

lemma Dec.scale {v : QState n} {r : ℕ} (h : Dec v r) (a : ℂ) :
    Dec (fun x => a * v x) r := by
  obtain ⟨c, s, hs, he⟩ := h
  refine ⟨fun j => a * c j, s, hs, fun x => ?_⟩
  simp only [he, Finset.mul_sum, mul_assoc]

lemma Dec.rotate {v : QState n} {r : ℕ} (h : Dec v r) (b : Bits n) :
    Dec (rot b *ᵥ v) r := by
  obtain ⟨c, s, hs, he⟩ := h
  refine ⟨c, fun j => rot b *ᵥ s j, ?_, ?_⟩
  · intro j
    obtain ⟨A, hA, hj⟩ := hs j
    refine ⟨rot b * A, ⟨mul_mem (cliff_rot b).1 hA.1, ?_⟩, ?_⟩
    · intro P hP
      have ht := (cliff_rot b).2 _ (hA.2 P hP)
      simpa only [star_mul, Matrix.mul_assoc] using ht
    · simp only [hj, Matrix.mulVec_mulVec]
  · intro x
    simp only [rot_vec, he, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

lemma Dec.add {v u : QState n} {r l : ℕ} (h : Dec v r) (g : Dec u l) :
    Dec (fun x => v x + u x) (r + l) := by
  obtain ⟨c, s, hs, he⟩ := h
  obtain ⟨d, t, ht, hf⟩ := g
  have hc : Fintype.card (Fin r ⊕ Fin l) = r + l := by simp
  rw [← hc]
  apply dec_index _ (Sum.elim c d) (Sum.elim s t)
  · rintro (j | j)
    · exact hs j
    · exact ht j
  · intro x
    rw [Fintype.sum_sum_type, he, hf]
    rfl

lemma Dec.power {v : QState n} {r : ℕ} (h : Dec v r) (p : Fin k × Fin n ≃ Fin N) :
    Dec (vec p (fun _ => v)) (r ^ k) := by
  obtain ⟨c, s, hs, he⟩ := h
  have hc : Fintype.card (Fin k → Fin r) = r ^ k := by simp [Fintype.card_fun]
  rw [← hc]
  apply dec_index _ (fun j : Fin k → Fin r => ∏ i, c (j i))
    (fun j => vec p (fun i => s (j i)))
  · exact fun j => stab_vec p _ (fun i => hs _)
  · intro x
    simp only [vec, he, ← Finset.prod_mul_distrib]
    exact Fintype.prod_sum (fun i j => c j * s j (pack p x i))


-- Euclidean quantities. We work in coordinates so no norm on Pi types is used.
def mass (v : QState n) : ℝ := ∑ x, ‖v x‖ ^ 2
def amp (v : QState n) : ℂ := ∑ x, star (T n x) * v x

lemma mass_nonneg (v : QState n) : 0 ≤ mass v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma mass_scale (v : QState n) (a : ℂ) :
    mass (fun x => a * v x) = ‖a‖ ^ 2 * mass v := by
  simp only [mass, norm_mul, mul_pow, Finset.mul_sum]

lemma amp_scale (v : QState n) (a : ℂ) :
    amp (fun x => a * v x) = a * amp v := by
  simp only [amp, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma amp_add (v u : QState n) : amp (fun x => v x + u x) = amp v + amp u := by
  simp only [amp, mul_add, Finset.sum_add_distrib]

lemma mass_power (v : QState n) (p : Fin k × Fin n ≃ Fin N) :
    mass (vec p (fun _ => v)) = mass v ^ k := by
  simp only [mass, vec, norm_prod, ← Finset.prod_pow]
  rw [sum_prod p (fun _ x => ‖v x‖ ^ 2)]
  simp

lemma amp_power (v : QState n) (p : Fin k × Fin n ≃ Fin N) :
    amp (vec p (fun _ => v)) = amp v ^ k := by
  have h : T N = vec p (fun _ => T n) := funext fun x =>
    pack_prod p (fun i => bitT (x i))
  unfold amp
  rw [h]
  simp only [vec, star_prod, ← Finset.prod_mul_distrib]
  rw [sum_prod p (fun _ x => star (T n x) * v x)]
  simp

lemma bitT_norm (x : Bool) : ‖bitT x‖ ^ 2 = (2 : ℝ)⁻¹ := by
  cases x <;> simp [bitT, norm_div, norm_ω, div_pow, Real.sq_sqrt, inv_pow]

lemma T_norm (x : Bits n) : ‖T n x‖ ^ 2 = (Fintype.card (Bits n) : ℝ)⁻¹ := by
  simp [T, norm_prod, ← Finset.prod_pow, bitT_norm, Fintype.card_fun, Bits, inv_pow]

lemma T_mass (n : ℕ) : mass (T n) = 1 := by
  have hd : (Fintype.card (Bits n) : ℝ) ≠ 0 := by positivity
  simp [mass, T_norm, hd]

lemma T_point (x : Bits n) : (Fintype.card (Bits n) : ℂ) * (T n x * star (T n x)) = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, T_norm,
    Complex.ofReal_inv, Complex.ofReal_natCast, mul_inv_cancel₀]
  exact_mod_cast (Fintype.card_pos (α := Bits n)).ne'

lemma mass_err (v : QState n) :
    mass (fun x => v x - T n x) = mass v + 1 - 2 * (amp v).re := by
  have id (x : Bits n) : ‖v x - T n x‖ ^ 2 =
      ‖v x‖ ^ 2 + ‖T n x‖ ^ 2 - 2 * (star (T n x) * v x).re := by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.star_def,
      Complex.sq_norm, Complex.sq_norm, mul_comm (v x)]
  rw [← T_mass n]
  simp only [mass, id, amp, Complex.re_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.mul_sum]

lemma rotate_mass (v : QState n) (b : Bits n) : mass (rot b *ᵥ v) = mass v := by
  simp only [mass, rot_vec, norm_mul, norm_weight, one_mul]
  exact (shift b).sum_comp (fun x => ‖v x‖ ^ 2)

lemma rotate_amp (v : QState n) (b : Bits n) : amp (rot b *ᵥ v) = amp v := by
  refine Fintype.sum_equiv (shift b) _ _ ?_
  intro x
  rw [rot_vec, ← weight_T b x, star_mul, mul_assoc, ← mul_assoc (star (weight b x)),
    mul_comm (star (weight b x)), Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, norm_weight]
  simp

lemma rotate_mean (v : QState n) (x : Bits n) :
    (∑ b, (rot b *ᵥ v) x) = (Fintype.card (Bits n) : ℂ) * T n x * amp v := by
  unfold amp
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (shift x) _ _ ?_
  intro b
  rw [rot_vec, shift_comm x b, ← weight_T b x]
  calc
    _ = (Fintype.card (Bits n) : ℂ) * (T n (shift b x) * star (T n (shift b x))) *
        (weight b x * v (shift b x)) := by rw [T_point, one_mul]
    _ = _ := by ring


lemma normalize (v : QState n) (δ : ℝ) (hp : 0 < 1 - δ ^ 2)
    (he : mass (fun x => v x - T n x) ≤ δ ^ 2) :
    ∃ u : QState n, Dec u (stabRank v) ∧ amp u = 1 ∧ mass u ≤ (1 - δ ^ 2)⁻¹ := by
  rw [mass_err] at he
  have hv := mass_nonneg v
  have ha : amp v ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at he
    linarith
  refine ⟨_, (dec_rank v).scale (amp v)⁻¹, ?_, ?_⟩
  · rw [amp_scale, inv_mul_cancel₀ ha]
  rw [mass_scale, norm_inv, inv_pow, inv_mul_eq_div, ← one_div (1 - δ ^ 2)]
  apply (div_le_div_iff₀ (pow_pos (norm_pos_iff.mpr ha) 2) hp).mpr
  rw [one_mul, Complex.sq_norm, Complex.normSq_apply]
  have hz := mul_le_mul_of_nonneg_right he hp.le
  nlinarith only [hz, sq_nonneg ((amp v).re - (1 - δ ^ 2)), sq_nonneg (amp v).im]

-- At each step we take a translate with nonpositive real cross term.
def cross (u v : QState n) : ℝ := ∑ x, (u x * star (v x)).re

lemma mass_plus (u v : QState n) : mass (fun x => u x + v x) = mass u + mass v + 2 * cross u v := by
  simp only [mass, cross, Complex.star_def, Complex.sq_norm, Complex.normSq_add,
    Finset.sum_add_distrib, Finset.mul_sum]

lemma choose_rot (v : QState n) (ha : amp v = 1) (z : QState n) :
    ∃ b, cross z (fun x => (rot b *ᵥ v) x - T n x) ≤ 0 := by
  have h0 (x : Bits n) : (∑ b, ((rot b *ᵥ v) x - T n x)) = 0 := by
    rw [Finset.sum_sub_distrib, rotate_mean, ha, mul_one]
    simp
  have hsum : (∑ b, cross z (fun x => (rot b *ᵥ v) x - T n x)) = 0 := by
    unfold cross
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [← Complex.re_sum, ← Finset.mul_sum, ← star_sum, h0]
    simp
  obtain ⟨b, _, hb⟩ := Finset.exists_le_of_sum_le (g := fun _ => (0 : ℝ))
    Finset.univ_nonempty (hsum.le.trans (by simp))
  exact ⟨b, hb⟩

lemma choose_many {r : ℕ} (v : QState n) (hr : Dec v r) (ha : amp v = 1) (l : ℕ) :
    ∃ u : QState n, Dec u (l * r) ∧ amp u = (l : ℂ) ∧
      mass (fun x => u x - (l : ℂ) * T n x) ≤ l * mass v := by
  induction l with
  | zero =>
    refine ⟨fun _ => 0, ?_, ?_, ?_⟩
    · rw [zero_mul]
      exact ⟨Fin.elim0, Fin.elim0, fun j => Fin.elim0 j, by simp⟩
    · simp [amp]
    · simp [mass]
  | succ l ih =>
    obtain ⟨u, hu, ha', he⟩ := ih
    obtain ⟨b, hb⟩ := choose_rot v ha (fun x => u x - (l : ℂ) * T n x)
    rw [Nat.succ_mul]
    refine ⟨_, hu.add (hr.rotate b), ?_, ?_⟩
    · rw [amp_add, ha', rotate_amp, ha, Nat.cast_succ]
    have hid : (fun x => u x + (rot b *ᵥ v) x - ((l + 1 : ℕ) : ℂ) * T n x) =
        (fun x => (u x - (l : ℂ) * T n x) + ((rot b *ᵥ v) x - T n x)) := by
      funext x
      push_cast
      ring
    rw [hid, mass_plus, mass_err, rotate_mass, rotate_amp, ha, Complex.one_re, Nat.cast_succ]
    linarith


lemma compress {r : ℕ} (v : QState n) (hr : Dec v r) (ha : amp v = 1)
    (p : ℝ) (hp : 0 < p) (hp' : p ≤ 1) (hv : mass v ≤ p⁻¹) :
    ∃ u : QState n, amp u = 1 ∧ mass (fun x => u x - T n x) ≤ 1 / 16 ∧
      p * (stabRank u : ℝ) ≤ 17 * r := by
  let l := ⌈16 * p⁻¹⌉₊
  have hl : 16 * p⁻¹ ≤ (l : ℝ) := Nat.le_ceil _
  have hl' : (l : ℝ) < 16 * p⁻¹ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hlpos : (0 : ℝ) < l := lt_of_lt_of_le (by positivity) hl
  have hlc : (l : ℂ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by exact_mod_cast hlpos.ne')
  obtain ⟨u, hu, hau, heu⟩ := choose_many v hr ha l
  refine ⟨fun x => (l : ℂ)⁻¹ * u x, ?_, ?_, ?_⟩
  · rw [amp_scale, hau, inv_mul_cancel₀ hlc]
  · have hid : (fun x => (l : ℂ)⁻¹ * u x - T n x) =
        (fun x => (l : ℂ)⁻¹ * (u x - l * T n x)) := by
      funext x
      rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hlc, one_mul]
    rw [hid, mass_scale, norm_inv, Complex.norm_natCast, inv_pow, inv_mul_eq_div]
    apply (div_le_div_iff₀ (pow_pos hlpos 2) (by norm_num : (0 : ℝ) < 16)).mpr
    nlinarith only [heu, mul_le_mul_of_nonneg_left hv hlpos.le,
      mul_le_mul_of_nonneg_left hl hlpos.le]
  · have hr' : (stabRank (fun x => (l : ℂ)⁻¹ * u x) : ℝ) ≤ (l : ℝ) * r := by
      exact_mod_cast (hu.scale (l : ℂ)⁻¹).rank_le
    have hc : p * l ≤ 17 := by
      have h := mul_lt_mul_of_pos_left hl' hp
      rw [mul_add, mul_left_comm p, mul_inv_cancel₀ hp.ne'] at h
      linarith
    refine (mul_le_mul_of_nonneg_left hr' hp.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)

end MagicAverage

open MagicAverage

theorem solution (n : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (h₁ : δ < 1)
    (ψ : QState n)
    (hψ : (∑ x : Bits n, ‖ψ x -
        (∏ j : Fin n, ((if x j then Complex.exp (Complex.I * (Real.pi : ℂ) / 4)
                         else (1 : ℂ)) / (Real.sqrt 2 : ℂ)))‖ ^ 2) ≤ δ ^ 2)
    (k : ℕ) (hk : 0 < k) :
    let T : QState (n * k) := fun x => ∏ j : Fin (n * k),
        ((if x j then Complex.exp (Complex.I * (Real.pi : ℂ) / 4)
          else (1 : ℂ)) / (Real.sqrt 2 : ℂ))
    ∃ v : QState (n * k),
      (∑ x, star (T x) * v x) = 1 ∧
      (∑ x, ‖v x - T x‖ ^ 2) ≤ (1 : ℝ) / 16 ∧
      (1 - δ ^ 2) ^ k * (stabRank v : ℝ) ≤ 17 * (stabRank ψ : ℝ) ^ k := by
  have hp : 0 < 1 - δ ^ 2 := by nlinarith
  have hp' : 1 - δ ^ 2 ≤ 1 := sub_le_self _ (sq_nonneg _)
  obtain ⟨u, hu, hau, hmu⟩ := normalize ψ δ hp hψ
  let p : Fin k × Fin n ≃ Fin (n * k) := (Equiv.prodComm _ _).trans finProdFinEquiv
  have hpow : mass (vec p (fun _ => u)) ≤ ((1 - δ ^ 2) ^ k)⁻¹ := by
    rw [mass_power, ← inv_pow]
    exact pow_le_pow_left₀ (mass_nonneg u) hmu k
  have hav : amp (vec p (fun _ => u)) = 1 := by rw [amp_power, hau, one_pow]
  obtain ⟨v, hv, he, hc⟩ := compress _ (hu.power p) hav _ (pow_pos hp k)
    (pow_le_one₀ hp.le hp') hpow
  rw [Nat.cast_pow] at hc
  exact ⟨v, hv, he, hc⟩

end
