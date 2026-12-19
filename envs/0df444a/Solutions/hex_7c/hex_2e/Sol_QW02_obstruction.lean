-- Prove2me | solution 1 for QW02.obstruction
-- status  : ACCEPTED   (prove)
-- author  : @mprotti
-- created : 2026-12-19T16:26:29.743313+00:00
-- url     : https://prove2.me/submissions/5609f253-cc7f-41e3-a588-7c3cd5fa89ce

import Definitions.hex_ab.hex_0d.Def_QW02_coverable

namespace QW02.Exclude
open QW02.PathObstruction QW02.PathBranches QW02.PathJoint
namespace PathObstruction

variable {L : ℕ} {R : Type*} [CommRing R]

/-- Add the coordinate vector at i. Only shifts with i ≤ L occur below. -/
def shift (u : Config L R) (i : ℕ) : Config L R :=
  fun j => u j + if j.val = i then 1 else 0

theorem shift_comm (u : Config L R) (i j : ℕ) :
    shift (shift u i) j = shift (shift u j) i := by
  funext k
  exact add_right_comm _ _ _

theorem shift_injective (i : ℕ) : Function.Injective (fun u : Config L R => shift u i) := by
  intro u v h
  funext j
  exact add_right_cancel (congrFun h j)

section Propagation
variable {Y : Type*}

/-- Combine the explicit endpoint dependence with any function of the local row. -/
def weight (combine : R → Y → Y) (g : Fin (L + 1) → R → Y)
    (i : Fin (L + 1)) (u : Config L R) : Y :=
  combine (drift u i) (g i (row u i))

private lemma first (hL : 2 ≤ L) (u : Config L R) (combine : R → Y → Y)
    (g : Fin (L + 1) → R → Y) :
    weight combine g 0 (shift u 1) = weight combine g 0 u := by
  have h : row (shift u 1) 0 = row u 0 := by
    simp only [row, Fin.val_zero, ↓reduceIte]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    simp [shift, show j.val ≠ 1 by omega]
  simp [weight, h, drift, show 0 ≠ L by omega]

private lemma interior (u : Config L R) (combine : R → Y → Y)
    (g : Fin (L + 1) → R → Y) (k : ℕ) (hk : k + 1 < L) :
    weight combine g ⟨k + 1, by omega⟩ (shift u (k + 2)) =
      weight combine g ⟨k + 1, by omega⟩ (shift u k) := by
  have h : row (shift u (k + 2)) ⟨k + 1, by omega⟩ =
      row (shift u k) ⟨k + 1, by omega⟩ := by
    simp [row, hk, shift, show k + 1 + 1 ≠ k by omega]
    ac_rfl
  simp [weight, h, drift, hk.ne]

/-- At a single base point u, suppose that on every edge (i,j) of the path,
invariance of the i-weight under shift j implies the reciprocal invariance.
Then the last weight must ignore the additional unit of endpoint drift. -/
theorem propagate (hL : 2 ≤ L) (u : Config L R) (combine : R → Y → Y)
    (g : Fin (L + 1) → R → Y)
    (edge : ∀ i j : Fin (L + 1), j.val = i.val + 1 →
      weight combine g i (shift u j.val) = weight combine g i u →
      weight combine g j (shift u i.val) = weight combine g j u) :
    combine (u ⟨L - 1, by omega⟩ + 1) (g (Fin.last L) 0) =
      combine (u ⟨L - 1, by omega⟩) (g (Fin.last L) 0) := by
  have along (k : ℕ) (hk : k < L) :
      weight combine g ⟨k, by omega⟩ (shift u (k + 1)) =
        weight combine g ⟨k, by omega⟩ u := by
    induction k with
    | zero => exact first hL u combine g
    | succ k ih =>
      exact (interior u combine g k hk).trans
        (edge ⟨k, by omega⟩ ⟨k + 1, by omega⟩ rfl (ih (by omega)))
  have penultimate := along (L - 1) (by omega)
  rw [show L - 1 + 1 = L by omega] at penultimate
  have last := edge ⟨L - 1, by omega⟩ (Fin.last L)
    (by simp only [Fin.val_last]; omega) penultimate
  simpa [weight, row, drift, shift, show L ≠ 0 by omega] using last

end Propagation

/-- A gradient has symmetric mixed finite differences. -/
theorem mixed (φ : Config L R → R) (a : Fin (L + 1) → Config L R → R)
    (eq : ∀ u i, φ (shift u i.val) - φ u = a i u)
    (u : Config L R) (i j : Fin (L + 1)) :
    a i (shift u j.val) - a i u = a j (shift u i.val) - a j u := by
  rw [← eq, ← eq, ← eq, ← eq, shift_comm]
  exact sub_sub_sub_comm _ _ _ _

/-- No additive potential exists, even allowing arbitrary nonlinear row functions. -/
theorem additive [Nontrivial R] (hL : 2 ≤ L)
    (φ : Config L R → R) (g : Fin (L + 1) → R → R)
    (eq : ∀ u i, φ (shift u i.val) - φ u = drift u i + g i (row u i)) : False := by
  have h := propagate hL (0 : Config L R) (· + ·) g (by
    intro i j _ hij
    apply sub_eq_zero.mp
    rw [← mixed φ (weight (· + ·) g) eq, hij, sub_self])
  exact one_ne_zero (add_eq_left.mp (add_right_cancel h))

section Multiplicative

variable {K : Type*} [Field K]

/-- In a finite configuration space each coordinate shift permutes the zero set
of any solution. Thus a shift of a nonzero amplitude is still nonzero. -/
theorem nonzero_shift [Finite R] (ψ : Config L R → K)
    (a : Fin (L + 1) → Config L R → K)
    (eq : ∀ u i, ψ (shift u i.val) = a i u * ψ u)
    (u : Config L R) (hu : ψ u ≠ 0) (i : Fin (L + 1)) : ψ (shift u i.val) ≠ 0 := by
  let Z := {v : Config L R // ψ v = 0}
  let f : Z → Z := fun v => ⟨shift v.val i.val, by rw [eq, v.property, mul_zero]⟩
  have inj : Function.Injective f := by
    intro v w h
    exact Subtype.ext (shift_injective i.val (congrArg Subtype.val h))
  intro hz
  obtain ⟨v, hv⟩ := Finite.surjective_of_injective inj ⟨shift u i.val, hz⟩
  have vu : v.val = u := shift_injective i.val (congrArg Subtype.val hv)
  exact hu (vu ▸ v.property)

/-- Multiplicative obstruction for any phase map separating consecutive arguments.
All the local factors are unrestricted, including at zeros of the amplitude. -/
theorem multiplicative [Finite R] (hL : 2 ≤ L)
    (χ : R → K) (sep : ∀ x, χ (x + 1) ≠ χ x)
    (ψ : Config L R → K) (g : Fin (L + 1) → R → K)
    (eq : ∀ u i, ψ (shift u i.val) = χ (drift u i) * g i (row u i) * ψ u) :
    ψ = 0 := by
  funext u
  change ψ u = 0
  by_contra hu
  let a := weight (fun x y => χ x * y) g
  have step (v : Config L R) (i : Fin (L + 1)) :
      ψ (shift v i.val) = a i v * ψ v := eq v i
  have nz (i : Fin (L + 1)) : ψ (shift u i.val) ≠ 0 :=
    nonzero_shift ψ a step u hu i
  have edge (i j : Fin (L + 1)) (_ : j.val = i.val + 1)
      (hij : a i (shift u j.val) = a i u) : a j (shift u i.val) = a j u := by
    apply mul_right_cancel₀ (nz i)
    rw [← step, shift_comm, step, hij, step, step, mul_left_comm]
  have right := propagate hL u (fun x y => χ x * y) g edge
  have hn := nz (Fin.last L)
  rw [eq] at hn
  have hg := right_ne_zero_of_mul (left_ne_zero_of_mul hn)
  simp only [row, Fin.val_last, show L ≠ 0 by omega, lt_self_iff_false, ↓reduceIte] at hg
  exact sep _ (mul_right_cancel₀ hg right)

end Multiplicative

section Prime

variable {p : ℕ} [Fact p.Prime]

/-- Finite-difference formulation for arbitrary prime p, including p = 2. -/
theorem no_potential (hL : 2 ≤ L) :
    ¬ ∃ (φ : Config L (ZMod p) → ZMod p) (g : Fin (L + 1) → ZMod p → ZMod p),
      ∀ u i, φ (shift u i.val) - φ u = drift u i + g i (row u i) := by
  rintro ⟨φ, g, eq⟩
  exact additive hL φ g eq

theorem phase_add (x y : ZMod p) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add, ← add_div, ← mul_add, ← Nat.cast_add]
  rcases lt_or_ge (x.val + y.val) p with h | h
  · rw [ZMod.val_add_of_lt h]
  · have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
    rw [ZMod.val_add_val_of_le h, Nat.cast_add, mul_add, add_div,
      mul_div_cancel_right₀ _ hp, Complex.exp_periodic]

theorem phase_one_ne : phase (1 : ZMod p) ≠ 1 := by
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have hπ : (0 : ℝ) < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  let t : ℝ := 2 * Real.pi / p
  have ht : 0 < t := div_pos hπ (zero_lt_one.trans hp)
  have hlt : t < 2 * Real.pi := div_lt_self hπ hp
  have e : phase (1 : ZMod p) = Complex.exp ((t : ℂ) * Complex.I) := by
    unfold phase t
    rw [ZMod.val_one, Nat.cast_one, mul_one]
    push_cast
    rw [div_mul_eq_mul_div]
  intro h
  rw [e] at h
  have hc := congrArg Complex.re h
  rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at hc
  exact ht.ne' ((Real.cos_eq_one_iff_of_lt_of_lt ((neg_neg_of_pos hπ).trans ht) hlt).mp hc)

theorem phase_step (x : ZMod p) : phase (x + 1) ≠ phase x := by
  intro h
  rw [phase_add] at h
  exact phase_one_ne (p := p) (mul_left_cancel₀ (show phase x ≠ 0 from Complex.exp_ne_zero _)
    (h.trans (mul_one _).symm))

/-- Every complex amplitude satisfying all the shift recurrences vanishes identically.
The functions g need not take values on the unit circle or even be nonzero. -/
theorem amplitude_zero (hL : 2 ≤ L)
    (ψ : Config L (ZMod p) → ℂ) (g : Fin (L + 1) → ZMod p → ℂ)
    (eq : ∀ u i, ψ (shift u i.val) = phase (drift u i) * g i (row u i) * ψ u) :
    ψ = 0 :=
  multiplicative hL phase phase_step ψ g eq

end Prime

end PathObstruction
namespace PathBranches
open PathObstruction
open scoped Matrix
noncomputable section

section Kraus

variable {J F I : Type} [Fintype J] [Fintype F] [DecidableEq F] [Fintype I]

/- The following identity-channel calculation is adapted from QW01 Channel.lean. -/
theorem zero_terms (v : J → ℂ) (h : ∑ j, v j * star (v j) = 0) :
    ∀ j, v j = 0 := by
  have q : (∑ j, Complex.normSq (v j)) = 0 := by
    apply Complex.ofReal_eq_zero.mp
    rw [Complex.ofReal_sum]
    simpa only [← Complex.mul_conj, starRingEnd_apply] using h
  have eq := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j (_ : j ∈ (Finset.univ : Finset J)) => Complex.normSq_nonneg (v j))).mp q
  exact fun i => Complex.normSq_eq_zero.mp (eq i (Finset.mem_univ i))

theorem entry (M : Matrix F F ℂ) (i j a b : F) :
    (M * (Matrix.single a b (1:ℂ) : Matrix F F ℂ) * Mᴴ) i j = M i a * star (M j b) := by
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and]

theorem scalar [Nonempty F] (A : J → Matrix F F ℂ) (h : Recovers A) :
    ∀ j, ∃ c : ℂ, A j = c • (1 : Matrix F F ℂ) := by
  have entries (i j a b : F) :
      (∑ k, A k i a * star (A k j b)) = if a = i ∧ b = j then 1 else 0 := by
    have e := congrArg (fun T : Matrix F F ℂ => T i j) (h (Matrix.single a b 1))
    simpa only [Matrix.sum_apply,entry,Matrix.single_apply] using e
  have off (i a : F) (ha : i ≠ a) : ∀ j, A j i a = 0 := by
    apply zero_terms (fun k => A k i a)
    simpa [Ne.symm ha] using entries i i a a
  have diag (i a : F) : ∀ j, A j i i = A j a a := by
    have sq : (∑ k, (A k i i - A k a a) * star (A k i i - A k a a)) = 0 := by
      simp only [star_sub,sub_mul,mul_sub,Finset.sum_sub_distrib]
      rw [entries,entries,entries,entries]
      simp
    exact fun j => sub_eq_zero.mp (zero_terms _ sq j)
  obtain ⟨b⟩ := ‹Nonempty F›
  intro j
  refine ⟨A j b b, ?_⟩
  ext i a
  by_cases eq : i = a
  · subst a
    simpa using diag i b j
  · simp [off i a eq j, eq]

/-- At one flag value, all pre-decoder branches are proportional to a single
matrix with no zero row. If the entire sector vanishes, take the identity. -/
theorem one_sector {S : Type} (M : S → Matrix F F ℂ) (P : S → Prop)
    (D : J → Matrix F F ℂ) (tp : TP D)
    (sc : ∀ s, P s → ∀ j, ∃ c : ℂ, D j * M s = c • (1 : Matrix F F ℂ)) :
    ∃ U : Matrix F F ℂ, (∀ t, ∃ x, U t x ≠ 0) ∧
      ∀ s, P s → ∃ c : ℂ, M s = c • U := by
  by_cases active : ∃ s, P s ∧ M s ≠ 0
  · obtain ⟨s, hs, nz⟩ := active
    have some : ∃ j, D j * M s ≠ 0 := by
      by_contra! h
      apply nz
      calc
        M s = (∑ j, (D j)ᴴ * D j) * M s := by rw [show _ = _ from tp, Matrix.one_mul]
        _ = 0 := by simp [Matrix.sum_mul, Matrix.mul_assoc, h]
    obtain ⟨j, hj⟩ := some
    obtain ⟨c, hc⟩ := sc s hs j
    have cn : c ≠ 0 := by
      intro he
      exact hj (by rw [hc, he, zero_smul])
    let N := c⁻¹ • D j
    have left : N * M s = 1 := by
      unfold N
      rw [Matrix.smul_mul, hc, inv_smul_smul₀ cn]
    have right : M s * N = 1 := mul_eq_one_comm.mp left
    refine ⟨M s, ?_, ?_⟩
    · intro t
      by_contra! h
      have eq := congrArg (fun A : Matrix F F ℂ => A t t) right
      simp [Matrix.mul_apply, h] at eq
    · intro r hr
      obtain ⟨a, ha⟩ := sc r hr j
      refine ⟨c⁻¹ * a, ?_⟩
      calc
        M r = M s * (N * M r) := by rw [← Matrix.mul_assoc, right, Matrix.one_mul]
        _ = _ := by
          unfold N
          rw [Matrix.smul_mul, ha, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
  · refine ⟨1, fun t => ⟨t, by simp⟩, ?_⟩
    intro s hs
    exact ⟨0, by rw [zero_smul]; exact by_contra fun h => active ⟨s, hs, h⟩⟩

end Kraus

variable {L p : ℕ} [Fact p.Prime]

theorem translate_zero (u : Config L (Site p)) (i : Fin (L + 1)) : translate u i 0 = u := by
  funext j
  simp [translate]

theorem translate_one (u : Config L (Site p)) (i : Fin (L + 1)) :
    translate u i 1 = shift u i.val := rfl

/-- Apply the history to one encoder Kraus matrix, retaining the classical
label 'flag h b' and tracing out the branch index b = (d,u). -/
def branch (h : History L) (V : Encoding L p) (b : Env L p) : Block p :=
  Matrix.of fun t x =>
    match h with
    | none => V (b,t) x
    | some i => phase (-(t * drift b.2 i)) * V ((b.1, translate b.2 i t), t) x

/-- A sector-wise factorization, allowing zero branches and absent flag sectors. -/
def Factors (h : History L) (V : Encoding L p) : Prop :=
  ∃ (U : Site p → Block p) (c : Env L p → ℂ),
    (∀ y t, ∃ x, U y t x ≠ 0) ∧ ∀ b, branch h V b = c b • U (flag h b)

def Exact {m : ℕ} (E : Fin m → Encoding L p) (h : History L) : Prop :=
  ∃ (n : ℕ) (D : Site p → Fin n → Block p), (∀ y, TP (D y)) ∧
    Recovers (fun z : Fin m × Env L p × Fin n =>
      D (flag h z.2.1) z.2.2 * branch h (E z.1) z.2.1)

def Common (L p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (m : ℕ) (E : Fin m → Encoding L p), TP E ∧ ∀ h, Exact E h

/-- Recovery forces the factorization independently for each encoder branch. -/
theorem factors_of_exact {m : ℕ} (E : Fin m → Encoding L p) (h : History L)
    (ok : Exact E h) (a : Fin m) : Factors h (E a) := by
  obtain ⟨n, D, tp, recov⟩ := ok
  have sectors (y : Site p) := one_sector (branch h (E a)) (fun b => flag h b = y)
    (D y) (tp y) (by
      intro b hy j
      rw [← hy]
      exact scalar _ recov (a, b, j))
  choose U hrow hU using sectors
  choose c hc using fun b => hU (flag h b) b rfl
  exact ⟨U, c, hrow, hc⟩

private theorem phase_zero : phase (0 : Site p) = 1 := by simp [phase]

/-- In a fixed spectator sector, the anchor amplitude is zero. We use only
row 0 of each local matrix and row 1 of the anchor matrix for division.
No amplitude or sector coefficient is divided out. -/
theorem sector_vanishes (hL : 2 ≤ L) (V : Encoding L p) (d : Site p)
    (A : Block p) (ψ : Config L (Site p) → ℂ)
    (nz : ∃ z, A 1 z ≠ 0)
    (anchor : ∀ u t x, V ((d,u),t) x = ψ u * A t x)
    (rest : ∀ i, Factors (some i) V) :
    ψ = 0 := by
  choose B c full eq using rest
  choose x hx using fun i y => full i y 0
  obtain ⟨z, hz⟩ := nz
  let label (i : Fin (L + 1)) (r : Site p) := if i.val = L then d else r
  let ratio (i : Fin (L + 1)) (y : Site p) := A 0 (x i y) / B i y 0 (x i y)
  let g (i : Fin (L + 1)) (r : Site p) :=
    ratio i (label i r) * B i (label i r) 1 z / A 1 z
  apply amplitude_zero hL ψ g
  intro u i
  let y := label i (row u i)
  have local_eq (t w : Site p) :
      phase (-(t * drift u i)) * (ψ (translate u i t) * A t w) =
        c i (d,u) * B i y t w := by
    rw [← anchor]
    exact congrArg (fun M : Block p => M t w) (eq i (d,u))
  have h0 := local_eq 0 (x i y)
  rw [zero_mul, neg_zero, phase_zero, one_mul, translate_zero] at h0
  have hc : c i (d,u) = ψ u * ratio i y := by
    unfold ratio
    rw [← mul_div_assoc, eq_div_iff (hx i y)]
    exact h0.symm
  have h1 := local_eq 1 z
  rw [one_mul, translate_one, hc] at h1
  have undo : phase (drift u i) * phase (-(drift u i)) = 1 := by
    rw [← phase_add, add_neg_cancel, phase_zero]
  calc
    ψ (shift u i.val) =
        (phase (drift u i) * (ψ (shift u i.val) * A 1 z) * phase (-(drift u i))) / A 1 z := by
          rw [eq_div_iff hz, mul_right_comm, undo, one_mul]
    _ = _ := by
      rw [mul_assoc, mul_comm (ψ _ * _), h1]
      change _ = phase (drift u i) * (ratio i y * B i y 1 z / A 1 z) * ψ u
      ring

/-- Any matrix admitting all the required branch factorizations is zero. -/
theorem branch_zero (hL : 2 ≤ L) (V : Encoding L p) (all : ∀ h, Factors h V) : V = 0 := by
  obtain ⟨U, c, full, eq⟩ := all none
  ext ⟨⟨d, u⟩, t⟩ x
  have anchor (v : Config L (Site p)) (s w : Site p) :
      V ((d,v),s) w = c (d,v) * U d s w :=
    congrArg (fun M : Block p => M s w) (eq (d,v))
  have h := sector_vanishes hL V d (U d) (fun v => c (d,v)) (full d 1) anchor
    (fun i => all (some i))
  have z : c (d,u) = 0 := congrFun h u
  rw [anchor, z, zero_mul, Matrix.zero_apply]

/-- No common finite-Kraus encoder admits exact recovery for all L + 2 histories.
The receiver may use a different arbitrary trace-preserving decoder at each
classical flag value in each history. -/
theorem no_common_encoder (hL : 2 ≤ L) : ¬ Common L p := by
  rintro ⟨m, E, tp, ok⟩
  have vanish (a : Fin m) : E a = 0 :=
    branch_zero hL (E a) (fun h => factors_of_exact E h (ok h) a)
  simp [TP, vanish] at tp

end
end PathBranches
namespace PathJoint
open PathObstruction PathBranches
open scoped Matrix
noncomputable section

variable {L p : ℕ} [Fact p.Prime]

theorem put_pair (y z : Site p) : (put y)ᴴ * put z = if y = z then 1 else 0 := by
  ext a b
  by_cases eq : y = z
  · subst z
    simp [put, Matrix.mul_apply, Matrix.one_apply, eq_comm]
  · simp [put, Matrix.mul_apply, eq, Ne.symm eq]

theorem put_all : (∑ y : Site p, put y * (put y)ᴴ) = 1 := by
  ext ⟨y,a⟩ ⟨z,b⟩
  simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply, put, ite_and, apply_ite (starRingEnd ℂ)]

theorem extract_mul (h : History L) (b : Env L p) (V : Encoding L p) :
    extract h b * V = branch h V b := by
  ext t x
  simp only [Matrix.mul_apply, extract, Matrix.of_apply, ite_mul, zero_mul, Fintype.sum_ite_eq]
  cases h <;> simp [branch, selected, factor]

variable {m : ℕ}

theorem exact_of_joint (E : Fin m → Encoding L p) (h : History L) :
    JointExact E h → Exact E h := by
  rintro ⟨n, D, tp, ok⟩
  refine ⟨n, fun y j => D j * put y, ?_, ?_⟩
  · intro y
    unfold TP at *
    simp only [Matrix.conjTranspose_mul]
    have he (j : Fin n) : (put y)ᴴ * (D j)ᴴ * (D j * put y) =
        (put y)ᴴ * ((D j)ᴴ * D j) * put y := by simp only [Matrix.mul_assoc]
    simp only [he, ← Matrix.sum_mul, ← Matrix.mul_sum, tp, Matrix.mul_one, put_pair, if_true]
  · simpa only [channel, Matrix.mul_assoc, extract_mul] using ok

end
end PathJoint
end QW02.Exclude
open QW02.Exclude QW02.Exclude.PathBranches
open QW02.Exclude.PathJoint

open QW02 QW02.PathBranches QW02.PathJoint
open scoped Matrix

theorem solution (p L : ℕ) [Fact p.Prime] (hL : 2 ≤ L) :
    ¬ coverable (L := L) p Set.univ := by
  rintro ⟨m,E,tp,ok⟩
  exact no_common_encoder (p := p) hL
    ⟨m,E,tp,fun h => exact_of_joint E h (ok h (Set.mem_univ h))⟩
