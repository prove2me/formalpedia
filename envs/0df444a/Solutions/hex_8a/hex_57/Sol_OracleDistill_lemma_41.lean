-- Prove2me | solution 1 for OracleDistill.lemma_41
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:58:14.164245+00:00
-- url     : https://prove2.me/submissions/4321ef2d-3d9f-4e29-b6da-d6ad823a3155

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
import Definitions.hex_a1.hex_3c.Def_OracleDistill_Oracles
import Definitions.hex_f6.hex_c5.Def_OracleDistill_Protocol
import Theorems.hex_9d.hex_0d.Thm_OracleDistill_lemma_35

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

open OracleDistill
attribute [local instance] Classical.propDecidable

namespace L41

theorem card_weight_eq {n : ℕ} (j : ℕ) :
    (Finset.univ.filter fun a : Bits n => weight a = j).card = n.choose j := by
  have hc : n.choose j = (Finset.powersetCard j (Finset.univ : Finset (Fin n))).card := by simp
  rw [hc]
  refine Finset.card_nbij' (fun a => Finset.univ.filter fun i => a i = true)
    (fun s i => decide (i ∈ s)) ?_ ?_ ?_ ?_
  · intro a ha
    have ha' : weight a = j := by simpa using ha
    simpa [Finset.mem_powersetCard, weight] using ha'
  · intro s hs
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hs
    simp only [Finset.coe_filter, Finset.mem_univ, true_and]
    show weight _ = j
    simp only [weight, decide_eq_true_eq, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact hs.2
  · intro a _; funext i; simp
  · intro s _; ext i; simp

theorem card_Kr (n r : ℕ) : Fintype.card (Kr n r) = Mr n r := by
  rw [Fintype.card_subtype, Mr,
    Finset.card_eq_sum_card_fiberwise (f := weight) (t := Finset.range (r + 1))
      (fun a ha => by simpa [Nat.lt_succ_iff] using ha)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← card_weight_eq j, Finset.filter_filter]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rw [h]; simpa [Nat.lt_succ_iff] using hj

lemma neg_one_sq (k : ℕ) : ((-1 : ℝ) ^ k) * (-1 : ℝ) ^ k = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; norm_num

/-- `(-1)^{a·z}` as a product over the qubits. -/
lemma sign_prod {n : ℕ} (a z : Bits n) :
    (-1 : ℝ) ^ dotB a z = ∏ i, (if (a i && z i) = true then (-1 : ℝ) else 1) := by
  unfold dotB
  rw [← Finset.prod_const, Finset.prod_filter]

/-- Orthogonality of the characters of `{0,1}^n`. -/
lemma char_orth {n : ℕ} (a b : Bits n) :
    ∑ z : Bits n, (-1 : ℝ) ^ dotB a z * (-1 : ℝ) ^ dotB b z = if a = b then (2 : ℝ) ^ n else 0 := by
  have h1 : ∀ z : Bits n, (-1 : ℝ) ^ dotB a z * (-1 : ℝ) ^ dotB b z =
      ∏ i, ((if (a i && z i) = true then (-1 : ℝ) else 1) *
        (if (b i && z i) = true then (-1 : ℝ) else 1)) := by
    intro z
    rw [sign_prod, sign_prod, ← Finset.prod_mul_distrib]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i (β : Bool) => (if (a i && β) = true then (-1 : ℝ) else 1) *
      (if (b i && β) = true then (-1 : ℝ) else 1))]
  have h2 : ∀ i, ∑ β : Bool, ((if (a i && β) = true then (-1 : ℝ) else 1) *
      (if (b i && β) = true then (-1 : ℝ) else 1)) = if a i = b i then 2 else 0 := by
    intro i
    rw [Fintype.sum_bool]
    cases a i <;> cases b i <;> norm_num
  simp_rw [h2]
  by_cases hab : a = b
  · subst hab; simp
  · rw [if_neg hab]
    have : ∃ i, a i ≠ b i := by
      by_contra hc; push_neg at hc; exact hab (funext hc)
    obtain ⟨i, hi⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [if_neg hi])

lemma piOn_mulVec {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] (x : Bits n)
    (ψ : Bits n × E → ℂ) :
    piOn x *ᵥ ψ = fun p => if p.1 = x then ψ p else 0 := by
  funext p
  obtain ⟨x1, e1⟩ := p
  simp only [piOn, proj, ket, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  by_cases hx : x1 = x
  · subst hx
    simp
  · simp [hx]



lemma sgn_sq {k : ℕ} (a z : Bits k) : star (sgn a z) * sgn a z = 1 := by
  unfold sgn
  rw [star_pow, star_neg, star_one, ← mul_pow]
  norm_num

lemma oracle_unitary {n m : ℕ} (f : Bits n → Bits m) : (boolOracleU f)ᴴ * boolOracleU f = 1 := by
  unfold boolOracleU
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext xy
  exact sgn_sq _ _

lemma uAt_unitary {S : Type} [Fintype S] [DecidableEq S] {T : ℕ}
    (U : Fin (T + 1) → Matrix.unitaryGroup S ℂ) (t : ℕ) : (uAt U t)ᴴ * uAt U t = 1 := by
  unfold uAt
  split_ifs with h
  · exact Matrix.UnitaryGroup.star_mul_self (U ⟨t, h⟩)
  · simp

lemma iso_isometry {O A : Type} [Fintype O] [DecidableEq O] [Fintype A] [DecidableEq A] {T : ℕ}
    (Q : PureODProtocol O A T) (G : Matrix O O ℂ) (hG : Gᴴ * G = 1) :
    ∀ t, (Q.isoAfter G t)ᴴ * Q.isoAfter G t = 1 := by
  intro t
  induction t with
  | zero =>
    simp only [PureODProtocol.isoAfter]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (uAt Q.U 0)ᴴ,
      uAt_unitary, Matrix.one_mul]
    ext o o'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    have hu := Q.anc_unit
    unfold IsUnitVec at hu
    by_cases h : o = o'
    · subst h
      simp only [if_true]
      rw [Finset.sum_eq_single o]
      · simp only [if_true]
        have : ∀ a, star (Q.anc a) * Q.anc a = ((‖Q.anc a‖ ^ 2 : ℝ) : ℂ) := by
          intro a; rw [Complex.star_def, Complex.conj_mul']; push_cast; ring
        simp_rw [this]
        rw [← Complex.ofReal_sum, hu, Complex.ofReal_one]
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ o) h
    · simp only [h, if_false]
      apply Finset.sum_eq_zero
      intro b _
      apply Finset.sum_eq_zero
      intro a _
      by_cases hb : b = o
      · subst hb; simp [h]
      · simp [hb]
  | succ t ih =>
    simp only [PureODProtocol.isoAfter]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    have hGK : (G ⊗ₖ (1 : Matrix A A ℂ))ᴴ * (G ⊗ₖ (1 : Matrix A A ℂ)) = 1 := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        hG, Matrix.one_mul, Matrix.one_kronecker_one]
    calc (Q.isoAfter G t)ᴴ * ((G ⊗ₖ (1 : Matrix A A ℂ))ᴴ * (uAt Q.U (t + 1))ᴴ) *
          (uAt Q.U (t + 1) * (G ⊗ₖ (1 : Matrix A A ℂ)) * Q.isoAfter G t)
        = (Q.isoAfter G t)ᴴ * ((G ⊗ₖ (1 : Matrix A A ℂ))ᴴ * ((uAt Q.U (t + 1))ᴴ *
            uAt Q.U (t + 1)) * (G ⊗ₖ (1 : Matrix A A ℂ))) * Q.isoAfter G t := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [uAt_unitary, Matrix.mul_one, hGK, Matrix.mul_one, ih]

lemma ip_eq {S : Type} [Fintype S] (v w : S → ℂ) : ip v w = star v ⬝ᵥ w := by
  unfold ip; simp [dotProduct]

lemma ip_mulVec {S S' : Type} [Fintype S] [Fintype S'] (M : Matrix S' S ℂ) (v w : S → ℂ) :
    ip (M *ᵥ v) (M *ᵥ w) = ip v ((Mᴴ * M) *ᵥ w) := by
  rw [ip_eq, ip_eq, Matrix.star_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec (star v) Mᴴ]

lemma unit_of_iso {S S' : Type} [Fintype S] [Fintype S'] [DecidableEq S] (M : Matrix S' S ℂ)
    (hM : Mᴴ * M = 1)
    (v : S → ℂ) (hv : IsUnitVec v) : IsUnitVec (M *ᵥ v) := by
  have h1 : ∀ (u : S' → ℂ), ((∑ i, ‖u i‖ ^ 2 : ℝ) : ℂ) = ip u u := by
    intro u
    unfold ip
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
  have h2 : ∀ (u : S → ℂ), ((∑ i, ‖u i‖ ^ 2 : ℝ) : ℂ) = ip u u := by
    intro u
    unfold ip
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
  unfold IsUnitVec at hv ⊢
  have := h1 (M *ᵥ v)
  rw [ip_mulVec, hM, Matrix.one_mulVec, ← h2, hv] at this
  exact_mod_cast this

lemma unit_reindex {S S' : Type} [Fintype S] [Fintype S'] (e : S ≃ S') (v : S → ℂ)
    (hv : IsUnitVec v) : IsUnitVec (v ∘ e.symm) := by
  unfold IsUnitVec at hv ⊢
  rw [← hv]
  exact Equiv.sum_comp e.symm (fun i => ‖v i‖ ^ 2)

lemma ip_reindex {S S' : Type} [Fintype S] [Fintype S'] (e : S ≃ S') (v w : S → ℂ) :
    ip (v ∘ e.symm) (w ∘ e.symm) = ip v w := by
  unfold ip
  exact Equiv.sum_comp e.symm (fun i => star (v i) * w i)

lemma unit_pairInput {n m : ℕ} (x0 : Bits n) : IsUnitVec (pairInput (m := m) x0) := by
  unfold IsUnitVec pairInput
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x0]
  · simp only [ket, if_true, one_mul]
    simp only [plusState, norm_div, norm_one, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), div_pow, one_pow, ← pow_mul]
    rw [Finset.sum_const, Finset.card_univ]
    have : Fintype.card (Bits m) = 2 ^ m := by simp
    rw [this, nsmul_eq_mul]
    have h2 : Real.sqrt 2 ^ (m * 2) = 2 ^ m := by
      rw [pow_mul', Real.sq_sqrt (by norm_num)]
    rw [h2]
    push_cast
    field_simp
  · intro b _ hb
    simp [ket, hb]
  · intro h; exact absurd (Finset.mem_univ x0) h

lemma ip_mulVec2 {S S' : Type} [Fintype S] [Fintype S'] (M₁ M₂ : Matrix S' S ℂ) (v w : S → ℂ) :
    ip (M₁ *ᵥ v) (M₂ *ᵥ w) = ip v ((M₁ᴴ * M₂) *ᵥ w) := by
  rw [ip_eq, ip_eq, Matrix.star_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec (star v) M₁ᴴ]

lemma reindex_mulVec {S S' : Type} [Fintype S] [Fintype S'] [DecidableEq S] [DecidableEq S']
    (e : S ≃ S') (M : Matrix S S ℂ) (w : S → ℂ) :
    reindex e e M *ᵥ (w ∘ e.symm) = (M *ᵥ w) ∘ e.symm := by
  rw [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
  congr 2
  funext i
  simp

lemma proj_iso {S S' : Type} [Fintype S] [Fintype S'] [DecidableEq S] [DecidableEq S']
    (V : Matrix S' S ℂ) (hV : Vᴴ * V = 1) : IsProj (V * Vᴴ) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul]

lemma proj_reindex {S S' : Type} [Fintype S] [Fintype S'] [DecidableEq S] [DecidableEq S']
    (e : S ≃ S') (P : Matrix S S ℂ) (hP : IsProj P) : IsProj (reindex e e P) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.conjTranspose_reindex, hP.1]
  · rw [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, hP.2]

/-- Positivity of the Christoffel function of a codespace containing a unit vector. -/
lemma christoffel_nonneg {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] (r : ℕ)
    (P : Matrix (Bits n × E) (Bits n × E) ℂ) (hP : IsProj P) (C : Matrix (Kr n r) (Kr n r) ℂ)
    (hK : KLC r P C) (ψ : Bits n × E → ℂ) (hψ : IsUnitVec ψ) (hψP : P *ᵥ ψ = ψ) (z : Bits n) :
    0 ≤ christoffel C z := by
  have hC35 := (lemma_35 r P hP C hK ψ hψ hψP).2
  have hpsd : ∀ u : Kr n r → ℝ, 0 ≤ (∑ a, ∑ b, (u a : ℂ) * C a b * (u b : ℂ)).re := by
    intro u
    have h := hC35.dotProduct_mulVec_nonneg (fun a => (u a : ℂ))
    have e : star (fun a => (u a : ℂ)) ⬝ᵥ (C *ᵥ fun a => (u a : ℂ)) =
        ∑ a, ∑ b, (u a : ℂ) * C a b * (u b : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [e] at h
    exact (Complex.nonneg_iff.mp h).1
  have h0r : weight (fun _ : Fin n => false) ≤ r := by simp [weight]
  set a0 : Kr n r := ⟨fun _ => false, h0r⟩
  unfold christoffel
  apply le_csInf
  · refine ⟨_, fun a => if a = a0 then 1 else 0, ?_, rfl⟩
    rw [Finset.sum_eq_single a0]
    · simp [vchar, a0, dotB]
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ a0) h
  · rintro t ⟨u, -, rfl⟩
    exact hpsd u

lemma grover_ne {n : ℕ} (x y z : Bits n) (hxy : x ≠ y) :
    groverFun x z ≠ groverFun y z ↔ (z = x ∨ z = y) := by
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    apply h
    funext i
    simp [groverFun, hc.1, hc.2]
  · rintro (rfl | rfl)
    · intro h
      have := congrFun h 0
      simp [groverFun, hxy] at this
    · intro h
      have := congrFun h 0
      simp [groverFun, Ne.symm hxy] at this


/-! ### Norms -/

/-- Squared Euclidean norm. -/
noncomputable def nsq {ι : Type} [Fintype ι] (φ : ι → ℂ) : ℝ := ∑ i, ‖φ i‖ ^ 2

lemma nsq_nonneg {ι : Type} [Fintype ι] (φ : ι → ℂ) : 0 ≤ nsq φ :=
  Finset.sum_nonneg fun i _ => by positivity

lemma nsq_ip {ι : Type} [Fintype ι] (φ : ι → ℂ) : ((nsq φ : ℝ) : ℂ) = ip φ φ := by
  unfold nsq ip
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

lemma nsq_iso {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] (M : Matrix ι' ι ℂ)
    (hM : Mᴴ * M = 1) (φ : ι → ℂ) : nsq (M *ᵥ φ) = nsq φ := by
  have h := nsq_ip (M *ᵥ φ)
  rw [ip_mulVec, hM, Matrix.one_mulVec, ← nsq_ip] at h
  exact_mod_cast h

lemma sqrt_nsq_eq {ι : Type} [Fintype ι] (φ : ι → ℂ) :
    Real.sqrt (nsq φ) = ‖(WithLp.toLp 2 φ : EuclideanSpace ℂ ι)‖ := by
  rw [EuclideanSpace.norm_eq]; rfl

lemma sqrt_nsq_add {ι : Type} [Fintype ι] (a b : ι → ℂ) :
    Real.sqrt (nsq (a + b)) ≤ Real.sqrt (nsq a) + Real.sqrt (nsq b) := by
  rw [sqrt_nsq_eq, sqrt_nsq_eq, sqrt_nsq_eq, WithLp.toLp_add]
  exact norm_add_le _ _

/-- Minkowski's inequality for a weighted `ℓ²` sum. -/
lemma mink {ι : Type} [Fintype ι] (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (a b : ι → ℂ) :
    Real.sqrt (∑ i, c i * ‖a i + b i‖ ^ 2) ≤
      Real.sqrt (∑ i, c i * ‖a i‖ ^ 2) + Real.sqrt (∑ i, c i * ‖b i‖ ^ 2) := by
  set A := ∑ i, c i * ‖a i‖ ^ 2 with hA
  set B := ∑ i, c i * ‖b i‖ ^ 2 with hB
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (by positivity)
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (by positivity)
  have hCS := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => Real.sqrt (c i) * ‖a i‖)
    (fun i => Real.sqrt (c i) * ‖b i‖)
  have e1 : ∀ i, (Real.sqrt (c i) * ‖a i‖) ^ 2 = c i * ‖a i‖ ^ 2 := by
    intro i; rw [mul_pow, Real.sq_sqrt (hc i)]
  have e2 : ∀ i, (Real.sqrt (c i) * ‖b i‖) ^ 2 = c i * ‖b i‖ ^ 2 := by
    intro i; rw [mul_pow, Real.sq_sqrt (hc i)]
  have e3 : ∀ i, (Real.sqrt (c i) * ‖a i‖) * (Real.sqrt (c i) * ‖b i‖) = c i * (‖a i‖ * ‖b i‖) := by
    intro i
    have := Real.mul_self_sqrt (hc i)
    calc (Real.sqrt (c i) * ‖a i‖) * (Real.sqrt (c i) * ‖b i‖)
        = (Real.sqrt (c i) * Real.sqrt (c i)) * (‖a i‖ * ‖b i‖) := by ring
      _ = _ := by rw [this]
  simp only [e1, e2, e3] at hCS
  have hle : ∑ i, c i * ‖a i + b i‖ ^ 2 ≤ (Real.sqrt A + Real.sqrt B) ^ 2 := by
    calc ∑ i, c i * ‖a i + b i‖ ^ 2 ≤ ∑ i, c i * (‖a i‖ + ‖b i‖) ^ 2 := by
          apply Finset.sum_le_sum; intro i _
          apply mul_le_mul_of_nonneg_left _ (hc i)
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ = A + 2 * ∑ i, c i * (‖a i‖ * ‖b i‖) + B := by
          rw [hA, hB, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
      _ ≤ A + 2 * (Real.sqrt A * Real.sqrt B) + B := by linarith
      _ = (Real.sqrt A + Real.sqrt B) ^ 2 := by
          rw [add_sq, Real.sq_sqrt hA0, Real.sq_sqrt hB0]; ring
  calc Real.sqrt (∑ i, c i * ‖a i + b i‖ ^ 2) ≤ Real.sqrt ((Real.sqrt A + Real.sqrt B) ^ 2) :=
        Real.sqrt_le_sqrt hle
    _ = Real.sqrt A + Real.sqrt B := Real.sqrt_sq (by positivity)

/-! ### The weights `(v(x)ᵀv(z))² / M_r²` -/

/-- `(v(x)ᵀ v(z))²/M_r²`. -/
noncomputable def wt {n : ℕ} (r : ℕ) (x z : Bits n) : ℝ :=
  (∑ a : Kr n r, vchar r x a * vchar r z a) ^ 2 / (Mr n r : ℝ) ^ 2

lemma vchar_sq {n : ℕ} (r : ℕ) (z : Bits n) (a : Kr n r) : vchar r z a * vchar r z a = 1 :=
  neg_one_sq _

lemma vchar_abs {n : ℕ} (r : ℕ) (z : Bits n) (a : Kr n r) : |vchar r z a| = 1 := by
  unfold vchar; rw [abs_pow, abs_neg, abs_one, one_pow]

lemma Mr_pos (n r : ℕ) : (0 : ℝ) < Mr n r := by
  have : 1 ≤ Mr n r := by
    unfold Mr
    calc 1 = n.choose 0 := by simp
      _ ≤ ∑ j ∈ Finset.range (r + 1), n.choose j :=
        Finset.single_le_sum (f := fun j => n.choose j) (fun _ _ => Nat.zero_le _) (by simp)
  have h : (1 : ℝ) ≤ Mr n r := by exact_mod_cast this
  linarith

lemma wt_nonneg {n : ℕ} (r : ℕ) (x z : Bits n) : 0 ≤ wt r x z := by
  unfold wt; positivity

lemma wt_le_one {n : ℕ} (r : ℕ) (x z : Bits n) : wt r x z ≤ 1 := by
  unfold wt
  have hM := Mr_pos n r
  rw [div_le_one (by positivity)]
  have h1 : |∑ a : Kr n r, vchar r x a * vchar r z a| ≤ (Mr n r : ℝ) := by
    calc |∑ a : Kr n r, vchar r x a * vchar r z a| ≤ ∑ a : Kr n r, |vchar r x a * vchar r z a| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a : Kr n r, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [abs_mul, vchar_abs, vchar_abs, one_mul]
      _ = (Mr n r : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, card_Kr, nsmul_eq_mul, mul_one]
  have h2 := sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
  exact h2

lemma wt_sum {n : ℕ} (r : ℕ) (z : Bits n) :
    ∑ x : Bits n, wt r x z = (2 : ℝ) ^ n / Mr n r := by
  have hM := Mr_pos n r
  unfold wt
  rw [← Finset.sum_div]
  have e : ∑ x : Bits n, (∑ a : Kr n r, vchar r x a * vchar r z a) ^ 2 =
      ∑ a : Kr n r, ∑ b : Kr n r, vchar r z a * vchar r z b *
        ∑ x : Bits n, vchar r x a * vchar r x b := by
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [e]
  have e2 : ∀ a b : Kr n r, ∑ x : Bits n, vchar r x a * vchar r x b =
      if a = b then (2 : ℝ) ^ n else 0 := by
    intro a b
    unfold vchar
    rw [char_orth]
    simp only [Subtype.ext_iff]
  simp_rw [e2, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, vchar_sq, one_mul]
  rw [Finset.sum_const, Finset.card_univ, card_Kr, nsmul_eq_mul]
  field_simp

/-- Christoffel bound by the weighted mass of a codespace state (Eqs. (F33)-(F35)). -/
lemma christoffel_le_wt {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] (r : ℕ)
    (P : Matrix (Bits n × E) (Bits n × E) ℂ) (hP : IsProj P) (C : Matrix (Kr n r) (Kr n r) ℂ)
    (hK : KLC r P C) (ψ : Bits n × E → ℂ) (hψ : IsUnitVec ψ) (hψP : P *ᵥ ψ = ψ) (x : Bits n) :
    christoffel C x ≤ ∑ z : Bits n, wt r x z * ∑ e : E, ‖ψ (z, e)‖ ^ 2 := by
  have h35 := lemma_35 r P hP C hK ψ hψ hψP
  have hpsd : ∀ u : Kr n r → ℝ, 0 ≤ (∑ a, ∑ b, (u a : ℂ) * C a b * (u b : ℂ)).re := by
    intro u
    have h := h35.2.dotProduct_mulVec_nonneg (fun a => (u a : ℂ))
    have e : star (fun a => (u a : ℂ)) ⬝ᵥ (C *ᵥ fun a => (u a : ℂ)) =
        ∑ a, ∑ b, (u a : ℂ) * C a b * (u b : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [e] at h
    exact (Complex.nonneg_iff.mp h).1
  have hM := Mr_pos n r
  have hp : ∀ z : Bits n, (ip ψ (piOn z *ᵥ ψ)).re = ∑ e : E, ‖ψ (z, e)‖ ^ 2 := by
    intro z
    rw [piOn_mulVec]
    unfold ip
    rw [Fintype.sum_prod_type, Finset.sum_eq_single z]
    · simp only [if_true]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Complex.star_def, Complex.conj_mul']
      norm_cast
    · intro b _ hb
      simp [hb]
    · intro h; exact absurd (Finset.mem_univ z) h
  set p : Bits n → ℝ := fun z => (ip ψ (piOn z *ᵥ ψ)).re with hpdef
  unfold christoffel
  have hmem : (∑ a, ∑ b, (((vchar r x a / Mr n r : ℝ)) : ℂ) * C a b *
      (((vchar r x b / Mr n r : ℝ)) : ℂ)).re ∈ {t : ℝ | ∃ u : Kr n r → ℝ,
        ∑ a, u a * vchar r x a = 1 ∧ t = (∑ a, ∑ b, (u a : ℂ) * C a b * (u b : ℂ)).re} := by
    refine ⟨fun a => vchar r x a / Mr n r, ?_, rfl⟩
    have e : ∀ a, vchar r x a / Mr n r * vchar r x a = 1 / Mr n r := by
      intro a; rw [div_mul_eq_mul_div, vchar_sq]
    simp_rw [e]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_Kr]
    field_simp
  refine (csInf_le ⟨0, ?_⟩ hmem).trans (le_of_eq ?_)
  · rintro t ⟨u, -, rfl⟩
    exact hpsd u
  · rw [h35.1]
    simp only [Matrix.of_apply]
    have e : ∀ a b : Kr n r, (((vchar r x a / Mr n r : ℝ)) : ℂ) *
        (∑ z : Bits n, ((p z * vchar r z a * vchar r z b : ℝ) : ℂ)) *
        (((vchar r x b / Mr n r : ℝ)) : ℂ) =
        ((∑ z : Bits n, p z * (vchar r x a * vchar r z a) * (vchar r x b * vchar r z b) /
          (Mr n r : ℝ) ^ 2 : ℝ) : ℂ) := by
      intro a b
      push_cast
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => ?_
      field_simp
    simp_rw [hpdef] at e
    simp_rw [e]
    simp only [← Complex.ofReal_sum, Complex.ofReal_re]
    simp_rw [← hp]
    unfold wt
    have hz : ∀ z : Bits n, (∑ a : Kr n r, vchar r x a * vchar r z a) ^ 2 / (Mr n r : ℝ) ^ 2 *
        (ip ψ (piOn z *ᵥ ψ)).re = ∑ a : Kr n r, ∑ b : Kr n r, (ip ψ (piOn z *ᵥ ψ)).re *
          (vchar r x a * vchar r z a) * (vchar r x b * vchar r z b) / (Mr n r : ℝ) ^ 2 := by
      intro z
      rw [pow_two (∑ a : Kr n r, vchar r x a * vchar r z a), Finset.sum_mul_sum, Finset.sum_div,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    simp_rw [hz]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact Finset.sum_comm

/-- `Λ_C(z) ≤ C_{0,0} = 1` (first part of the proof of Lemma 41). -/
lemma christoffel_le_one {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] (r : ℕ)
    (P : Matrix (Bits n × E) (Bits n × E) ℂ) (hP : IsProj P) (C : Matrix (Kr n r) (Kr n r) ℂ)
    (hK : KLC r P C) (ψ : Bits n × E → ℂ) (hψ : IsUnitVec ψ) (hψP : P *ᵥ ψ = ψ) (z : Bits n) :
    christoffel C z ≤ 1 := by
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, Matrix.zero_mulVec] at hψP
    unfold IsUnitVec at hψ
    rw [← hψP] at hψ
    simp at hψ
  have hzz : ∀ a : Bits n, (zOn (E := E) a) * zOn a = 1 := by
    intro a
    unfold zOn
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
    have hz : zStr a * zStr a = 1 := by
      unfold zStr
      rw [Matrix.diagonal_mul_diagonal]
      have : (fun z => sgn a z * sgn a z) = fun _ => (1 : ℂ) := by
        funext z; unfold sgn; rw [← pow_add, ← two_mul, pow_mul]; norm_num
      rw [this, Matrix.diagonal_one]
    rw [hz, Matrix.one_kronecker_one]
  have hCdiag : ∀ a : Kr n r, C a a = 1 := by
    intro a
    have h := hK a a
    rw [hzz, Matrix.mul_one, hP.2] at h
    have h2 : (1 - C a a) • P = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
    rcases smul_eq_zero.mp h2 with h3 | h3
    · linear_combination -h3
    · exact absurd h3 hP0
  have h35 := lemma_35 r P hP C hK ψ hψ hψP
  have hpsd : ∀ u : Kr n r → ℝ, 0 ≤ (∑ a, ∑ b, (u a : ℂ) * C a b * (u b : ℂ)).re := by
    intro u
    have h := h35.2.dotProduct_mulVec_nonneg (fun a => (u a : ℂ))
    have e : star (fun a => (u a : ℂ)) ⬝ᵥ (C *ᵥ fun a => (u a : ℂ)) =
        ∑ a, ∑ b, (u a : ℂ) * C a b * (u b : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [e] at h
    exact (Complex.nonneg_iff.mp h).1
  have h0r : weight (fun _ : Fin n => false) ≤ r := by simp [weight]
  set a0 : Kr n r := ⟨fun _ => false, h0r⟩
  unfold christoffel
  have hmem : (1 : ℝ) ∈ {t : ℝ | ∃ u : Kr n r → ℝ, ∑ a, u a * vchar r z a = 1 ∧
      t = (∑ a, ∑ b, (u a : ℂ) * C a b * (u b : ℂ)).re} := by
    refine ⟨fun a => if a = a0 then 1 else 0, ?_, ?_⟩
    · rw [Finset.sum_eq_single a0]
      · simp [vchar, a0, dotB]
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ a0) h
    · rw [Finset.sum_eq_single a0]
      · rw [Finset.sum_eq_single a0]
        · simp [hCdiag]
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ a0) h
      · intro b _ hb
        apply Finset.sum_eq_zero
        intro c _
        simp [hb]
      · intro h; exact absurd (Finset.mem_univ a0) h
  exact csInf_le ⟨0, by rintro t ⟨u, -, rfl⟩; exact hpsd u⟩ hmem

/-- The hybrid argument (Eq. (F42)). -/
lemma hybrid {n : ℕ} {A : Type} [Fintype A] [DecidableEq A] {T : ℕ}
    (Q : PureODProtocol (Bits n × Bits 1) A T) (f : Bits n → Bits 1)
    (ψ0 : Bits n × Bits 1 → ℂ) : ∀ s,
    Real.sqrt (nsq (Q.stateAfter (boolOracleU f) ψ0 s - Q.stateAfter 1 ψ0 s)) ≤
      ∑ s' ∈ Finset.range s, Real.sqrt (nsq ((boolOracleU f ⊗ₖ (1 : Matrix A A ℂ) - 1) *ᵥ
        Q.stateAfter 1 ψ0 s')) := by
  intro s
  induction s with
  | zero =>
    simp only [PureODProtocol.stateAfter, PureODProtocol.isoAfter, sub_self, Finset.range_zero,
      Finset.sum_empty]
    simp [nsq]
  | succ s ih =>
    rw [Finset.sum_range_succ]
    have hG : (boolOracleU f ⊗ₖ (1 : Matrix A A ℂ))ᴴ * (boolOracleU f ⊗ₖ (1 : Matrix A A ℂ)) = 1 := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        oracle_unitary, Matrix.one_mul, Matrix.one_kronecker_one]
    have e : Q.stateAfter (boolOracleU f) ψ0 (s + 1) - Q.stateAfter 1 ψ0 (s + 1) =
        uAt Q.U (s + 1) *ᵥ ((boolOracleU f ⊗ₖ (1 : Matrix A A ℂ)) *ᵥ
          (Q.stateAfter (boolOracleU f) ψ0 s - Q.stateAfter 1 ψ0 s) +
          (boolOracleU f ⊗ₖ (1 : Matrix A A ℂ) - 1) *ᵥ Q.stateAfter 1 ψ0 s) := by
      simp only [PureODProtocol.stateAfter, PureODProtocol.isoAfter]
      rw [Matrix.one_kronecker_one, Matrix.mul_one, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_sub]
      congr 1
      rw [Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.one_mulVec]
      abel
    rw [e, nsq_iso _ (uAt_unitary _ _)]
    calc Real.sqrt (nsq ((boolOracleU f ⊗ₖ (1 : Matrix A A ℂ)) *ᵥ
          (Q.stateAfter (boolOracleU f) ψ0 s - Q.stateAfter 1 ψ0 s) +
          (boolOracleU f ⊗ₖ (1 : Matrix A A ℂ) - 1) *ᵥ Q.stateAfter 1 ψ0 s))
        ≤ Real.sqrt (nsq ((boolOracleU f ⊗ₖ (1 : Matrix A A ℂ)) *ᵥ
          (Q.stateAfter (boolOracleU f) ψ0 s - Q.stateAfter 1 ψ0 s))) +
          Real.sqrt (nsq ((boolOracleU f ⊗ₖ (1 : Matrix A A ℂ) - 1) *ᵥ Q.stateAfter 1 ψ0 s)) :=
        sqrt_nsq_add _ _
      _ = Real.sqrt (nsq (Q.stateAfter (boolOracleU f) ψ0 s - Q.stateAfter 1 ψ0 s)) +
          Real.sqrt (nsq ((boolOracleU f ⊗ₖ (1 : Matrix A A ℂ) - 1) *ᵥ Q.stateAfter 1 ψ0 s)) := by
        rw [nsq_iso _ hG]
      _ ≤ _ := by linarith [ih]

/-- `∑_x ‖(O_{f_x} − I)φ‖² ≤ 4‖φ‖²` (Eq. (F43)). -/
lemma defect {n : ℕ} {A : Type} [Fintype A] [DecidableEq A]
    (φ : (Bits n × Bits 1) × A → ℂ) :
    ∑ x : Bits n, nsq ((boolOracleU (groverFun x) ⊗ₖ (1 : Matrix A A ℂ) - 1) *ᵥ φ) ≤ 4 * nsq φ := by
  have hdiag : ∀ x : Bits n, (boolOracleU (groverFun x) ⊗ₖ (1 : Matrix A A ℂ) - 1) =
      diagonal (fun p : (Bits n × Bits 1) × A => sgn (groverFun x p.1.1) p.1.2 - 1) := by
    intro x
    unfold boolOracleU
    rw [← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal, ← Matrix.diagonal_one,
      Matrix.diagonal_sub]
    congr 1
    funext p
    simp
  have hterm : ∀ (x : Bits n) (p : (Bits n × Bits 1) × A),
      ‖sgn (groverFun x p.1.1) p.1.2 - 1‖ ^ 2 ≤ if p.1.1 = x then 4 else 0 := by
    intro x p
    by_cases h : p.1.1 = x
    · rw [if_pos h]
      have h1 : ‖sgn (groverFun x p.1.1) p.1.2 - 1‖ ≤ 2 := by
        calc ‖sgn (groverFun x p.1.1) p.1.2 - 1‖ ≤ ‖sgn (groverFun x p.1.1) p.1.2‖ + ‖(1 : ℂ)‖ :=
              norm_sub_le _ _
          _ = 2 := by
              unfold sgn; rw [norm_pow, norm_neg, norm_one, one_pow]; norm_num
      nlinarith [norm_nonneg (sgn (groverFun x p.1.1) p.1.2 - 1)]
    · rw [if_neg h]
      have : sgn (groverFun x p.1.1) p.1.2 = 1 := by
        unfold sgn dotB groverFun
        simp [h]
      rw [this, sub_self, norm_zero]; norm_num
  calc ∑ x : Bits n, nsq ((boolOracleU (groverFun x) ⊗ₖ (1 : Matrix A A ℂ) - 1) *ᵥ φ)
      = ∑ x : Bits n, ∑ p, ‖sgn (groverFun x p.1.1) p.1.2 - 1‖ ^ 2 * ‖φ p‖ ^ 2 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hdiag]
        unfold nsq
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Matrix.mulVec_diagonal, norm_mul, mul_pow]
    _ ≤ ∑ x : Bits n, ∑ p, (if p.1.1 = x then 4 else 0) * ‖φ p‖ ^ 2 := by
        apply Finset.sum_le_sum; intro x _
        apply Finset.sum_le_sum; intro p _
        exact mul_le_mul_of_nonneg_right (hterm x p) (by positivity)
    _ = ∑ p, 4 * ‖φ p‖ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp_rw [ite_mul, zero_mul]
        rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    _ = 4 * nsq φ := by rw [nsq, Finset.mul_sum]

end L41

/-- **Lemma 41** (Slow growth of `D_t`; arXiv:2609.31596v1, Lemma 41, p. 85). For any `1 ≤ t ≤ T_OD`,
`D_t ≤ min{N, (√(N/M_r) + 2(t − 1))²}` (F32).
Same setting and indexing as Lemma 40 (`t − 1` of the paper is `t` here). -/
theorem solution {n T : ℕ} {A : Type} [Fintype A] [DecidableEq A]
    (Q : PureODProtocol (Bits n × Bits 1) A T) (r : ℕ)
    (C : ℕ → (Bits n → Bits 1) → Matrix (Kr n r) (Kr n r) ℂ)
    (hKLC : ∀ t < T, ∀ x : Bits n, KLC r (Q.preProj (groverFun x) t) (C t (groverFun x)))
    (t : ℕ) (ht : t < T) :
    ∑ x : Bits n, christoffel (C t (groverFun x)) x ≤
      min ((2 : ℝ) ^ n) ((Real.sqrt ((2 : ℝ) ^ n / Mr n r) + 2 * t) ^ 2) := by
  classical
  set N : ℝ := (2 : ℝ) ^ n with hN
  set M : ℝ := (Mr n r : ℝ) with hMdef
  have hM0 : 0 < M := L41.Mr_pos n r
  set ψ0 : Bits n × Bits 1 → ℂ := pairInput (zeroB n) with hψ0
  have hψ0u : IsUnitVec ψ0 := L41.unit_pairInput _
  set e := regroup n 1 A with he
  have hiso : ∀ (G : Matrix (Bits n × Bits 1) (Bits n × Bits 1) ℂ), Gᴴ * G = 1 → ∀ s,
      (Q.isoAfter G s)ᴴ * Q.isoAfter G s = 1 := fun G hG s => L41.iso_isometry Q G hG s
  have hisoF : ∀ f : Bits n → Bits 1,
      (Q.isoAfter (boolOracleU f) t)ᴴ * Q.isoAfter (boolOracleU f) t = 1 :=
    fun f => hiso _ (L41.oracle_unitary f) t
  have hP : ∀ f : Bits n → Bits 1, IsProj (Q.preProj f t) := fun f =>
    L41.proj_reindex _ _ (L41.proj_iso _ (hisoF f))
  have hunit : ∀ f : Bits n → Bits 1,
      IsUnitVec (Q.stateAfter (boolOracleU f) ψ0 t ∘ e.symm) := fun f =>
    L41.unit_reindex e _ (L41.unit_of_iso _ (hisoF f) _ hψ0u)
  have hrange : ∀ f : Bits n → Bits 1,
      Q.preProj f t *ᵥ (Q.stateAfter (boolOracleU f) ψ0 t ∘ e.symm) =
        Q.stateAfter (boolOracleU f) ψ0 t ∘ e.symm := by
    intro f
    unfold PureODProtocol.preProj PureODProtocol.preQueryProj
    rw [← he, L41.reindex_mulVec]
    congr 1
    unfold PureODProtocol.stateAfter
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hisoF, Matrix.mul_one]
  set D : ℝ := ∑ x : Bits n, christoffel (C t (groverFun x)) x with hD
  -- first bound: `D ≤ N`
  have hDN : D ≤ N := by
    calc D ≤ ∑ x : Bits n, (1 : ℝ) := Finset.sum_le_sum fun x _ =>
          L41.christoffel_le_one r _ (hP _) _ (hKLC t ht x) _ (hunit _) (hrange _) x
      _ = N := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hN]; simp
  -- second bound via the hybrid argument
  set φ : Bits n → (Bits n × Bits 1) × A → ℂ := fun x =>
    Q.stateAfter (boolOracleU (groverFun x)) ψ0 t with hφ
  set φI : ℕ → (Bits n × Bits 1) × A → ℂ := fun s => Q.stateAfter 1 ψ0 s with hφI
  have hφI1 : ∀ s, L41.nsq (φI s) = 1 := by
    intro s
    simp only [hφI, PureODProtocol.stateAfter]
    rw [L41.nsq_iso _ (hiso 1 (by simp) s)]
    exact hψ0u
  have hΛ : ∀ x : Bits n, christoffel (C t (groverFun x)) x ≤
      ∑ p : (Bits n × Bits 1) × A, L41.wt r x p.1.1 * ‖φ x p‖ ^ 2 := by
    intro x
    have h := L41.christoffel_le_wt r _ (hP _) _ (hKLC t ht x) _ (hunit _) (hrange _) x
    refine h.trans (le_of_eq ?_)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    rfl
  have hD1 : D ≤ ∑ q : Bits n × ((Bits n × Bits 1) × A),
      L41.wt r q.1 q.2.1.1 * ‖φI t q.2 + (φ q.1 - φI t) q.2‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun x _ => (hΛ x).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun p _ => ?_
    simp
  have hmink := L41.mink (fun q : Bits n × ((Bits n × Bits 1) × A) => L41.wt r q.1 q.2.1.1)
    (fun q => L41.wt_nonneg r _ _) (fun q => φI t q.2) (fun q => (φ q.1 - φI t) q.2)
  have hA : ∑ q : Bits n × ((Bits n × Bits 1) × A), L41.wt r q.1 q.2.1.1 * ‖φI t q.2‖ ^ 2 = N / M := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [← Finset.sum_mul, L41.wt_sum]
    rw [← Finset.mul_sum]
    have := hφI1 t
    unfold L41.nsq at this
    rw [this, mul_one]
  have hB : ∑ q : Bits n × ((Bits n × Bits 1) × A), L41.wt r q.1 q.2.1.1 * ‖(φ q.1 - φI t) q.2‖ ^ 2 ≤
      4 * (t : ℝ) ^ 2 := by
    have h1 : ∑ q : Bits n × ((Bits n × Bits 1) × A), L41.wt r q.1 q.2.1.1 * ‖(φ q.1 - φI t) q.2‖ ^ 2 ≤
        ∑ x : Bits n, L41.nsq (φ x - φI t) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun x _ => ?_
      unfold L41.nsq
      refine Finset.sum_le_sum fun p _ => ?_
      have := L41.wt_le_one r x p.1.1
      have h0 : 0 ≤ ‖(φ x - φI t) p‖ ^ 2 := by positivity
      nlinarith
    have h2 : ∀ x : Bits n, L41.nsq (φ x - φI t) ≤ (t : ℝ) * ∑ s ∈ Finset.range t,
        L41.nsq ((boolOracleU (groverFun x) ⊗ₖ (1 : Matrix A A ℂ) - 1) *ᵥ φI s) := by
      intro x
      have hy := L41.hybrid Q (groverFun x) ψ0 t
      have hsq : L41.nsq (φ x - φI t) ≤ (∑ s ∈ Finset.range t, Real.sqrt (L41.nsq
          ((boolOracleU (groverFun x) ⊗ₖ (1 : Matrix A A ℂ) - 1) *ᵥ φI s))) ^ 2 := by
        have h0 := Real.sqrt_nonneg (L41.nsq (φ x - φI t))
        have := pow_le_pow_left₀ h0 hy 2
        rwa [Real.sq_sqrt (L41.nsq_nonneg _)] at this
      have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range t) (f := fun s => Real.sqrt (L41.nsq
          ((boolOracleU (groverFun x) ⊗ₖ (1 : Matrix A A ℂ) - 1) *ᵥ φI s)))
      simp only [Finset.card_range, Real.sq_sqrt (L41.nsq_nonneg _)] at hcs
      linarith
    have h3 : ∑ x : Bits n, (t : ℝ) * ∑ s ∈ Finset.range t,
        L41.nsq ((boolOracleU (groverFun x) ⊗ₖ (1 : Matrix A A ℂ) - 1) *ᵥ φI s) ≤
        4 * (t : ℝ) ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      have : ∑ s ∈ Finset.range t, ∑ x : Bits n,
          L41.nsq ((boolOracleU (groverFun x) ⊗ₖ (1 : Matrix A A ℂ) - 1) *ᵥ φI s) ≤
          ∑ s ∈ Finset.range t, (4 : ℝ) := by
        refine Finset.sum_le_sum fun s _ => ?_
        have := L41.defect (A := A) (φI s)
        rw [hφI1 s, mul_one] at this
        exact this
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
      have ht0 : (0 : ℝ) ≤ t := by positivity
      nlinarith
    calc _ ≤ ∑ x : Bits n, L41.nsq (φ x - φI t) := h1
      _ ≤ ∑ x : Bits n, (t : ℝ) * ∑ s ∈ Finset.range t,
          L41.nsq ((boolOracleU (groverFun x) ⊗ₖ (1 : Matrix A A ℂ) - 1) *ᵥ φI s) :=
          Finset.sum_le_sum fun x _ => h2 x
      _ ≤ 4 * (t : ℝ) ^ 2 := h3
  have hD0 : 0 ≤ D := by
    refine Finset.sum_nonneg fun x _ => ?_
    exact L41.christoffel_nonneg r _ (hP _) _ (hKLC t ht x) _ (hunit _) (hrange _) x
  have hsqD : Real.sqrt D ≤ Real.sqrt (N / M) + 2 * t := by
    calc Real.sqrt D ≤ Real.sqrt (∑ q : Bits n × ((Bits n × Bits 1) × A),
          L41.wt r q.1 q.2.1.1 * ‖φI t q.2 + (φ q.1 - φI t) q.2‖ ^ 2) := Real.sqrt_le_sqrt hD1
      _ ≤ _ := hmink
      _ ≤ Real.sqrt (N / M) + Real.sqrt (4 * (t : ℝ) ^ 2) := by
          rw [hA]
          linarith [Real.sqrt_le_sqrt hB]
      _ = Real.sqrt (N / M) + 2 * t := by
          congr 1
          rw [show (4 : ℝ) * (t : ℝ) ^ 2 = (2 * t) ^ 2 by ring]
          exact Real.sqrt_sq (by positivity)
  have hD2 : D ≤ (Real.sqrt (N / M) + 2 * t) ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg D) hsqD 2
    rwa [Real.sq_sqrt hD0] at h
  exact le_min hDN hD2

