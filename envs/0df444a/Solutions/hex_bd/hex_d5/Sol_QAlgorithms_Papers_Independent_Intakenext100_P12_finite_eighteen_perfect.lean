-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P12.finite_eighteen_perfect
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T12:36:42.32977+00:00
-- url     : https://prove2.me/submissions/90b0d308-4df8-4aa8-92f8-8ccd7269f8ee

import Definitions.hex_98.hex_19.Def_QAlgorithms_Papers_Independent_Intakenext100_P12
noncomputable section

open scoped BigOperators

open MeasureTheory Matrix ComplexConjugate

open QAlgorithms.Papers.Independent.Dependency50.P10 (Phase sigma)

open QAlgorithms
open QAlgorithms.Papers.Independent.Intakenext100.P12

namespace GKPRecovery

variable {I J S : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype S] [DecidableEq S]

omit [DecidableEq I] in
theorem pure_trace (x : EuclideanSpace ℂ I) :
    (pureDensity x).trace = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => by
    change x i * conj (x i) = ((‖x i‖ ^ 2 : ℝ) : ℂ)
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

omit [DecidableEq S] in
theorem recover (C : Submodule ℂ (EuclideanSpace ℂ I))
    (D : Set (Matrix I I ℂ)) (K : S → Matrix I I ℂ) (hK : IsKrausFamily K)
    (h : ∀ E ∈ D, ∀ x ∈ C, ∀ s, ∃ c : ℂ, K s *ᵥ E *ᵥ x.ofLp = c • x.ofLp) :
    Corrects C (Submodule.span ℂ D : Set _) := by
  classical
  refine ⟨krausApply K, ?_, ?_⟩
  · let e := (Fintype.equivFin S).symm
    refine ⟨_, K ∘ e, ?_, fun ρ => ?_⟩
    · unfold IsKrausFamily at *
      exact (e.sum_comp fun i => (K i)ᴴ * K i).trans hK
    · exact (e.sum_comp fun i => K i * ρ * (K i)ᴴ).symm
  intro E hE x hx hx1
  have hprop (s : S) : ∃ c : ℂ, K s *ᵥ E *ᵥ x.ofLp = c • x.ofLp := by
    change E ∈ Submodule.span ℂ D at hE
    induction hE using Submodule.span_induction with
    | mem A ha => exact h A ha x hx s
    | zero => exact ⟨0, by simp⟩
    | add A B _ _ ia ib =>
      obtain ⟨a, ha⟩ := ia
      obtain ⟨b, hb⟩ := ib
      exact ⟨a+b, by rw [add_mulVec, mulVec_add, ha, hb, add_smul]⟩
    | smul a A _ ia =>
      obtain ⟨b, hb⟩ := ia
      exact ⟨a*b, by rw [smul_mulVec, mulVec_smul, hb, mul_smul]⟩
  choose c hc using hprop
  let y := act E x
  have hp (s : S) : K s * pureDensity y * (K s)ᴴ =
      (c s * conj (c s)) • pureDensity x := by
    change K s * vecMulVec y.ofLp (star y.ofLp) * (K s)ᴴ = _
    have hs : K s *ᵥ y.ofLp = c s • x.ofLp := hc s
    rw [mul_vecMulVec, vecMulVec_mul, vecMul_conjTranspose, star_star, hs]
    ext i j
    change (c s * x i) * conj (c s * x j) = (c s * conj (c s)) * (x i * conj (x j))
    rw [map_mul]
    ring
  have hout : krausApply K (pureDensity y) =
      (∑ s, c s * conj (c s)) • pureDensity x := by
    unfold krausApply
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => hp i
  have ht : (krausApply K (pureDensity y)).trace = (pureDensity y).trace := by
    unfold krausApply
    rw [trace_sum]
    simp_rw [trace_mul_cycle _ (pureDensity y) _, ← Matrix.trace_sum, ← Matrix.sum_mul]
    unfold IsKrausFamily at hK
    rw [hK, Matrix.one_mul]
  rw [hout, trace_smul, pure_trace, pure_trace, hx1, one_pow, Complex.ofReal_one,
      smul_eq_mul, mul_one] at ht
  rw [ht] at hout
  exact hout

/-- Recovery for pairwise orthogonal errors. The unused syndrome space gets
its own Kraus operator, so no equality in the dimension bound is needed. -/
theorem orthogonal (V : Matrix I J ℂ) (hV : Vᴴ * V = 1)
    (F : S → Matrix I I ℂ)
    (hF : ∀ s t, (F s * V)ᴴ * (F t * V) = if s = t then 1 else 0) :
    Corrects (Submodule.span ℂ (Set.range fun j => WithLp.toLp 2 (V.col j)))
      (Submodule.span ℂ (Set.range F) : Set _) := by
  let W := fun s => F s * V
  let P := ∑ s, W s * (W s)ᴴ
  have hW (s t : S) : (W s)ᴴ * W t = if s = t then 1 else 0 := hF s t
  have hP (t : S) : P * W t = W t := by
    unfold P
    rw [Matrix.sum_mul, Finset.sum_eq_single t]
    · rw [Matrix.mul_assoc, hW, if_pos rfl, Matrix.mul_one]
    · intro s _ hst
      rw [Matrix.mul_assoc, hW, if_neg hst, Matrix.mul_zero]
    · simp
  have hPP : P * P = P := by
    calc
      _ = ∑ s, P * (W s * (W s)ᴴ) := Matrix.mul_sum _ _ _
      _ = P := Finset.sum_congr rfl fun s _ => by rw [← Matrix.mul_assoc, hP]
  have hself : Pᴴ = P := by
    simp [P, Matrix.conjTranspose_sum]
  let K : Option S → Matrix I I ℂ
    | none => 1 - P
    | some s => V * (W s)ᴴ
  have hK : IsKrausFamily K := by
    have hsingle (s : S) : (K (some s))ᴴ * K (some s) = W s * (W s)ᴴ := by
      change (V * (W s)ᴴ)ᴴ * (V * (W s)ᴴ) = _
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul]
    unfold IsKrausFamily
    rw [Fintype.sum_option]
    simp_rw [hsingle]
    change (1 - P)ᴴ * (1 - P) + P = 1
    rw [Matrix.conjTranspose_sub, hself, Matrix.conjTranspose_one, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPP, sub_self, sub_zero, sub_add_cancel]
  apply recover _ _ K hK
  rintro _ ⟨t, rfl⟩ x hx o
  have hre : ∃ v : J → ℂ, x.ofLp = V *ᵥ v := by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      exact ⟨Pi.single j 1, (Matrix.mulVec_single_one V j).symm⟩
    | zero => exact ⟨0, by simp⟩
    | add A B _ _ ia ib =>
      obtain ⟨a, ha⟩ := ia
      obtain ⟨b, hb⟩ := ib
      exact ⟨a+b, by rw [WithLp.ofLp_add, ha, hb, Matrix.mulVec_add]⟩
    | smul a A _ ia =>
      obtain ⟨b, hb⟩ := ia
      exact ⟨a • b, by rw [WithLp.ofLp_smul, hb, Matrix.mulVec_smul]⟩
  obtain ⟨v, hv⟩ := hre
  rw [hv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  change ∃ c : ℂ, (K o * W t) *ᵥ v = c • (V *ᵥ v)
  cases o with
  | none =>
    use 0
    change ((1 - P) * W t) *ᵥ v = _
    rw [Matrix.sub_mul, Matrix.one_mul, hP, sub_self, zero_mulVec, zero_smul]
  | some s =>
    use if s = t then 1 else 0
    change ((V * (W s)ᴴ) * W t) *ᵥ v = _
    rw [Matrix.mul_assoc, hW]
    split <;> simp

/-- Orthogonality is needed only on the displayed comb basis. -/
def BasisKL (d r₁ r₂ n : ℕ) [NeZero d] : Prop :=
  ∀ a b a' b' : ℤ, finiteWindow r₁ r₂ a b → finiteWindow r₁ r₂ a' b' →
  ∀ j k : Fin n, finiteInner (finiteError d a b (finiteWord d r₁ r₂ n j))
    (finiteError d a' b' (finiteWord d r₁ r₂ n k)) =
      if (a,b) = (a',b') then (if j = k then 1 else 0) else 0

variable {d r₁ r₂ n : ℕ} [NeZero d]

theorem mat_word (a b : ℤ) (j : Fin n) (x : ZMod d) :
    let V : Matrix (ZMod d) (Fin n) ℂ := Matrix.of fun i l => finiteWord d r₁ r₂ n l i
    (finiteErrorMatrix d a b * V) x j =
      finiteError d a b (finiteWord d r₁ r₂ n j) x := by
  dsimp only
  rw [Matrix.mul_apply, Finset.sum_eq_single (x - a)]
  · simp [finiteErrorMatrix, finiteError]
  · intro i _ hi
    have h : x ≠ i + a := fun he => hi (eq_sub_iff_add_eq.mpr he.symm)
    simp [finiteErrorMatrix, h]
  · simp

theorem corrects_of_basis (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (h : BasisKL d r₁ r₂ n) :
    Corrects (finiteCodeSpace d r₁ r₂ n) (finiteErrorSpace d r₁ r₂ : Set _) := by
  classical
  let T := {p : ℤ × ℤ | finiteWindow r₁ r₂ p.1 p.2}
  have ht : T.Finite := by
    apply (Set.finite_Icc ((-(r₁ : ℤ), -(r₂ : ℤ)) : ℤ × ℤ) ((r₁ : ℤ), (r₂ : ℤ))).subset
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    change |(a : ℝ)| < (r₁ : ℝ)/2 at ha
    change |(b : ℝ)| < (r₂ : ℝ)/2 at hb
    rw [abs_lt] at ha hb
    change (-(r₁ : ℤ) ≤ a ∧ -(r₂ : ℤ) ≤ b) ∧ (a ≤ (r₁ : ℤ) ∧ b ≤ (r₂ : ℤ))
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · exact_mod_cast (show -(r₁ : ℝ) ≤ a by linarith)
    · exact_mod_cast (show -(r₂ : ℝ) ≤ b by linarith)
    · exact_mod_cast (show (a : ℝ) ≤ r₁ by linarith)
    · exact_mod_cast (show (b : ℝ) ≤ r₂ by linarith)
  let : Fintype T := ht.fintype
  let F := fun p : T => finiteErrorMatrix d p.val.1 p.val.2
  let V : Matrix (ZMod d) (Fin n) ℂ := Matrix.of fun i l => finiteWord d r₁ r₂ n l i
  have hF (s t : T) : (F s * V)ᴴ * (F t * V) = if s = t then 1 else 0 := by
    ext j k
    rw [Matrix.mul_apply]
    simp only [F, V, Matrix.conjTranspose_apply, mat_word, ← starRingEnd_apply]
    have hh := h _ _ _ _ s.property t.property j k
    unfold finiteInner at hh
    rw [hh]
    by_cases he : s = t
    · subst t
      simp [Matrix.one_apply]
    · have hne : (s.val.1,s.val.2) ≠ (t.val.1,t.val.2) := fun ht => he (Subtype.ext ht)
      rw [if_neg hne, if_neg he, Matrix.zero_apply]
  let z : T := ⟨(0,0), by
    change finiteWindow r₁ r₂ 0 0
    simp only [finiteWindow, Int.cast_zero, abs_zero]
    constructor <;> positivity⟩
  have hz : F z = 1 := by
    ext i j
    simp [F, z, finiteErrorMatrix, Matrix.one_apply, cisPhase]
  have hV := hF z z
  rw [hz, Matrix.one_mul, if_pos rfl] at hV
  have hD : finiteErrorSpace d r₁ r₂ = Submodule.span ℂ (Set.range F) := by
    unfold finiteErrorSpace
    congr 1
    ext A
    constructor
    · rintro ⟨a,b,hw,rfl⟩
      exact ⟨⟨(a,b),hw⟩,rfl⟩
    · rintro ⟨p,rfl⟩
      exact ⟨_,_,p.property,rfl⟩
  rw [hD]
  exact orthogonal V hV F hF

theorem coherent_of_basis (h : BasisKL d r₁ r₂ n)
    (a b a' b' : ℤ) (hw : finiteWindow r₁ r₂ a b) (hw' : finiteWindow r₁ r₂ a' b')
    (c c' : Fin n → ℂ) :
    finiteInner (finiteError d a b (finiteEncode d r₁ r₂ n c))
      (finiteError d a' b' (finiteEncode d r₁ r₂ n c')) =
        if (a,b) = (a',b') then finiteInner c c' else 0 := by
  have lin (a b : ℤ) (c : Fin n → ℂ) (x : ZMod d) :
      finiteError d a b (finiteEncode d r₁ r₂ n c) x =
        ∑ i, c i * finiteError d a b (finiteWord d r₁ r₂ n i) x := by
    simp only [finiteError, finiteEncode, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  let g := fun (i j : Fin n) (x : ZMod d) =>
      conj (finiteError d a b (finiteWord d r₁ r₂ n i) x) *
      finiteError d a' b' (finiteWord d r₁ r₂ n j) x
  calc
    _ = ∑ x, ∑ i, ∑ j, (conj (c i) * c' j) * g i j x := by
      unfold finiteInner
      simp only [lin, map_sum, Finset.sum_mul, Finset.mul_sum, map_mul, g]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i, ∑ j, (conj (c i) * c' j) *
        (if (a,b) = (a',b') then (if i = j then 1 else 0) else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum, ← h a b a' b' hw hw' i j]
      rfl
    _ = _ := by
      by_cases he : (a,b) = (a',b') <;> simp [he, finiteInner]

theorem inner_of_basis (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (h : BasisKL d r₁ r₂ n)
    (c c' : Fin n → ℂ) :
    finiteInner (finiteEncode d r₁ r₂ n c) (finiteEncode d r₁ r₂ n c') =
      finiteInner c c' := by
  have hz : finiteWindow r₁ r₂ 0 0 := by
    simp only [finiteWindow, Int.cast_zero, abs_zero]
    constructor <;> positivity
  have hid (v : ZMod d → ℂ) : finiteError d 0 0 v = v := by
    funext i
    simp [finiteError, cisPhase]
  simpa [hid] using coherent_of_basis h 0 0 0 0 hz hz c c'

theorem eighteen (general : FiniteCodeConclusion 18 3 3 2) :
    (∀ j : ZMod 18, finiteWord 18 3 3 2 0 j =
      (Real.sqrt 3 : ℂ)⁻¹ * (if j = 0 ∨ j = 6 ∨ j = 12 then 1 else 0)) ∧
    (∀ j : ZMod 18, finiteWord 18 3 3 2 1 j =
      (Real.sqrt 3 : ℂ)⁻¹ * (if j = 3 ∨ j = 9 ∨ j = 15 then 1 else 0)) ∧
    FiniteCodeConclusion 18 3 3 2 := by
  have hl (j : ZMod 18) :
      (∑ k : Fin 3, if j = ((3 * ((0 : Fin 2).val + 2 * k.val) : ℕ) : ZMod 18) then 1 else 0 : ℕ) =
      if j = 0 ∨ j = 6 ∨ j = 12 then 1 else 0 := by
    revert j
    decide
  have hr (j : ZMod 18) :
      (∑ k : Fin 3, if j = ((3 * ((1 : Fin 2).val + 2 * k.val) : ℕ) : ZMod 18) then 1 else 0 : ℕ) =
      if j = 3 ∨ j = 9 ∨ j = 15 then 1 else 0 := by
    revert j
    decide
  refine ⟨?_, ?_, general⟩ <;> intro j <;>
    simp only [finiteWord, Nat.cast_ofNat] <;> congr 1
  · simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using
      congrArg (Nat.cast : ℕ → ℂ) (hl j)
  · simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using
      congrArg (Nat.cast : ℕ → ℂ) (hr j)

/-- One difference estimate treats the half-open transversal and the strict
correction window uniformly, without rounding either endpoint. -/
def Separated (d r₁ r₂ n : ℕ) [NeZero d] : Prop :=
  ∀ a b a' b' : ℤ, |a-a'| < (r₁ : ℤ) → |b-b'| < (r₂ : ℤ) →
  ∀ j k : Fin n, finiteInner (finiteError d a b (finiteWord d r₁ r₂ n j))
    (finiteError d a' b' (finiteWord d r₁ r₂ n k)) =
      if (a,b) = (a',b') then (if j = k then 1 else 0) else 0

theorem basis_of_sep (h : Separated d r₁ r₂ n) : BasisKL d r₁ r₂ n := by
  rintro a b a' b' ⟨ha,hb⟩ ⟨ha',hb'⟩
  apply h
  · rw [abs_lt] at ha ha'
    exact_mod_cast (show |(a : ℝ) - a'| < (r₁ : ℝ) from abs_lt.mpr ⟨by linarith,by linarith⟩)
  · rw [abs_lt] at hb hb'
    exact_mod_cast (show |(b : ℝ) - b'| < (r₂ : ℝ) from abs_lt.mpr ⟨by linarith,by linarith⟩)

theorem syndrome_of_sep (h : Separated d r₁ r₂ n) (e f : (Fin r₁ × Fin r₂) × Fin n) :
    finiteInner (finiteSyndrome d r₁ r₂ n e) (finiteSyndrome d r₁ r₂ n f) =
      if e = f then 1 else 0 := by
  rcases e with ⟨⟨a,b⟩,j⟩
  rcases f with ⟨⟨a',b'⟩,k⟩
  unfold finiteSyndrome
  rw [h _ _ _ _ (by dsimp; rw [abs_lt]; omega) (by dsimp; rw [abs_lt]; omega)]
  simp [Fin.val_inj, ite_and]

theorem spans_of_sep (hd : d = r₁ * r₂ * n) (h : Separated d r₁ r₂ n) :
    Submodule.span ℂ (Set.range (finiteSyndrome d r₁ r₂ n)) = ⊤ := by
  let U : Matrix (ZMod d) ((Fin r₁ × Fin r₂) × Fin n) ℂ :=
    Matrix.of fun i s => finiteSyndrome d r₁ r₂ n s i
  have hU : Uᴴ * U = 1 := by
    ext e f
    rw [Matrix.one_apply]
    exact syndrome_of_sep h e f
  let e : ((Fin r₁ × Fin r₂) × Fin n) ≃ ZMod d :=
    Fintype.equivOfCardEq (by simp [Fintype.card_prod, ZMod.card, hd])
  have hu : U * Uᴴ = 1 := (Matrix.mul_eq_one_comm_of_equiv e).mp hU
  refine eq_top_iff.mpr fun v _ => ?_
  have hv : ∑ s, (Uᴴ *ᵥ v) s • finiteSyndrome d r₁ r₂ n s = v := by
    calc
      _ = U *ᵥ (Uᴴ *ᵥ v) := by
        ext i
        rw [Finset.sum_apply]
        exact Finset.sum_congr rfl fun s _ => mul_comm _ _
      _ = v := by rw [mulVec_mulVec, hu, one_mulVec]
  rw [← hv]
  exact Submodule.sum_mem _ fun s _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self s))

theorem assemble (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hd : d = r₁ * r₂ * n)
    (h : Separated d r₁ r₂ n)
    (ha : (∀ psi : ZMod d → ℂ,
    (finiteError d (r₁ * n) 0 psi = psi ∧ finiteError d 0 (r₂ * n) psi = psi) ↔
      ∃ c : Fin n → ℂ, finiteEncode d r₁ r₂ n c = psi))
    (hl : (∀ j : Fin n,
    finiteError d r₁ 0 (finiteWord d r₁ r₂ n j) =
      finiteWord d r₁ r₂ n (⟨(j.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩) ∧
    finiteError d 0 r₂ (finiteWord d r₁ r₂ n j) =
      fun x => cisPhase (2 * Real.pi * j.val / n) * finiteWord d r₁ r₂ n j x)) :
    FiniteCodeConclusion d r₁ r₂ n := by
  have hg : (∀ j : Fin n,
    finiteError d (r₁ * n) 0 (finiteWord d r₁ r₂ n j) = finiteWord d r₁ r₂ n j ∧
    finiteError d 0 (r₂ * n) (finiteWord d r₁ r₂ n j) = finiteWord d r₁ r₂ n j) := by
    intro j
    apply (ha _).mpr
    refine ⟨Pi.single j 1, ?_⟩
    funext x
    simp [finiteEncode, Pi.single_apply]
  have hb := basis_of_sep h
  exact ⟨ha, inner_of_basis hr₁ hr₂ hb, corrects_of_basis hr₁ hr₂ hb, hg, hl,
    syndrome_of_sep h, spans_of_sep hd h, coherent_of_basis hb⟩


def point (r : ℕ) (j : Fin n) (k : Fin r₂) := r * (j.val + n * k.val)

omit [NeZero d] in
theorem point_lt (hr : 0 < r₁) (hd : d = r₁ * r₂ * n) (j : Fin n) (k : Fin r₂) :
    point r₁ j k < d := by
  rw [hd, Nat.mul_assoc, Nat.mul_comm r₂]
  apply Nat.mul_lt_mul_of_pos_left _ hr
  have h := Nat.mul_le_mul_left n k.isLt
  rw [Nat.mul_succ] at h
  omega

omit [NeZero d] in
theorem no_collision (hr : 0 < r₁) (hd : d = r₁ * r₂ * n)
    (j l : Fin n) (k t : Fin r₂) (a a' : ℤ) (ha : |a-a'| < (r₁ : ℤ))
    (he : (point r₁ j k : ZMod d) + a = (point r₁ l t : ZMod d) + a') :
    a = a' ∧ j = l ∧ k = t := by
  have hrdiv : r₁ ∣ d := ⟨r₂*n, by rw [hd, Nat.mul_assoc]⟩
  have ha0 := congrArg (ZMod.castHom hrdiv (ZMod r₁)) he
  simp only [map_add, map_natCast, map_intCast] at ha0
  simp only [point, Nat.cast_mul,
    ZMod.natCast_self, zero_mul, zero_add] at ha0
  have hh : ((a-a' : ℤ) : ZMod r₁) = 0 := by rw [Int.cast_sub, ha0, sub_self]
  have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh
  have haa : a = a' := by
    by_contra hne
    exact (not_lt.mpr (Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hne))
      (by rcases abs_choice (a-a') with e | e <;> rw [e] <;> first | exact hdiv | exact dvd_neg.mpr hdiv))) ha
  subst a'
  have hv := congrArg ZMod.val (add_right_cancel he)
  rw [ZMod.val_natCast_of_lt (point_lt hr hd j k),
      ZMod.val_natCast_of_lt (point_lt hr hd l t)] at hv
  have hsum := Nat.eq_of_mul_eq_mul_left hr hv
  have hj := congrArg (fun x => x % n) hsum
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt l.isLt] at hj
  have hjl : j = l := Fin.ext hj
  subst l
  exact ⟨rfl,rfl,Fin.ext (Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt j.isLt)
    (Nat.add_left_cancel hsum))⟩

/-- Evaluate the inner product against a shifted comb by sampling only its
support. This identity also applies to vectors outside the code. -/
theorem sample (hr : 0 < r₁) (hd : d = r₁ * r₂ * n) (j : Fin n) (a b : ℤ)
    (g : ZMod d → ℂ) :
    finiteInner (finiteError d a b (finiteWord d r₁ r₂ n j)) g =
      ∑ k : Fin r₂, conj (cisPhase (2 * Real.pi * b * point r₁ j k / d) *
        (Real.sqrt r₂ : ℂ)⁻¹) * g ((point r₁ j k : ZMod d) + a) := by
  unfold finiteInner finiteError finiteWord
  simp only [Finset.mul_sum, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single ((point r₁ j k : ZMod d) + a)]
  · rw [add_sub_cancel_right, ZMod.val_natCast_of_lt (point_lt hr hd j k)]
    simp [point]
  · intro x _ hx
    have hn : x - a ≠ (point r₁ j k : ZMod d) := fun he => hx (sub_eq_iff_eq_add.mp he)
    unfold point at hn
    rw [if_neg hn]
    simp
  · simp

theorem at_tooth (hr : 0 < r₁) (hd : d = r₁ * r₂ * n)
    (j l : Fin n) (k : Fin r₂) (a a' b' : ℤ) (ha : |a-a'| < (r₁ : ℤ)) :
    finiteError d a' b' (finiteWord d r₁ r₂ n l) ((point r₁ j k : ZMod d) + a) =
      if a = a' ∧ j = l then
        cisPhase (2 * Real.pi * b' * point r₁ j k / d) * (Real.sqrt r₂ : ℂ)⁻¹ else 0 := by
  unfold finiteError finiteWord
  have he (t : Fin r₂) (h : (point r₁ j k : ZMod d) + a - a' = (point r₁ l t : ZMod d)) :=
    no_collision hr hd j l k t a a' ha (sub_eq_iff_eq_add.mp h)
  by_cases h : a = a' ∧ j = l
  · rw [if_pos h, Finset.sum_eq_single k]
    · obtain ⟨rfl,rfl⟩ := h
      rw [add_sub_cancel_right, ZMod.val_natCast_of_lt (point_lt hr hd j k)]
      simp [point]
    · intro i _ hi
      exact if_neg fun h' => hi (he i h').2.2.symm
    · simp
  · rw [if_neg h, Finset.sum_eq_zero]
    · simp
    · intro i _
      exact if_neg fun h' => h ⟨(he i h').1,(he i h').2.1⟩

theorem overlap (hr : 0 < r₁) (hd : d = r₁ * r₂ * n)
    (j l : Fin n) (a b a' b' : ℤ) (ha : |a-a'| < (r₁ : ℤ)) :
    finiteInner (finiteError d a b (finiteWord d r₁ r₂ n j))
        (finiteError d a' b' (finiteWord d r₁ r₂ n l)) =
      if a = a' ∧ j = l then
        ∑ k : Fin r₂, conj (cisPhase (2 * Real.pi * b * point r₁ j k / d) *
          (Real.sqrt r₂ : ℂ)⁻¹) *
          (cisPhase (2 * Real.pi * b' * point r₁ j k / d) * (Real.sqrt r₂ : ℂ)⁻¹)
      else 0 := by
  rw [sample hr hd]
  simp_rw [at_tooth hr hd j l _ a a' b' ha]
  split <;> simp


def rot (m : ℕ) (b : ℤ) := (b : ℂ) / m * (2 * Real.pi * Complex.I)

theorem rot_sum {m : ℕ} (hm : 0 < m) (b : ℤ) (hb : |b| < (m : ℤ)) :
    ∑ i : Fin m, Complex.exp (rot m b) ^ i.val = if b = 0 then (m : ℂ) else 0 := by
  by_cases he : b = 0
  · simp [he, rot]
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hn : Complex.exp (rot m b) ≠ 1 := by
    intro h
    obtain ⟨l,hl⟩ := Complex.exp_eq_one_iff.mp h
    have hp : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    have eq := (div_eq_iff hm').mp (mul_right_cancel₀ hp hl)
    have hd : (m : ℤ) ∣ b := ⟨l, by rw [mul_comm]; exact_mod_cast eq⟩
    have hd' : (m : ℤ) ∣ |b| := by
      rcases abs_choice b with e | e <;> rw [e] <;> first | exact hd | exact dvd_neg.mpr hd
    exact (not_lt.mpr (Int.le_of_dvd (abs_pos.mpr he) hd')) hb
  have hp : Complex.exp (rot m b) ^ m = 1 := by
    rw [← Complex.exp_nat_mul, show (m : ℂ) * rot m b = b * (2 * Real.pi * Complex.I) by
      unfold rot; field_simp, Complex.exp_int_mul_two_pi_mul_I]
  rw [Fin.sum_univ_eq_sum_range (fun i => Complex.exp (rot m b) ^ i), geom_sum_eq hn, hp, if_neg he]
  simp

omit [NeZero d] in
theorem factor (hr : 0 < r₁) (hs : 0 < r₂) (hn : 0 < n) (hd : d = r₁ * r₂ * n)
    (j : Fin n) (k : Fin r₂) (b b' : ℤ) :
    conj (cisPhase (2 * Real.pi * b * point r₁ j k / d) * (Real.sqrt r₂ : ℂ)⁻¹) *
      (cisPhase (2 * Real.pi * b' * point r₁ j k / d) * (Real.sqrt r₂ : ℂ)⁻¹) =
    (Complex.exp (rot r₂ (b'-b) * j.val / n) * (r₂ : ℂ)⁻¹) *
      Complex.exp (rot r₂ (b'-b)) ^ k.val := by
  have hr' : (r₁ : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hs' : (r₂ : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hsq : (Real.sqrt r₂ : ℂ) ^ 2 = (r₂ : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg r₂)
  unfold cisPhase
  rw [map_mul, ← Complex.exp_conj, map_inv₀, Complex.conj_ofReal,
    mul_mul_mul_comm, ← Complex.exp_add, ← mul_inv, ← sq, hsq,
    mul_right_comm _ (r₂ : ℂ)⁻¹, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 2
  rw [hd]
  simp only [rot, point, map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  field_simp
  ring

theorem separated_all (hr : 0 < r₁) (hs : 0 < r₂) (hn : 0 < n) (hd : d = r₁ * r₂ * n) :
    Separated d r₁ r₂ n := by
  intro a b a' b' ha hb j l
  rw [overlap hr hd j l a b a' b' ha]
  simp_rw [factor hr hs hn hd j _ b b']
  rw [← Finset.mul_sum, rot_sum hs _ (by rwa [abs_sub_comm])]
  by_cases he : b = b'
  · subst b'
    have hs' : (r₂ : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    simp [rot, hs', ite_and]
  · simp [he, sub_ne_zero.mpr (Ne.symm he)]

theorem finite_corrects (hr : 0 < r₁) (hs : 0 < r₂) (hn : 0 < n)
    (hd : d = r₁ * r₂ * n) :
    Corrects (finiteCodeSpace d r₁ r₂ n) (finiteErrorSpace d r₁ r₂ : Set _) :=
  corrects_of_basis hr hs (basis_of_sep (separated_all hr hs hn hd))

end GKPRecovery

namespace GKPRecovery
variable {d r s n : ℕ} [NeZero d]

omit [NeZero d] in
theorem divisor (hd : d = r * s * n) : r*n ∣ d :=
  ⟨s, by rw [hd]; ring⟩

theorem comb (hr : 0 < r) (hn : 0 < n) (hd : d = r * s * n) (j : Fin n) (x : ZMod d) :
    finiteWord d r s n j x =
    if ZMod.castHom (divisor hd) (ZMod (r*n)) x = ((r*j.val : ℕ) : ZMod (r*n))
    then (Real.sqrt s : ℂ)⁻¹ else 0 := by
  let : NeZero (r*n) := ⟨by positivity⟩
  have hlt := Nat.mul_lt_mul_of_pos_left j.isLt hr
  simp only [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_natCast_iff]
  unfold Nat.ModEq
  simp only [Nat.mod_eq_of_lt hlt]
  unfold finiteWord
  by_cases he : x.val % (r*n) = r*j.val
  · rw [if_pos he]
    have ht : x.val / (r*n) < s :=
      Nat.div_lt_of_lt_mul (by rw [show r*n*s = d by rw [hd]; ring]; exact x.val_lt)
    let k : Fin s := ⟨_, ht⟩
    have hx : x.val = point r j k := by
      have h := Nat.mod_add_div x.val (r*n)
      rw [he] at h
      unfold point
      rw [Nat.mul_add, ← Nat.mul_assoc]
      exact h.symm
    have hh : x = (point r j k : ZMod d) := by rw [← hx, ZMod.natCast_zmod_val]
    rw [Finset.sum_eq_single k]
    · unfold point at hh
      rw [if_pos hh, mul_one]
    · intro i _ hi
      apply if_neg
      intro h
      have ha : |(0 : ℤ)-0| < (r : ℤ) := by simpa using hr
      exact hi (no_collision hr hd j j k i 0 0 ha (by rw [← hh]; exact congrArg (fun y : ZMod d => y + ((0 : ℤ) : ZMod d)) h)).2.2.symm
    · simp
  · rw [if_neg he, Finset.sum_eq_zero, mul_zero]
    intro i _
    apply if_neg
    intro hx
    apply he
    change x = (point r j i : ZMod d) at hx
    rw [hx, ZMod.val_natCast_of_lt (point_lt hr hd j i)]
    unfold point
    rw [Nat.mul_mod_mul_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]

theorem comb_mul (hr : 0 < r) (hn : 0 < n) (hd : d = r * s * n) (j : Fin n) (q : ℕ) :
    finiteWord d r s n j ((r*q : ℕ) : ZMod d) =
    if q % n = j.val then (Real.sqrt s : ℂ)⁻¹ else 0 := by
  simp only [comb hr hn hd, map_natCast, ZMod.natCast_eq_natCast_iff]
  unfold Nat.ModEq
  simp only [Nat.mul_mod_mul_left, Nat.mod_eq_of_lt j.isLt,
    mul_right_inj' hr.ne']

theorem comb_out (hr : 0 < r) (hn : 0 < n) (hd : d = r * s * n) (j : Fin n)
    (x : ZMod d) (hx : ¬ r ∣ x.val) : finiteWord d r s n j x = 0 := by
  rw [comb hr hn hd, if_neg]
  intro h
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_natCast_iff] at h
  unfold Nat.ModEq at h
  apply hx
  apply Nat.dvd_of_mod_eq_zero
  rw [← Nat.mod_mul_right_mod x.val r n,h,Nat.mod_mul_right_mod,Nat.mul_mod_right]

omit [NeZero d] in
theorem phase_one (hr : 0 < r) (hs : 0 < s) (hn : 0 < n) (hd : d = r * s * n)
    (x : ZMod d) :
    cisPhase (2 * Real.pi * ((s * n : ℤ) : ℝ) * x.val / d) = 1 ↔ r ∣ x.val := by
  have eq : cisPhase (2 * Real.pi * ((s * n : ℤ) : ℝ) * x.val / d) =
      Complex.exp (x.val / (r : ℂ) * (2 * Real.pi * Complex.I)) := by
    unfold cisPhase
    have hc : (d : ℝ) = (r*s*n : ℕ) := congrArg Nat.cast hd
    rw [hc]
    push_cast
    congr 1
    have hn1 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have hs1 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have hr1 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    field_simp
  rw [eq, Complex.exp_eq_one_iff]
  have hp : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  constructor
  · rintro ⟨z,h⟩
    have hz := (div_eq_iff hr').mp (mul_right_cancel₀ hp h)
    apply Int.natCast_dvd_natCast.mp
    exact ⟨z,by rw [mul_comm]; exact_mod_cast hz⟩
  · rintro ⟨q,hq⟩
    refine ⟨q, ?_⟩
    rw [hq]
    push_cast
    field_simp

theorem fixed (hr : 0 < r) (hs : 0 < s) (hn : 0 < n) (hd : d = r * s * n)
    (ψ : ZMod d → ℂ) :
    (finiteError d (r * n) 0 ψ = ψ ∧ finiteError d 0 (s * n) ψ = ψ) ↔
      ∃ c : Fin n → ℂ, finiteEncode d r s n c = ψ := by
  have hs0 : (Real.sqrt s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by exact_mod_cast hs)).ne'
  constructor
  · rintro ⟨hx,hz⟩
    have shift (x : ZMod d) : ψ (x + r * n) = ψ x := by
      simpa [finiteError, cisPhase] using (congrFun hx (x + r * n)).symm
    have rep (x : ZMod d) (q : ℕ) : ψ (x + r * n * q) = ψ x := by
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, shift, ih]
    refine ⟨fun j => ψ ((r*j.val : ℕ) : ZMod d) * Real.sqrt s, ?_⟩
    funext x
    by_cases h : r ∣ x.val
    · obtain ⟨q,hq⟩ := h
      have hx' : x = ((r*q : ℕ) : ZMod d) := by rw [← hq, ZMod.natCast_zmod_val]
      let j : Fin n := ⟨q % n, Nat.mod_lt _ hn⟩
      rw [hx', finiteEncode, Finset.sum_eq_single j]
      · rw [comb_mul hr hn hd, if_pos (show q % n = j.val from rfl),
          mul_assoc, mul_inv_cancel₀ hs0, mul_one]
        have e : ((r*q : ℕ) : ZMod d) = ((r*j.val : ℕ) : ZMod d) + r*n*(q/n : ℕ) := by
          have eq : r*q = r*j.val + r*n*(q/n) := by
            rw [Nat.mul_assoc r n, ← Nat.mul_add, show j.val = q%n from rfl, Nat.mod_add_div]
          exact_mod_cast congrArg (Nat.cast : ℕ → ZMod d) eq
        rw [e, rep]
      · intro i _ hi
        rw [comb_mul hr hn hd, if_neg (fun he => hi (Fin.ext he.symm)), mul_zero]
      · simp
    · have hh := congrFun hz x
      simp only [finiteError, Int.cast_zero, sub_zero] at hh
      have hne := mt (phase_one hr hs hn hd x).mp h
      have he : ψ x = 0 := by
        by_contra hψ
        exact hne (mul_right_cancel₀ hψ (hh.trans (one_mul _).symm))
      simp [finiteEncode, comb_out hr hn hd _ x h, he]
  · rintro ⟨c,rfl⟩
    constructor
    · funext x
      simp only [finiteError, Int.cast_zero, zero_mul, mul_zero, zero_div, cisPhase,
        Complex.ofReal_zero, Complex.exp_zero, one_mul, finiteEncode, Int.cast_mul,
        Int.cast_natCast]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [comb hr hn hd, comb hr hn hd j x, map_sub, map_mul, map_natCast, map_natCast,
        ← Nat.cast_mul, ZMod.natCast_self, sub_zero]
    · funext x
      simp only [finiteError, Int.cast_zero, sub_zero]
      by_cases hh : r ∣ x.val
      · rw [(phase_one hr hs hn hd x).mpr hh, one_mul]
      · simp [finiteEncode, comb_out hr hn hd _ x hh]

theorem gates (hr : 0 < r) (hs : 0 < s) (hn : 0 < n) (hd : d = r * s * n) (j : Fin n) :
    finiteError d r 0 (finiteWord d r s n j) =
      finiteWord d r s n (⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩) ∧
    finiteError d 0 s (finiteWord d r s n j) =
      fun x => cisPhase (2 * Real.pi * j.val / n) * finiteWord d r s n j x := by
  constructor
  · funext x
    have wrap : ((r*((j.val + 1) % n) : ℕ) : ZMod (r*n)) =
        ((r*j.val : ℕ) : ZMod (r*n)) + r := by
      rw [← Nat.mul_mod_mul_left, ZMod.natCast_mod]
      push_cast
      ring
    simp only [finiteError, Int.cast_zero, zero_mul, mul_zero, zero_div, cisPhase,
      Complex.ofReal_zero, Complex.exp_zero, one_mul, Int.cast_natCast,
      comb hr hn hd, map_sub, map_natCast, sub_eq_iff_eq_add, wrap]
  · funext x
    simp only [finiteError, Int.cast_zero, sub_zero]
    rw [comb hr hn hd]
    split
    next he =>
      rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_natCast_iff] at he
      unfold Nat.ModEq at he
      rw [Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left j.isLt hr)] at he
      have hx := Nat.mod_add_div x.val (r*n)
      rw [he] at hx
      let k := x.val / (r*n)
      have hh : (x.val : ℂ) = r*j.val + (r : ℂ)*n*k := by exact_mod_cast hx.symm
      have hn1 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      have hs1 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
      have hr1 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      have hd' : (d : ℂ) = (r : ℂ)*s*n := by exact_mod_cast hd
      unfold cisPhase
      push_cast
      rw [hh, hd']
      have hp : Complex.I * (2 * Real.pi * (s : ℂ) * (r * (j.val : ℂ) + (r : ℂ)*n*k) /
          ((r : ℂ)*s*n)) =
          Complex.I * (2 * Real.pi * (j.val : ℂ) / n) + ((k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp
      rw [hp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    next => simp

theorem perfect (hr : 0 < r) (hs : 0 < s) (hn : 0 < n) (hd : d = r * s * n) :
    FiniteCodeConclusion d r s n :=
  assemble hr hs hd (separated_all hr hs hn hd) (fixed hr hs hn hd) (gates hr hs hn hd)
end GKPRecovery

theorem solution :
    (∀ j : ZMod 18, finiteWord 18 3 3 2 0 j =
      (Real.sqrt 3 : ℂ)⁻¹ * (if j = 0 ∨ j = 6 ∨ j = 12 then 1 else 0)) ∧
    (∀ j : ZMod 18, finiteWord 18 3 3 2 1 j =
      (Real.sqrt 3 : ℂ)⁻¹ * (if j = 3 ∨ j = 9 ∨ j = 15 then 1 else 0)) ∧
    FiniteCodeConclusion 18 3 3 2 := by
  exact GKPRecovery.eighteen (GKPRecovery.perfect (by decide) (by decide) (by decide) (by decide))

end
