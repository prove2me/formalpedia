-- Prove2me | solution 1 for QTimeLock.lemma_5_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:27:07.10938+00:00
-- url     : https://prove2.me/submissions/a0f6ddbb-a25d-4ce0-9cc5-a16594214116

import Mathlib
import Definitions.hex_b7.hex_72.Def_QTimeLock_Construction
import Theorems.hex_16.hex_2c.Thm_QTimeLock_corollary_5_2
import Theorems.hex_17.hex_3c.Thm_QTimeLock_eq_2

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open QTimeLock Matrix
open scoped ComplexOrder

namespace L56

section vec

variable {ι : Type} [Fintype ι]

lemma vn_eq (v : ι → ℂ) : vnorm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ := by
  rw [EuclideanSpace.norm_eq]
  rfl

lemma vn_nonneg (v : ι → ℂ) : 0 ≤ vnorm v := Real.sqrt_nonneg _

lemma vn_add_le (v w : ι → ℂ) : vnorm (v + w) ≤ vnorm v + vnorm w := by
  simp only [vn_eq, WithLp.toLp_add]
  exact norm_add_le _ _

lemma vn_sub_le (v w : ι → ℂ) : vnorm (v - w) ≤ vnorm v + vnorm w := by
  simp only [vn_eq, WithLp.toLp_sub]
  exact norm_sub_le _ _

lemma vn_sq (v : ι → ℂ) : vnorm v ^ 2 = ∑ i, ‖v i‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)

lemma vn_sq_eq_re (v : ι → ℂ) : vnorm v ^ 2 = (star v ⬝ᵥ v).re := by
  rw [vn_sq]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.conj_mul']
  norm_cast

lemma vn_sub_norm_le (v w : ι → ℂ) : |vnorm v - vnorm w| ≤ vnorm (v - w) := by
  simp only [vn_eq, WithLp.toLp_sub]
  exact abs_norm_sub_norm_le _ _

end vec

section td

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma quad_sqrt (B : Matrix ι ι ℂ) (hB : Bᴴ = B) (v : ι → ℂ) :
    (star v ⬝ᵥ ((B * B) *ᵥ v)).re = vnorm (B *ᵥ v) ^ 2 := by
  rw [vn_sq_eq_re, Matrix.star_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hB]

open scoped MatrixOrder in
/-- the sharp trace-distance bound for pure states: `|⟨ψ₁|M|ψ₁⟩ − ⟨ψ₀|M|ψ₀⟩| ≤ ‖ψ₁ − ψ₀‖` for an
effect `0 ≤ M ≤ I` and unit vectors -/
lemma td_bound (M : Matrix ι ι ℂ) (hM : M.PosSemidef) (hM1 : (1 - M).PosSemidef)
    (ψ₁ ψ₀ : ι → ℂ) (h₁ : vnorm ψ₁ = 1) (h₀ : vnorm ψ₀ = 1) :
    |(star ψ₁ ⬝ᵥ (M *ᵥ ψ₁)).re - (star ψ₀ ⬝ᵥ (M *ᵥ ψ₀)).re| ≤ vnorm (ψ₁ - ψ₀) := by
  have hM0 : 0 ≤ M := Matrix.nonneg_iff_posSemidef.mpr hM
  have hM10 : 0 ≤ 1 - M := Matrix.nonneg_iff_posSemidef.mpr hM1
  set B := CFC.sqrt M with hBdef
  set C := CFC.sqrt (1 - M) with hCdef
  have hBB : B * B = M := CFC.sqrt_mul_sqrt_self M hM0
  have hCC : C * C = 1 - M := CFC.sqrt_mul_sqrt_self (1 - M) hM10
  have hBh : Bᴴ = B := (CFC.sqrt_nonneg M).isSelfAdjoint
  have hCh : Cᴴ = C := (CFC.sqrt_nonneg (1 - M)).isSelfAdjoint
  -- the quadratic forms as squared norms
  have qa : ∀ v, (star v ⬝ᵥ (M *ᵥ v)).re = vnorm (B *ᵥ v) ^ 2 := by
    intro v; rw [← hBB]; exact quad_sqrt B hBh v
  have qc : ∀ v, vnorm (B *ᵥ v) ^ 2 + vnorm (C *ᵥ v) ^ 2 = vnorm v ^ 2 := by
    intro v
    rw [← quad_sqrt B hBh v, ← quad_sqrt C hCh v, hBB, hCC, vn_sq_eq_re, ← Complex.add_re,
      ← dotProduct_add, ← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec]
  set a₁ := vnorm (B *ᵥ ψ₁)
  set a₀ := vnorm (B *ᵥ ψ₀)
  set c₁ := vnorm (C *ᵥ ψ₁)
  set c₀ := vnorm (C *ᵥ ψ₀)
  have e₁ : a₁ ^ 2 + c₁ ^ 2 = 1 := by rw [qc, h₁]; norm_num
  have e₀ : a₀ ^ 2 + c₀ ^ 2 = 1 := by rw [qc, h₀]; norm_num
  have ha₁ : 0 ≤ a₁ := vn_nonneg _
  have ha₀ : 0 ≤ a₀ := vn_nonneg _
  have hc₁ : 0 ≤ c₁ := vn_nonneg _
  have hc₀ : 0 ≤ c₀ := vn_nonneg _
  have hda : |a₁ - a₀| ≤ vnorm (B *ᵥ (ψ₁ - ψ₀)) := by
    rw [Matrix.mulVec_sub]; exact vn_sub_norm_le _ _
  have hdc : |c₁ - c₀| ≤ vnorm (C *ᵥ (ψ₁ - ψ₀)) := by
    rw [Matrix.mulVec_sub]; exact vn_sub_norm_le _ _
  have hd := qc (ψ₁ - ψ₀)
  have hchord : (a₁ - a₀) ^ 2 + (c₁ - c₀) ^ 2 ≤ vnorm (ψ₁ - ψ₀) ^ 2 := by
    have h1 : (a₁ - a₀) ^ 2 ≤ vnorm (B *ᵥ (ψ₁ - ψ₀)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hda 2
    have h2 : (c₁ - c₀) ^ 2 ≤ vnorm (C *ᵥ (ψ₁ - ψ₀)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdc 2
    linarith
  -- the planar inequality
  have hX : (a₁ ^ 2 - a₀ ^ 2) ^ 2 ≤ (a₁ - a₀) ^ 2 + (c₁ - c₀) ^ 2 := by
    have hlag : (c₀ * a₁ - a₀ * c₁) ^ 2 = 1 - (a₀ * a₁ + c₀ * c₁) ^ 2 := by
      have : (a₀ ^ 2 + c₀ ^ 2) * (a₁ ^ 2 + c₁ ^ 2) = 1 := by rw [e₀, e₁]; ring
      nlinarith [this]
    have hX' : a₁ ^ 2 - a₀ ^ 2 = (c₀ * a₁ + a₀ * c₁) * (c₀ * a₁ - a₀ * c₁) := by
      have : c₀ ^ 2 = 1 - a₀ ^ 2 := by linarith
      have : c₁ ^ 2 = 1 - a₁ ^ 2 := by linarith
      nlinarith
    have hcs : (c₀ * a₁ + a₀ * c₁) ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg (c₀ * c₁ - a₀ * a₁), e₀, e₁]
    have hD0 : 0 ≤ a₀ * a₁ + c₀ * c₁ := by positivity
    have hD1 : a₀ * a₁ + c₀ * c₁ ≤ 1 := by nlinarith [sq_nonneg (a₀ - a₁), sq_nonneg (c₀ - c₁)]
    calc (a₁ ^ 2 - a₀ ^ 2) ^ 2 = (c₀ * a₁ + a₀ * c₁) ^ 2 * (c₀ * a₁ - a₀ * c₁) ^ 2 := by
          rw [hX']; ring
      _ ≤ 1 * (c₀ * a₁ - a₀ * c₁) ^ 2 := mul_le_mul_of_nonneg_right hcs (sq_nonneg _)
      _ = 1 - (a₀ * a₁ + c₀ * c₁) ^ 2 := by rw [one_mul, hlag]
      _ ≤ (a₁ - a₀) ^ 2 + (c₁ - c₀) ^ 2 := by nlinarith
  rw [qa, qa]
  have hfin : (a₁ ^ 2 - a₀ ^ 2) ^ 2 ≤ vnorm (ψ₁ - ψ₀) ^ 2 := le_trans hX hchord
  rw [← sq_abs] at hfin
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (vn_nonneg _) two_ne_zero).mp hfin

end td

section layers

variable {S : OracleSpec} {W : Type} [Fintype W] [DecidableEq W]

/-- the oracle input of a call on the basis state `x` -/
def inp (c : Call S W) (x : Qb W) : S.In c.o → ZMod 2 := fun i => x (c.inW i)

lemma callFn_inp_other (H : OracleFn S) (c c' : Call S W)
    (hdisj : ∀ i j, c'.inW i ≠ c.outW j) (x : Qb W) : inp c' (callFn H c x) = inp c' x := by
  funext i
  simp only [inp, callFn]
  rw [Finset.sum_eq_zero]
  · simp
  · intro j _
    rw [if_neg (fun h => hdisj i j h.symm)]

lemma wires_inW (c : Call S W) (i : S.In c.o) : c.inW i ∈ c.wires := by
  unfold Call.wires
  apply List.mem_append_left
  apply List.mem_map.mpr
  exact ⟨i, by simp, rfl⟩

lemma wires_outW (c : Call S W) (j : S.Out c.o) : c.outW j ∈ c.wires := by
  unfold Call.wires
  apply List.mem_append_right
  apply List.mem_map.mpr
  exact ⟨j, by simp, rfl⟩

lemma callFn_invol (H : OracleFn S) (c : Call S W)
    (hc : c.wires.Nodup) (x : Qb W) : callFn H c (callFn H c x) = x := by
  have hdisj : ∀ i j, c.inW i ≠ c.outW j := by
    intro i j h
    unfold Call.wires at hc
    rw [List.nodup_append] at hc
    obtain ⟨-, -, hd⟩ := hc
    exact hd (c.inW i) (List.mem_map.mpr ⟨i, by simp, rfl⟩) (c.outW j)
      (List.mem_map.mpr ⟨j, by simp, rfl⟩) h
  have h1 := callFn_inp_other H c c hdisj x
  funext w
  have e1 : callFn H c (callFn H c x) w = callFn H c x w +
      ∑ j, (if c.outW j = w then H c.o (fun i => callFn H c x (c.inW i)) j else 0) := rfl
  have e2 : callFn H c x w = x w + ∑ j, (if c.outW j = w then H c.o (fun i => x (c.inW i)) j else 0) := rfl
  have e3 : (fun i => callFn H c x (c.inW i)) = (fun i => x (c.inW i)) := h1
  rw [e1, e3, e2, add_assoc, CharTwo.add_self_eq_zero, add_zero]

lemma layerFn_cons (H : OracleFn S) (c : Call S W) (L : List (Call S W)) (x : Qb W) :
    layerFn H (c :: L) x = layerFn H L (callFn H c x) := rfl

lemma layerFn_inj (H : OracleFn S) :
    ∀ L : List (Call S W), LayerWF L → Function.Injective (layerFn H L) := by
  intro L
  induction L with
  | nil => intro _ x y h; exact h
  | cons c L ih =>
    intro hL x y h
    unfold LayerWF at hL
    rw [List.flatMap_cons, List.nodup_append] at hL
    obtain ⟨hc, hrest, -⟩ := hL
    rw [layerFn_cons, layerFn_cons] at h
    have := ih hrest h
    have := congrArg (callFn H c) this
    rwa [callFn_invol H c hc, callFn_invol H c hc] at this

/-- oracles that agree on every input queried at `x` give the same layer at `x` -/
lemma layerFn_agree (H₁ H₀ : OracleFn S) :
    ∀ L : List (Call S W), LayerWF L → ∀ x : Qb W,
      (∀ c ∈ L, H₁ c.o (inp c x) = H₀ c.o (inp c x)) → layerFn H₁ L x = layerFn H₀ L x := by
  intro L
  induction L with
  | nil => intro _ x _; rfl
  | cons c L ih =>
    intro hL x hx
    have hL' := hL
    unfold LayerWF at hL'
    rw [List.flatMap_cons, List.nodup_append] at hL'
    obtain ⟨hc, hrest, hdisj⟩ := hL'
    rw [layerFn_cons, layerFn_cons]
    have hcall : callFn H₁ c x = callFn H₀ c x := by
      have hval : H₁ c.o (fun i => x (c.inW i)) = H₀ c.o (fun i => x (c.inW i)) :=
        hx c List.mem_cons_self
      funext w
      simp only [callFn, hval]
    rw [hcall]
    apply ih hrest
    intro c' hc'
    have hd : ∀ i j, c'.inW i ≠ c.outW j := by
      intro i j h
      apply hdisj (c.outW j) (wires_outW c j) (c'.inW i)
      · exact List.mem_flatMap.mpr ⟨c', hc', wires_inW c' i⟩
      · exact h.symm
    rw [callFn_inp_other H₀ c c' hd x]
    exact hx c' (List.mem_cons_of_mem _ hc')

lemma layerMat_unitary (H : OracleFn S) (L : List (Call S W))
    (hL : LayerWF L) : layerMat H L ∈ Matrix.unitaryGroup (Qb W) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  have hinj := layerFn_inj H L hL
  ext x x'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, layerMat, Matrix.of_apply,
    Matrix.one_apply]
  have : ∀ y, star (if y = layerFn H L x then (1 : ℂ) else 0) *
      (if y = layerFn H L x' then 1 else 0) =
      if y = layerFn H L x ∧ layerFn H L x = layerFn H L x' then 1 else 0 := by
    intro y
    by_cases h1 : y = layerFn H L x
    · by_cases h2 : layerFn H L x = layerFn H L x'
      · simp [h1, h2]
      · simp only [h1, h2, if_true, and_false, if_false, star_one, one_mul]
        try rw [if_neg (Ne.symm h2)]
    · simp [h1]
  simp only [this]
  by_cases hxx : x = x'
  · subst hxx; simp
  · have : layerFn H L x ≠ layerFn H L x' := fun h => hxx (hinj h)
    simp [this, hxx]

lemma vn_unitary {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ)
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (v : ι → ℂ) : vnorm (U *ᵥ v) = vnorm v := by
  have h1 : vnorm (U *ᵥ v) ^ 2 = vnorm v ^ 2 := by
    rw [vn_sq_eq_re, vn_sq_eq_re, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec]
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hU
    rw [hU, Matrix.one_mulVec]
  have := vn_nonneg (U *ᵥ v)
  have := vn_nonneg v
  nlinarith [sq_nonneg (vnorm (U *ᵥ v) - vnorm v), sq_nonneg (vnorm (U *ᵥ v) + vnorm v)]

/-- the mask of a vector by a predicate on basis states -/
def mask {ι : Type} (P : ι → Prop) [DecidablePred P] (v : ι → ℂ) : ι → ℂ :=
  fun x => if P x then v x else 0

/-- two layers differing only on inputs in a set: the difference is supported on the mask -/
lemma layer_diff_gen (H₁ H₀ : OracleFn S) (L : List (Call S W)) (hL : LayerWF L)
    (P : Qb W → Prop) [DecidablePred P]
    (hP : ∀ x, ¬ P x → ∀ c ∈ L, H₁ c.o (inp c x) = H₀ c.o (inp c x)) (φ : Qb W → ℂ) :
    vnorm ((layerMat H₁ L - layerMat H₀ L) *ᵥ φ) ≤ 2 * vnorm (mask P φ) := by
  have hsplit : (layerMat H₁ L - layerMat H₀ L) *ᵥ φ =
      layerMat H₁ L *ᵥ mask P φ - layerMat H₀ L *ᵥ mask P φ := by
    rw [← Matrix.sub_mulVec]
    funext y
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, layerMat, Matrix.of_apply, mask]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : P x
    · simp [hx]
    · rw [if_neg hx]
      have := layerFn_agree H₁ H₀ L hL x (hP x hx)
      rw [this, sub_self, zero_mul, mul_zero]
  rw [hsplit]
  calc vnorm (layerMat H₁ L *ᵥ mask P φ - layerMat H₀ L *ᵥ mask P φ)
      ≤ vnorm (layerMat H₁ L *ᵥ mask P φ) + vnorm (layerMat H₀ L *ᵥ mask P φ) :=
        vn_sub_le _ _
    _ = 2 * vnorm (mask P φ) := by
        rw [vn_unitary _ (layerMat_unitary H₁ L hL), vn_unitary _ (layerMat_unitary H₀ L hL)]
        ring

end layers
section hybrid

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Pg (g : ℕ → Matrix ι ι ℂ) : ℕ → Matrix ι ι ℂ
  | 0 => 1
  | t + 1 => g t * Pg g t

lemma Pg_succ (g : ℕ → Matrix ι ι ℂ) (t : ℕ) : Pg g (t + 1) = g t * Pg g t := rfl

lemma Pg_unitary (g : ℕ → Matrix ι ι ℂ) (hg : ∀ s, g s ∈ Matrix.unitaryGroup ι ℂ) :
    ∀ t, Pg g t ∈ Matrix.unitaryGroup ι ℂ := by
  intro t
  induction t with
  | zero => exact one_mem _
  | succ t ih => rw [Pg_succ]; exact mul_mem (hg t) ih

lemma hybrid (g h : ℕ → Matrix ι ι ℂ) (hg : ∀ s, g s ∈ Matrix.unitaryGroup ι ℂ) (v : ι → ℂ) :
    ∀ t, vnorm (Pg g t *ᵥ v - Pg h t *ᵥ v) ≤
      ∑ s ∈ Finset.range t, vnorm ((g s - h s) *ᵥ (Pg h s *ᵥ v)) := by
  intro t
  induction t with
  | zero => simp [Pg, vnorm]
  | succ t ih =>
    rw [Finset.sum_range_succ, Pg_succ, Pg_succ]
    have e : (g t * Pg g t) *ᵥ v - (h t * Pg h t) *ᵥ v =
        g t *ᵥ (Pg g t *ᵥ v - Pg h t *ᵥ v) + (g t - h t) *ᵥ (Pg h t *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, Matrix.sub_mulVec]
      abel
    rw [e]
    refine le_trans (vn_add_le _ _) ?_
    rw [vn_unitary _ (hg t)]
    linarith

lemma foldl_mul {α : Type} (M : α → Matrix ι ι ℂ) {κ : Type} :
    ∀ (l : List α) (acc : Matrix ι κ ℂ),
      l.foldl (fun acc t => M t * acc) acc = (l.map M).reverse.prod * acc := by
  intro l
  induction l with
  | nil => intro acc; simp
  | cons a l ih =>
    intro acc
    rw [List.foldl_cons, ih, List.map_cons, List.reverse_cons, List.prod_append,
      List.prod_singleton, Matrix.mul_assoc]

lemma ofFn_prod {r : ℕ} (M : Fin r → Matrix ι ι ℂ) :
    (List.ofFn M).reverse.prod = Pg (fun j => if h : j < r then M ⟨j, h⟩ else 1) r := by
  have hlist : List.ofFn M = (List.range r).map (fun j => if h : j < r then M ⟨j, h⟩ else 1) := by
    apply List.ext_get
    · simp
    · intro i h1 h2
      simp only [List.get_eq_getElem, List.getElem_ofFn, List.getElem_map, List.getElem_range]
      rw [List.length_ofFn] at h1
      rw [dif_pos h1]
  rw [hlist]
  have key : ∀ t, ((List.range t).map (fun j => if h : j < r then M ⟨j, h⟩ else 1)).reverse.prod =
      Pg (fun j => if h : j < r then M ⟨j, h⟩ else 1) t := by
    intro t
    induction t with
    | zero => simp [Pg]
    | succ t ih =>
      rw [List.range_succ, List.map_append, List.reverse_append, List.map_singleton,
        List.reverse_singleton, List.singleton_append, List.prod_cons, ih, Pg_succ]
  exact key r

end hybrid

section run

variable {S : OracleSpec} {Z : Type} [Fintype Z] [DecidableEq Z] {Out : Type} [Fintype Out]
  {r : ℕ}

/-- one round of the adversary -/
noncomputable def step (A : QAdv S Z Out r) (H : OracleFn S) (j : ℕ) :
    Matrix (Qb (Fin A.q)) (Qb (Fin A.q)) ℂ :=
  if h : j < r then A.U ⟨j, h⟩ * layerMat H (A.layers ⟨j, h⟩) else 1

lemma step_unitary (A : QAdv S Z Out r) (H : OracleFn S) (j : ℕ) :
    step A H j ∈ Matrix.unitaryGroup _ ℂ := by
  unfold step
  split_ifs with h
  · exact mul_mem (A.unitary _) (layerMat_unitary H _ (A.wf _))
  · exact one_mem _

lemma runOp_eq (A : QAdv S Z Out r) (H : OracleFn S) : A.runOp H = Pg (step A H) r * A.V := by
  unfold QAdv.runOp
  rw [foldl_mul (fun t => A.U t * layerMat H (A.layers t)), ← List.ofFn_eq_map, ofFn_prod]
  rfl

lemma one_sub_M_psd (A : QAdv S Z Out r) (o : Out) : (1 - A.M o).PosSemidef := by
  classical
  have h := A.povm.2
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ o)] at h
  have : 1 - A.M o = ∑ o' ∈ Finset.univ.erase o, A.M o' := by rw [← h]; abel
  rw [this]
  induction (Finset.univ.erase o) using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (A.povm.1 a).add ih

end run
section quad

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma probOf_outer (M : Matrix ι ι ℂ) (φ : ι → ℂ) :
    probOf M (outer φ φ) = (star φ ⬝ᵥ (M *ᵥ φ)).re := by
  unfold probOf outer
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
    Matrix.mulVec, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma probOf_conj {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix ι ι ℂ) (R : Matrix ι κ ℂ)
    (ψ : κ → ℂ) : probOf M (R * outer ψ ψ * Rᴴ) = (star (R *ᵥ ψ) ⬝ᵥ (M *ᵥ (R *ᵥ ψ))).re := by
  have : R * outer ψ ψ * Rᴴ = outer (R *ᵥ ψ) (R *ᵥ ψ) := by
    unfold outer
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]
  rw [this, probOf_outer]

lemma probOf_pull {κ : Type} [Fintype κ] [DecidableEq κ] (N : Matrix ι ι ℂ) (E : Matrix ι κ ℂ)
    (φ : κ → ℂ) : probOf (Eᴴ * N * E) (outer φ φ) = (star (E *ᵥ φ) ⬝ᵥ (N *ᵥ (E *ᵥ φ))).re := by
  rw [probOf_outer, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

lemma povm_pull {κ O : Type} [Fintype κ] [DecidableEq κ] [Fintype O] (N : O → Matrix ι ι ℂ)
    (hN : IsPOVM N) (E : Matrix ι κ ℂ) (hE : Eᴴ * E = 1) : IsPOVM (fun o => Eᴴ * N o * E) := by
  refine ⟨fun o => (hN.1 o).conjTranspose_mul_mul_same E, ?_⟩
  show ∑ o, Eᴴ * N o * E = 1
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, hN.2, Matrix.mul_one, hE]

lemma vn_isom {κ : Type} [Fintype κ] [DecidableEq κ] (E : Matrix ι κ ℂ) (hE : Eᴴ * E = 1)
    (v : κ → ℂ) : vnorm (E *ᵥ v) = vnorm v := by
  have h1 : vnorm (E *ᵥ v) ^ 2 = vnorm v ^ 2 := by
    rw [vn_sq_eq_re, vn_sq_eq_re, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, hE, Matrix.one_mulVec]
  have := vn_nonneg (E *ᵥ v)
  have := vn_nonneg v
  nlinarith [sq_nonneg (vnorm (E *ᵥ v) - vnorm v), sq_nonneg (vnorm (E *ᵥ v) + vnorm v)]

lemma quad_le_one (M : Matrix ι ι ℂ) (hM1 : (1 - M).PosSemidef) (v : ι → ℂ) (hv : vnorm v = 1) :
    (star v ⬝ᵥ (M *ᵥ v)).re ≤ 1 := by
  have h := hM1.re_dotProduct_nonneg v
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, map_sub] at h
  simp only [RCLike.re_to_complex] at h
  have : (star v ⬝ᵥ v).re = 1 := by rw [← vn_sq_eq_re, hv]; norm_num
  linarith

end quad
section avgs

variable {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]

lemma avg_le (f g : α → ℝ) (h : ∀ a, f a ≤ g a) : avg f ≤ avg g := by
  unfold avg
  apply div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h a) (Nat.cast_nonneg _)

lemma avg_const (c : ℝ) : avg (fun _ : α => c) = c := by
  unfold avg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  field_simp

lemma avg_add (f g : α → ℝ) : avg (fun a => f a + g a) = avg f + avg g := by
  unfold avg; rw [Finset.sum_add_distrib, add_div]

lemma avg_mul (c : ℝ) (f : α → ℝ) : avg (fun a => c * f a) = c * avg f := by
  unfold avg; rw [← Finset.mul_sum, mul_div_assoc]

lemma avg_fsum {γ : Type} (s : Finset γ) (f : γ → α → ℝ) :
    avg (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, avg (f i) := by
  unfold avg; rw [Finset.sum_comm, Finset.sum_div]

lemma avg_comm (f : α → β → ℝ) : avg (fun a => avg (fun b => f a b)) = avg (fun b => avg (fun a => f a b)) := by
  unfold avg
  rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_comm]
  ring

lemma avg_le_sqrt (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) : avg f ≤ Real.sqrt (avg (fun a => f a ^ 2)) := by
  apply Real.le_sqrt_of_sq_le
  unfold avg
  have hc : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have h1 : (∑ a, f a) ^ 2 ≤ (Fintype.card α : ℝ) * ∑ a, f a ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : α => (1 : ℝ)) f
    simpa [Finset.card_univ] using this
  show ((∑ a, f a) / (Fintype.card α : ℝ)) ^ 2 ≤ (∑ a, f a ^ 2) / (Fintype.card α : ℝ)
  rw [div_pow, div_le_div_iff₀ (by positivity) hc]
  nlinarith

end avgs

lemma psd_sum {ι γ : Type} [Fintype ι] [DecidableEq ι] (s : Finset γ) (f : γ → Matrix ι ι ℂ)
    (hf : ∀ a ∈ s, (f a).PosSemidef) : (∑ a ∈ s, f a).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

lemma quad_sum {ι γ : Type} [Fintype ι] (s : Finset γ) (f : γ → Matrix ι ι ℂ) (v : ι → ℂ) :
    (star v ⬝ᵥ ((∑ a ∈ s, f a) *ᵥ v)).re = ∑ a ∈ s, (star v ⬝ᵥ (f a *ᵥ v)).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_mulVec, dotProduct_add,
      Complex.add_re, ih]

section avg2

/-- the abstract reprogramming identity -/
lemma avg_reprog {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (ev : X → Y) (upd : X → Y → X) (h1 : ∀ x y, ev (upd x y) = y)
    (h2 : ∀ x y y', upd (upd x y) y' = upd x y') (h3 : ∀ x, upd x (ev x) = x)
    (f : X → Y → ℝ) :
    avg (fun x => f x (ev x)) = avg (fun x => avg (fun y => f (upd x y) y)) := by
  classical
  have sum_upd : ∀ (G : X → ℝ) (w : Y),
      ∑ x, G (upd x w) = (Fintype.card Y : ℝ) * ∑ x ∈ Finset.univ.filter (fun x => ev x = w), G x := by
    intro G w
    rw [← Finset.sum_fiberwise Finset.univ ev]
    have hfib : ∀ v : Y, ∑ x ∈ Finset.univ.filter (fun x => ev x = v), G (upd x w) =
        ∑ x ∈ Finset.univ.filter (fun x => ev x = w), G x := by
      intro v
      apply Finset.sum_nbij' (fun x => upd x w) (fun x => upd x v)
      · intro x _
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact h1 x w
      · intro x _
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact h1 x v
      · intro x hx
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rw [h2, ← hx, h3]
      · intro x hx
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rw [h2, ← hx, h3]
      · intro x _; rfl
    simp only [hfib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold avg
  congr 1
  rw [← Finset.sum_div, Finset.sum_comm]
  have hW : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  simp only [fun w => sum_upd (fun x => f x w) w]
  rw [← Finset.mul_sum, mul_div_cancel_left₀ _ hW.ne']
  rw [← Finset.sum_fiberwise Finset.univ ev (fun x => f x (ev x))]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  rw [hx]

lemma avg_update {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α] (i : ι)
    (f : (ι → α) → ℝ) : avg f = avg (fun u => avg (fun v => f (Function.update u i v))) := by
  have := avg_reprog (X := ι → α) (Y := α) (fun u => u i) (fun u v => Function.update u i v)
    (fun u v => Function.update_self i v u)
    (fun u v v' => Function.update_idem _ _ _) (fun u => Function.update_eq_self i u)
    (fun u _ => f u)
  exact this

/-- the `L²` norm of a random vector -/
noncomputable def L2 {Ω ι : Type} [Fintype Ω] [Fintype ι] (g : Ω → ι → ℂ) : ℝ :=
  Real.sqrt (avg (fun ω => vnorm (g ω) ^ 2))

lemma L2_eq {Ω ι : Type} [Fintype Ω] [Nonempty Ω] [Fintype ι] (g : Ω → ι → ℂ) :
    L2 g = vnorm (fun p : Ω × ι => g p.1 p.2) / Real.sqrt (Fintype.card Ω) := by
  unfold L2 avg
  rw [Real.sqrt_div' _ (Nat.cast_nonneg _)]
  congr 1
  unfold vnorm
  congr 1
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro ω _
  show Real.sqrt (∑ i, ‖g ω i‖ ^ 2) ^ 2 = _
  rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]

lemma L2_nonneg {Ω ι : Type} [Fintype Ω] [Fintype ι] (g : Ω → ι → ℂ) : 0 ≤ L2 g :=
  Real.sqrt_nonneg _

lemma L2_add {Ω ι : Type} [Fintype Ω] [Nonempty Ω] [Fintype ι] (g h : Ω → ι → ℂ) :
    L2 (fun ω => g ω + h ω) ≤ L2 g + L2 h := by
  rw [L2_eq, L2_eq, L2_eq, ← add_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  have := vn_add_le (fun p : Ω × ι => g p.1 p.2) (fun p : Ω × ι => h p.1 p.2)
  exact this

lemma L2_sum {Ω ι γ : Type} [Fintype Ω] [Nonempty Ω] [Fintype ι] (s : Finset γ)
    (g : γ → Ω → ι → ℂ) : L2 (fun ω => ∑ c ∈ s, g c ω) ≤ ∑ c ∈ s, L2 (g c) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold L2 vnorm
    simp [avg]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    simp only [Finset.sum_insert ha]
    exact le_trans (L2_add _ _) (by linarith)

lemma L2_mono {Ω ι κ : Type} [Fintype Ω] [Fintype ι] [Fintype κ] (g : Ω → ι → ℂ)
    (h : Ω → κ → ℂ) (hgh : ∀ ω, vnorm (g ω) ≤ vnorm (h ω)) : L2 g ≤ L2 h := by
  unfold L2 avg
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro ω _
  exact pow_le_pow_left₀ (vn_nonneg _) (hgh ω) 2

lemma L2_le_of_sq {Ω ι : Type} [Fintype Ω] [Fintype ι] (g : Ω → ι → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (h : avg (fun ω => vnorm (g ω) ^ 2) ≤ B ^ 2) : L2 g ≤ B := by
  unfold L2
  rw [show B = Real.sqrt (B ^ 2) from (Real.sqrt_sq hB).symm]
  exact Real.sqrt_le_sqrt h

end avg2

section low

variable {n : ℕ}

lemma mask_vn_sq {ι : Type} [Fintype ι] (P : ι → Prop) [DecidablePred P] (v : ι → ℂ) :
    vnorm (mask P v) ^ 2 = ∑ y, if P y then ‖v y‖ ^ 2 else 0 := by
  rw [vn_sq]
  apply Finset.sum_congr rfl
  intro y _
  unfold mask
  split_ifs <;> simp

/-- list-one-wayness in Hilbert–Schmidt form, from Corollary 5.2 -/
lemma low {P Y : Type} [Fintype P] [DecidableEq P] [Fintype Y]
    (ψ : P → (Qb (Fin n) → ℂ)) (hψ1 : ∀ v, vnorm (ψ v) = 1) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : ∀ v v', v ≠ v' → ‖braket (ψ v) (ψ v')‖ ≤ ε) (m : ℕ) (hm1 : 1 ≤ m)
    (hit : P → Y → Prop) [∀ v, DecidablePred (hit v)]
    (hm : ∀ y, (Finset.univ.filter (fun v => hit v y)).card ≤ m)
    (L : Matrix Y (Qb (Fin n)) ℂ) :
    ∑ v, vnorm (mask (hit v) (L *ᵥ ψ v)) ^ 2 ≤
      (1 + ((m : ℝ) - 1) * ε) * ∑ x, vnorm (L *ᵥ ket x) ^ 2 := by
  classical
  simp only [mask_vn_sq]
  rw [Finset.sum_comm]
  have hrow : ∀ x, vnorm (L *ᵥ ket x) ^ 2 = ∑ y, ‖L y x‖ ^ 2 := by
    intro x
    rw [vn_sq]
    apply Finset.sum_congr rfl
    intro y _
    congr 2
    simp only [Matrix.mulVec, dotProduct, ket]
    rw [Finset.sum_eq_single x]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  simp only [hrow]
  rw [Finset.sum_comm (f := fun x y => ‖L y x‖ ^ 2), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  -- the row of `L` at `y`
  set ℓ : EuclideanSpace ℂ (Qb (Fin n)) := WithLp.toLp 2 (fun x => star (L y x)) with hℓ
  have hℓn : ‖ℓ‖ ^ 2 = ∑ x, ‖L y x‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    apply Finset.sum_congr rfl
    intro x _
    simp [hℓ]
  have hval : ∀ v, (L *ᵥ ψ v) y = inner ℂ ℓ (WithLp.toLp 2 (ψ v)) := by
    intro v
    simp only [Matrix.mulVec, dotProduct, hℓ, PiLp.inner_apply, RCLike.inner_apply, star_star]
    apply Finset.sum_congr rfl
    intro x _
    simp [mul_comm]
  set lst := Finset.univ.filter (fun v => hit v y) with hlst
  have hsum : (∑ v, if hit v y then ‖(L *ᵥ ψ v) y‖ ^ 2 else 0) =
      ∑ v ∈ lst, ‖inner ℂ ℓ (WithLp.toLp 2 (ψ v))‖ ^ 2 := by
    rw [hlst, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    rw [hval]
  rw [hsum, ← hℓn]
  by_cases hemp : lst.card = 0
  · rw [Finset.card_eq_zero.mp hemp, Finset.sum_empty]
    have : (0 : ℝ) ≤ 1 + ((m : ℝ) - 1) * ε := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      nlinarith
    positivity
  · have hc1 : 1 ≤ lst.card := Nat.one_le_iff_ne_zero.mpr hemp
    set e := lst.equivFin
    set φ : Fin lst.card → EuclideanSpace ℂ (Qb (Fin n)) := fun j => WithLp.toLp 2 (ψ (e.symm j))
    have hφ1 : ∀ j, ‖φ j‖ = 1 := by
      intro j
      rw [← hψ1 (e.symm j), vn_eq]
    have hφε : ∀ i j, i ≠ j → ‖inner ℂ (φ i) (φ j)‖ ≤ ε := by
      intro i j hij
      have hne : (e.symm i : P) ≠ e.symm j := by
        intro h
        exact hij (e.symm.injective (Subtype.ext h))
      have := hε _ _ hne
      convert this using 2
      simp only [φ, PiLp.inner_apply, RCLike.inner_apply, braket, dotProduct, Pi.star_apply]
      apply Finset.sum_congr rfl
      intro x _
      simp [mul_comm]
    have h52 := corollary_5_2 lst.card hc1 φ hφ1 ε hφε
    set Aop := ∑ j, InnerProductSpace.rankOne ℂ (φ j) (φ j)
    have hquad : (inner ℂ ℓ (Aop ℓ)).re = ∑ v ∈ lst, ‖inner ℂ ℓ (WithLp.toLp 2 (ψ v))‖ ^ 2 := by
      simp only [Aop, ContinuousLinearMap.coe_sum', Finset.sum_apply,
        InnerProductSpace.rankOne_apply, inner_sum, inner_smul_right]
      rw [Complex.re_sum]
      rw [← Finset.sum_coe_sort lst]
      symm
      apply Fintype.sum_equiv e
      intro v
      simp only [φ, Equiv.symm_apply_apply]
      have hc : inner ℂ (WithLp.toLp 2 (ψ ↑v) : EuclideanSpace ℂ (Qb (Fin n))) ℓ =
          starRingEnd ℂ (inner ℂ ℓ (WithLp.toLp 2 (ψ ↑v))) := (inner_conj_symm _ _).symm
      rw [hc, Complex.conj_mul']
      norm_cast
    rw [← hquad]
    have hle1 : (inner ℂ ℓ (Aop ℓ)).re ≤ ‖Aop‖ * ‖ℓ‖ ^ 2 := by
      calc (inner ℂ ℓ (Aop ℓ)).re ≤ ‖inner ℂ ℓ (Aop ℓ)‖ := Complex.re_le_norm _
        _ ≤ ‖ℓ‖ * ‖Aop ℓ‖ := norm_inner_le_norm _ _
        _ ≤ ‖ℓ‖ * (‖Aop‖ * ‖ℓ‖) := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ = ‖Aop‖ * ‖ℓ‖ ^ 2 := by ring
    have hcard : (lst.card : ℝ) ≤ m := by exact_mod_cast hm y
    have hle2 : ‖Aop‖ ≤ 1 + ((m : ℝ) - 1) * ε := by
      refine le_trans h52 ?_
      nlinarith
    calc (inner ℂ ℓ (Aop ℓ)).re ≤ ‖Aop‖ * ‖ℓ‖ ^ 2 := hle1
      _ ≤ (1 + ((m : ℝ) - 1) * ε) * ‖ℓ‖ ^ 2 := by gcongr

end low


section constr

variable {lam k : ℕ}

/-- candidate pairs `(a, x)` -/
abbrev PairT (k n : ℕ) := (Fin k → ZMod 2) × (Fin n → ZMod 2)

instance instDecInC (lam k : ℕ) (o : Option (Fin lam)) :
    DecidableEq ((constrSpec lam k).In o → ZMod 2) := by
  unfold constrSpec; exact @Fintype.decidablePiFintype _ _ (fun _ => inferInstance) (cIn.fintype lam k o)

def toPair {k n : ℕ} (g : (Fin k ⊕ Fin n) → ZMod 2) : PairT k n :=
  (fun j => g (Sum.inl j), fun j => g (Sum.inr j))

def pairIn {k n : ℕ} (q : PairT k n) : (Fin k ⊕ Fin n) → ZMod 2 := Sum.elim q.1 q.2

lemma toPair_eq_iff {k n : ℕ} (g : (Fin k ⊕ Fin n) → ZMod 2) (q : PairT k n) :
    toPair g = q ↔ g = pairIn q := by
  constructor
  · rintro rfl; funext i; cases i <;> rfl
  · rintro rfl; rfl

/-- the oracles with `H_i` reprogrammed at `u_i ↦ w_i` for `i ∈ X` -/
def HX (H : OracleFn (constrSpec lam k)) (u : Fin lam → PairT k (lam * k))
    (w : Fin lam → Fin lam → ZMod 2) (X : Finset (Fin lam)) : OracleFn (constrSpec lam k) :=
  fun o => match o with
    | none => H none
    | some i => if i ∈ X then Function.update (H (some i)) (pairIn (u i)) (w i) else H (some i)

/-- the `H`-query of a call: the copy and the queried pair -/
def hq {W : Type} (c : Call (constrSpec lam k) W) (x : Qb W) : Option (Fin lam × PairT k (lam * k)) :=
  match c with
  | ⟨none, _, _⟩ => none
  | ⟨some i, inW, _⟩ => some (i, toPair (fun q => x (inW q)))

/-- the `F`-query of a call: the queried tuple of pairs -/
def fq {W : Type} (c : Call (constrSpec lam k) W) (x : Qb W) : Option (Fin lam → PairT k (lam * k)) :=
  match c with
  | ⟨none, inW, _⟩ => some (fun i => toPair (fun q => x (inW (i, q))))
  | ⟨some _, _, _⟩ => none

lemma HX_agree (H : OracleFn (constrSpec lam k)) (u : Fin lam → PairT k (lam * k))
    (w : Fin lam → Fin lam → ZMod 2) (X : Finset (Fin lam)) (i : Fin lam) (hi : i ∉ X)
    {W : Type} (c : Call (constrSpec lam k) W) (x : Qb W) (hc : hq c x ≠ some (i, u i)) :
    HX H u w (insert i X) c.o (inp c x) = HX H u w X c.o (inp c x) := by
  rcases c with ⟨o, inW, outW⟩
  cases o with
  | none => rfl
  | some j =>
    by_cases hj : j = i
    · subst hj
      show (if j ∈ insert j X then Function.update (H (some j)) (pairIn (u j)) (w j) else H (some j))
          (fun q => x (inW q)) =
        (if j ∈ X then Function.update (H (some j)) (pairIn (u j)) (w j) else H (some j))
          (fun q => x (inW q))
      rw [if_pos (Finset.mem_insert_self j X), if_neg hi]
      apply Function.update_of_ne
      intro h
      apply hc
      show some (j, toPair (fun q => x (inW q))) = some (j, u j)
      have h2 : toPair (fun q => x (inW q)) = u j := (toPair_eq_iff _ _).mpr h
      simp only [h2]
    · show (if j ∈ insert i X then Function.update (H (some j)) (pairIn (u j)) (w j) else H (some j))
          (fun q => x (inW q)) =
        (if j ∈ X then Function.update (H (some j)) (pairIn (u j)) (w j) else H (some j))
          (fun q => x (inW q))
      simp only [Finset.mem_insert, hj, false_or]

lemma HX_upd_eq (H : OracleFn (constrSpec lam k)) (u : Fin lam → PairT k (lam * k))
    (w : Fin lam → Fin lam → ZMod 2) (X : Finset (Fin lam)) (i : Fin lam) (hi : i ∉ X)
    (v : PairT k (lam * k)) : HX H (Function.update u i v) w X = HX H u w X := by
  funext o
  cases o with
  | none => rfl
  | some j =>
    show (if j ∈ X then Function.update (H (some j)) (pairIn (Function.update u i v j)) (w j)
        else H (some j)) = (if j ∈ X then Function.update (H (some j)) (pairIn (u j)) (w j) else H (some j))
    by_cases hj : j ∈ X
    · have : j ≠ i := fun h => hi (h ▸ hj)
      rw [Function.update_of_ne this]
    · rw [if_neg hj, if_neg hj]

/-- some call of the layer queries `H_i` at `v` -/
def hitH {W : Type} (L : List (Call (constrSpec lam k) W)) (i : Fin lam) (v : PairT k (lam * k))
    (x : Qb W) : Prop := ∃ c ∈ L, hq c x = some (i, v)

instance {W : Type} (L : List (Call (constrSpec lam k) W)) (i : Fin lam) (v : PairT k (lam * k)) :
    DecidablePred (hitH L i v) := fun x => by unfold hitH; infer_instance

lemma hitH_card {W : Type} (L : List (Call (constrSpec lam k) W)) (i : Fin lam) (x : Qb W) :
    (Finset.univ.filter (fun v => hitH L i v x)).card ≤ L.length := by
  classical
  set f : Call (constrSpec lam k) W → Option (PairT k (lam * k)) :=
    fun c => (hq c x).bind (fun p => if p.1 = i then some p.2 else none)
  have hsub : Finset.univ.filter (fun v => hitH L i v x) ⊆ (L.filterMap f).toFinset := by
    intro v hv
    have hv' := (Finset.mem_filter.mp hv).2
    obtain ⟨c, hc, hcq⟩ := hv'
    rw [List.mem_toFinset, List.mem_filterMap]
    exact ⟨c, hc, by simp [f, hcq]⟩
  calc _ ≤ (L.filterMap f).toFinset.card := Finset.card_le_card hsub
    _ ≤ (L.filterMap f).length := List.toFinset_card_le _
    _ ≤ L.length := List.length_filterMap_le _ _

/-- the `F`-call `c` has `i`-th input pair `v` -/
def qF {W : Type} (c : Call (constrSpec lam k) W) (i : Fin lam) (v : PairT k (lam * k))
    (x : Qb W) : Prop := ∃ g, fq c x = some g ∧ g i = v

instance {W : Type} (c : Call (constrSpec lam k) W) (i : Fin lam) (v : PairT k (lam * k)) :
    DecidablePred (qF c i v) := fun x => by
  unfold qF
  cases h : fq c x with
  | none => exact isFalse (by simp)
  | some g => exact decidable_of_iff (g i = v) (by simp)

lemma qF_card {W : Type} (c : Call (constrSpec lam k) W) (i : Fin lam) (x : Qb W) :
    (Finset.univ.filter (fun v => qF c i v x)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  obtain ⟨g, hg, rfl⟩ := (Finset.mem_filter.mp ha).2
  obtain ⟨g', hg', rfl⟩ := (Finset.mem_filter.mp hb).2
  rw [hg] at hg'
  cases hg'
  rfl

/-- the `F`-input of a tuple of pairs -/
def FIn (u : Fin lam → PairT k (lam * k)) : (constrSpec lam k).In none → ZMod 2 :=
  fun p => pairIn (u p.1) p.2

/-- the oracles with `F` reprogrammed at the input `g` to the value `m` -/
def updF (H : OracleFn (constrSpec lam k)) (g : (constrSpec lam k).In none → ZMod 2)
    (m : (constrSpec lam k).Out none → ZMod 2) : OracleFn (constrSpec lam k) :=
  fun o => match o with
    | none => Function.update (H none) g m
    | some j => H (some j)

lemma updF_agree (H : OracleFn (constrSpec lam k)) (u : Fin lam → PairT k (lam * k))
    (m : (constrSpec lam k).Out none → ZMod 2) {W : Type} (c : Call (constrSpec lam k) W)
    (x : Qb W) (hc : fq c x ≠ some u) :
    updF H (FIn u) m c.o (inp c x) = H c.o (inp c x) := by
  rcases c with ⟨o, inW, outW⟩
  cases o with
  | none =>
    show Function.update (H none) (FIn u) m (fun q => x (inW q)) = H none (fun q => x (inW q))
    apply Function.update_of_ne
    intro h
    apply hc
    show some (fun i => toPair (fun q => x (inW (i, q)))) = some u
    congr 1
    funext i
    rw [toPair_eq_iff]
    funext q
    exact congrFun h (i, q)
  | some j => rfl

/-- some call of the layer queries `F` at the tuple `u` -/
def hitF {W : Type} (L : List (Call (constrSpec lam k) W)) (u : Fin lam → PairT k (lam * k))
    (x : Qb W) : Prop := ∃ c ∈ L, fq c x = some u

instance {W : Type} (L : List (Call (constrSpec lam k) W)) (u : Fin lam → PairT k (lam * k)) :
    DecidablePred (hitF L u) := fun x => by unfold hitF; infer_instance

end constr


section mob

lemma mobius {α M : Type} [DecidableEq α] [AddCommGroup M] [Module ℂ M] (g : Finset α → M) :
    ∀ (B C : Finset α), Disjoint C B →
      ∑ R ∈ B.powerset, ∑ R' ∈ R.powerset, ((-1 : ℂ) ^ (R \ R').card) • g (C ∪ R') = g (C ∪ B) := by
  intro B
  induction B using Finset.induction_on with
  | empty => intro C _; simp
  | insert b B0 hb ih =>
    intro C hCB
    rw [Finset.sum_powerset_insert hb]
    have hbC : b ∉ C := fun h => Finset.disjoint_left.mp hCB h (Finset.mem_insert_self b B0)
    have hC0 : Disjoint (insert b C) B0 := by
      rw [Finset.disjoint_insert_left]
      exact ⟨hb, Finset.disjoint_of_subset_right (Finset.subset_insert b B0) hCB⟩
    have key : ∀ R ∈ B0.powerset,
        ∑ R' ∈ (insert b R).powerset, ((-1 : ℂ) ^ (insert b R \ R').card) • g (C ∪ R') =
          -(∑ R' ∈ R.powerset, ((-1 : ℂ) ^ (R \ R').card) • g (C ∪ R')) +
          ∑ R' ∈ R.powerset, ((-1 : ℂ) ^ (R \ R').card) • g (insert b C ∪ R') := by
      intro R hR
      have hbR : b ∉ R := fun h => hb (Finset.mem_powerset.mp hR h)
      rw [Finset.sum_powerset_insert hbR, ← Finset.sum_neg_distrib]
      congr 1
      · apply Finset.sum_congr rfl
        intro R' hR'
        have hbR' : b ∉ R' := fun h => hbR (Finset.mem_powerset.mp hR' h)
        have e : insert b R \ R' = insert b (R \ R') := by
          rw [Finset.insert_sdiff_of_notMem _ hbR']
        rw [e, Finset.card_insert_of_notMem (fun h => hbR (Finset.mem_sdiff.mp h).1), pow_succ]
        simp
      · apply Finset.sum_congr rfl
        intro R' _
        rw [Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem hbR, Finset.union_insert,
          Finset.insert_union]
    rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_neg_distrib, add_neg_cancel_left,
      ih (insert b C) hC0, Finset.insert_union, Finset.union_insert]

lemma reindex {α M : Type} [Fintype α] [DecidableEq α] [AddCommMonoid M]
    (F : Finset α → Finset α → M) :
    ∑ S : Finset α, ∑ R ∈ S.powerset, F R S = ∑ S' : Finset α, ∑ R ∈ (S'ᶜ).powerset, F R (S' ∪ R) := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  apply Finset.sum_nbij' (fun p => (⟨p.1 \ p.2, p.2⟩ : (_ : Finset α) × Finset α))
    (fun p => (⟨p.1 ∪ p.2, p.2⟩ : (_ : Finset α) × Finset α))
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, Finset.mem_powerset, true_and] at hp ⊢
    rw [Finset.subset_compl_iff_disjoint_left]
    exact Finset.sdiff_disjoint
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, Finset.mem_powerset, true_and] at hp ⊢
    exact Finset.subset_union_right
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, Finset.mem_powerset, true_and] at hp
    rw [Finset.sdiff_union_of_subset hp]
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, Finset.mem_powerset, true_and] at hp
    rw [Finset.subset_compl_iff_disjoint_left] at hp
    rw [Finset.union_sdiff_cancel_right hp]
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_powerset, true_and] at hp
    simp only [Finset.sdiff_union_of_subset hp]

lemma vn_sum_le {ι γ : Type} [Fintype ι] (s : Finset γ) (f : γ → ι → ℂ) :
    vnorm (∑ c ∈ s, f c) ≤ ∑ c ∈ s, vnorm (f c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [vnorm]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (vn_add_le _ _) (by linarith)

lemma vn_smul {ι : Type} [Fintype ι] (c : ℂ) (v : ι → ℂ) : vnorm (c • v) = ‖c‖ * vnorm v := by
  simp only [vn_eq, WithLp.toLp_smul, norm_smul]

end mob

section copies

variable {lam k r : ℕ}

abbrev Pz (lam k : ℕ) := Qb (PzWire lam (lam * k))

variable (A : QAdv (constrSpec lam k) (Pz lam k) (ZMod 2) r)

def lay (s : ℕ) : List (Call (constrSpec lam k) (Fin A.q)) :=
  if h : s < r then A.layers ⟨s, h⟩ else []

def Uop (s : ℕ) : Matrix (Qb (Fin A.q)) (Qb (Fin A.q)) ℂ :=
  if h : s < r then A.U ⟨s, h⟩ else 1

lemma layerMat_nil {S : OracleSpec} {W : Type} [Fintype W] [DecidableEq W] (H : OracleFn S) :
    layerMat H ([] : List (Call S W)) = 1 := by
  ext y x
  by_cases h : y = x <;> simp [layerMat, layerFn, Matrix.one_apply, h]

lemma step_eq (H : OracleFn (constrSpec lam k)) (s : ℕ) :
    step A H s = Uop A s * layerMat H (lay A s) := by
  unfold step Uop lay
  split_ifs
  · rfl
  · rw [layerMat_nil, Matrix.one_mul]

lemma lay_wf (s : ℕ) : LayerWF (lay A s) := by
  unfold lay
  split_ifs
  · exact A.wf _
  · simp [LayerWF]

lemma Uop_unitary (s : ℕ) : Uop A s ∈ Matrix.unitaryGroup (Qb (Fin A.q)) ℂ := by
  unfold Uop
  split_ifs
  · exact A.unitary _
  · exact one_mem _

lemma lay_length (p : ℕ) (hA : A.WidthLE p) (s : ℕ) : (lay A s).length ≤ p := by
  unfold lay
  split_ifs
  · exact hA _
  · simp

/-- the round-`s` operator of the copies in `R` switching, those in `S \ R` reprogrammed -/
def Dl (H : OracleFn (constrSpec lam k)) (u : Fin lam → PairT k (lam * k))
    (w : Fin lam → Fin lam → ZMod 2) (s : ℕ) (R S : Finset (Fin lam)) :
    Matrix (Qb (Fin A.q)) (Qb (Fin A.q)) ℂ :=
  ∑ R' ∈ R.powerset, ((-1 : ℂ) ^ (R \ R').card) • layerMat (HX H u w ((S \ R) ∪ R')) (lay A s)

/-- the switch decomposition of the run -/
def DtM (H : OracleFn (constrSpec lam k)) (u : Fin lam → PairT k (lam * k))
    (w : Fin lam → Fin lam → ZMod 2) {β : Type} [Fintype β] (E0 : Matrix (Qb (Fin A.q)) β ℂ) :
    ℕ → Finset (Fin lam) → Matrix (Qb (Fin A.q)) β ℂ
  | 0, S => if S = ∅ then E0 else 0
  | s + 1, S => ∑ R ∈ S.powerset, Uop A s * Dl A H u w s R S * DtM H u w E0 s (S \ R)

lemma Dl_sum (H : OracleFn (constrSpec lam k)) (u : Fin lam → PairT k (lam * k))
    (w : Fin lam → Fin lam → ZMod 2) (s : ℕ) (S' : Finset (Fin lam)) :
    ∑ R ∈ (S'ᶜ).powerset, Dl A H u w s R (S' ∪ R) = layerMat (HX H u w Finset.univ) (lay A s) := by
  unfold Dl
  have : ∀ R ∈ (S'ᶜ).powerset, ∑ R' ∈ R.powerset, ((-1 : ℂ) ^ (R \ R').card) •
      layerMat (HX H u w (((S' ∪ R) \ R) ∪ R')) (lay A s) =
      ∑ R' ∈ R.powerset, ((-1 : ℂ) ^ (R \ R').card) • layerMat (HX H u w (S' ∪ R')) (lay A s) := by
    intro R hR
    have hd : Disjoint S' R := by
      rw [← Finset.subset_compl_iff_disjoint_left]
      exact Finset.mem_powerset.mp hR
    rw [Finset.union_sdiff_cancel_right hd]
  rw [Finset.sum_congr rfl this]
  rw [mobius (fun X => layerMat (HX H u w X) (lay A s)) (S'ᶜ) S' disjoint_compl_right,
    Finset.union_compl]

lemma DtM_sum (H : OracleFn (constrSpec lam k)) (u : Fin lam → PairT k (lam * k))
    (w : Fin lam → Fin lam → ZMod 2) {β : Type} [Fintype β] (E0 : Matrix (Qb (Fin A.q)) β ℂ) :
    ∀ s, ∑ S : Finset (Fin lam), DtM A H u w E0 s S = Pg (step A (HX H u w Finset.univ)) s * E0 := by
  intro s
  induction s with
  | zero =>
    simp only [DtM, Pg, Matrix.one_mul]
    rw [Finset.sum_ite_eq']
    simp
  | succ s ih =>
    simp only [DtM]
    rw [reindex (fun R S => Uop A s * Dl A H u w s R S * DtM A H u w E0 s (S \ R))]
    have : ∀ S' : Finset (Fin lam), ∑ R ∈ (S'ᶜ).powerset,
        Uop A s * Dl A H u w s R (S' ∪ R) * DtM A H u w E0 s ((S' ∪ R) \ R) =
        Uop A s * layerMat (HX H u w Finset.univ) (lay A s) * DtM A H u w E0 s S' := by
      intro S'
      have h2 : ∀ R ∈ (S'ᶜ).powerset, Uop A s * Dl A H u w s R (S' ∪ R) *
          DtM A H u w E0 s ((S' ∪ R) \ R) = Uop A s * Dl A H u w s R (S' ∪ R) * DtM A H u w E0 s S' := by
        intro R hR
        have hd : Disjoint S' R := by
          rw [← Finset.subset_compl_iff_disjoint_left]
          exact Finset.mem_powerset.mp hR
        rw [Finset.union_sdiff_cancel_right hd]
      rw [Finset.sum_congr rfl h2, ← Matrix.sum_mul, ← Matrix.mul_sum, Dl_sum]
    rw [Finset.sum_congr rfl (fun S' _ => this S'), ← Matrix.mul_sum, ih, Pg_succ, step_eq]
    simp only [Matrix.mul_assoc]

/-- every copy in `R` is hit at its hidden pair -/
def hitAll (R : Finset (Fin lam)) (u : Fin lam → PairT k (lam * k))
    (L : List (Call (constrSpec lam k) (Fin A.q))) (x : Qb (Fin A.q)) : Prop :=
  ∀ i ∈ R, hitH L i (u i) x

instance (R : Finset (Fin lam)) (u : Fin lam → PairT k (lam * k))
    (L : List (Call (constrSpec lam k) (Fin A.q))) : DecidablePred (hitAll A R u L) :=
  fun x => by unfold hitAll; infer_instance

lemma Dl_col_zero (H : OracleFn (constrSpec lam k)) (u : Fin lam → PairT k (lam * k))
    (w : Fin lam → Fin lam → ZMod 2) (s : ℕ) (R S : Finset (Fin lam)) (x : Qb (Fin A.q))
    (hx : ¬ hitAll A R u (lay A s) x) (y : Qb (Fin A.q)) : Dl A H u w s R S y x = 0 := by
  classical
  unfold hitAll at hx
  simp only [not_forall] at hx
  obtain ⟨i, hiR, hni⟩ := hx
  unfold Dl
  rw [Matrix.sum_apply]
  have hR : R = insert i (R.erase i) := (Finset.insert_erase hiR).symm
  have hi0 : i ∉ R.erase i := Finset.notMem_erase i R
  rw [hR, Finset.sum_powerset_insert hi0, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro R' hR'
  have hR'0 : R' ⊆ R.erase i := Finset.mem_powerset.mp hR'
  have hiR' : i ∉ R' := fun h => hi0 (hR'0 h)
  have hiX : i ∉ (insert i (R.erase i) \ insert i (R.erase i)) ∪ R' := by
    simp [hiR']
  -- the two oracles give the same layer at `x`
  have hagree : layerFn (HX H u w ((S \ insert i (R.erase i)) ∪ insert i R')) (lay A s) x =
      layerFn (HX H u w ((S \ insert i (R.erase i)) ∪ R')) (lay A s) x := by
    have hX : (S \ insert i (R.erase i)) ∪ insert i R' = insert i ((S \ insert i (R.erase i)) ∪ R') := by
      rw [Finset.union_insert]
    have hiX2 : i ∉ (S \ insert i (R.erase i)) ∪ R' := by
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert_self, not_true_eq_false,
        and_false, false_or]
      exact hiR'
    rw [hX]
    apply layerFn_agree _ _ (lay A s) (lay_wf A s) x
    intro c hc
    apply HX_agree H u w _ i hiX2 c x
    intro hcq
    exact hni ⟨c, hc, hcq⟩
  have hcard : (insert i (R.erase i) \ R').card = (insert i (R.erase i) \ insert i R').card + 1 := by
    rw [Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem hi0,
      Finset.insert_sdiff_of_notMem _ hiR', Finset.card_insert_of_notMem]
    intro h
    exact hi0 (Finset.mem_sdiff.mp h).1
  simp only [Matrix.smul_apply, layerMat, Matrix.of_apply, smul_eq_mul, hagree, hcard, pow_succ]
  ring

lemma Dl_mask (H : OracleFn (constrSpec lam k)) (u : Fin lam → PairT k (lam * k))
    (w : Fin lam → Fin lam → ZMod 2) (s : ℕ) (R S : Finset (Fin lam)) (v : Qb (Fin A.q) → ℂ) :
    Dl A H u w s R S *ᵥ v = Dl A H u w s R S *ᵥ mask (hitAll A R u (lay A s)) v := by
  funext y
  simp only [Matrix.mulVec, dotProduct, mask]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : hitAll A R u (lay A s) x
  · rw [if_pos hx]
  · rw [if_neg hx, Dl_col_zero A H u w s R S x hx y]; simp

lemma Dl_norm (H : OracleFn (constrSpec lam k)) (u : Fin lam → PairT k (lam * k))
    (w : Fin lam → Fin lam → ZMod 2) (s : ℕ) (R S : Finset (Fin lam)) (v : Qb (Fin A.q) → ℂ) :
    vnorm (Dl A H u w s R S *ᵥ v) ≤ 2 ^ R.card * vnorm (mask (hitAll A R u (lay A s)) v) := by
  rw [Dl_mask]
  set v' := mask (hitAll A R u (lay A s)) v
  unfold Dl
  rw [Matrix.sum_mulVec]
  refine le_trans (vn_sum_le _ _) ?_
  have : ∀ R' ∈ R.powerset, vnorm ((((-1 : ℂ) ^ (R \ R').card) •
      layerMat (HX H u w ((S \ R) ∪ R')) (lay A s)) *ᵥ v') = vnorm v' := by
    intro R' _
    rw [Matrix.smul_mulVec, vn_smul, vn_unitary _ (layerMat_unitary _ _ (lay_wf A s))]
    simp
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
  push_cast
  rfl

end copies


section tokens

variable {lam k : ℕ}

lemma asm_eq_iff {n : ℕ} (z : Fin lam → Fin lam → ZMod 2) (β : Fin lam → Fin n → ZMod 2) (c : ZMod 2)
    (ζ : Qb (PzWire lam n)) :
    pzAssemble z β c = ζ ↔ (∀ i, pzTag ζ i = z i) ∧ (∀ i, pzTok ζ i = β i) ∧ pzC ζ = c := by
  constructor
  · rintro rfl
    exact ⟨fun i => rfl, fun i => rfl, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    funext w
    rcases w with ⟨i, j | l⟩ | ⟨⟩
    · exact (congrFun (h1 i) j).symm
    · exact (congrFun (h2 i) l).symm
    · exact h3.symm

/-- the embedding of the token registers into the puzzle register with tags `z` and bit `c` -/
def Emat {n : ℕ} (z : Fin lam → Fin lam → ZMod 2) (c : ZMod 2) :
    Matrix (Qb (PzWire lam n)) (Fin lam → Qb (Fin n)) ℂ :=
  Matrix.of fun ζ β => if pzAssemble z β c = ζ then 1 else 0

lemma Emat_isom {n : ℕ} (z : Fin lam → Fin lam → ZMod 2) (c : ZMod 2) :
    (Emat (n := n) z c)ᴴ * (Emat (n := n) z c) = 1 := by
  ext β β'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Emat, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (pzAssemble z β c)]
  · by_cases h : β = β'
    · subst h; simp
    · have : pzAssemble z β' c ≠ pzAssemble z β c := by
        intro he
        apply h
        funext i
        have := ((asm_eq_iff z β' c _).mp he).2.1 i
        exact this
      simp [this, h]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-- `|z⟩ ⊗ (⊗ᵢ τᵢ) ⊗ |c⟩` as a puzzle-register vector -/
lemma puzzleVec_eq {n : ℕ} (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (lam * k) → ZMod 2))
    (H : OracleFn (constrSpec lam k)) (s : ZMod 2) (a : Fin lam → Fin k → ZMod 2)
    (x : Fin lam → Fin (lam * k) → ZMod 2) :
    puzzleVec enc H s a x = Emat (fun i => Hcall H i (a i) (x i)) (s + Fcall H a x) *ᵥ
      piKet (fun i => token enc (a i) (x i)) := by
  funext ζ
  simp only [puzzleVec, Matrix.mulVec, dotProduct, Emat, Matrix.of_apply, piKet]
  by_cases hz : (∀ i, pzTag ζ i = Hcall H i (a i) (x i)) ∧ pzC ζ = s + Fcall H a x
  · rw [Finset.sum_eq_single (fun i => pzTok ζ i)]
    · rw [if_pos ((asm_eq_iff _ _ _ ζ).mpr ⟨hz.1, fun i => rfl, hz.2⟩), one_mul, if_pos hz.2, mul_one]
      apply Finset.prod_congr rfl
      intro i _
      rw [if_pos (hz.1 i), one_mul]
    · intro b _ hb
      rw [if_neg, zero_mul]
      intro he
      apply hb
      funext i
      exact (((asm_eq_iff _ _ _ ζ).mp he).2.1 i).symm
    · simp
  · rw [Finset.sum_eq_zero]
    · rw [not_and_or] at hz
      rcases hz with hz | hz
      · push_neg at hz
        obtain ⟨i, hi⟩ := hz
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [if_neg hi, zero_mul]), zero_mul]
      · rw [if_neg hz, mul_zero]
    · intro b _
      rw [if_neg, zero_mul]
      intro he
      have := (asm_eq_iff _ _ _ ζ).mp he
      exact hz ⟨this.1, this.2.2⟩

lemma vn_piKet {n : ℕ} (τ : Fin lam → Qb (Fin n) → ℂ) (hτ : ∀ i, vnorm (τ i) = 1) :
    vnorm (piKet τ) = 1 := by
  have h2 : vnorm (piKet τ) ^ 2 = 1 := by
    rw [vn_sq]
    simp only [piKet, norm_prod]
    simp only [← Finset.prod_pow]
    rw [← Fintype.prod_sum (fun i y => ‖τ i y‖ ^ 2)]
    apply Finset.prod_eq_one
    intro i _
    rw [← vn_sq, hτ i, one_pow]
  have := vn_nonneg (piKet τ)
  nlinarith

lemma vn_ket {ι : Type} [Fintype ι] [DecidableEq ι] (y : ι) : vnorm (ket y) = 1 := by
  unfold vnorm ket
  rw [Finset.sum_eq_single y]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-- insertion of the `i`-th token -/
def Ins {n : ℕ} (τ : Fin lam → Qb (Fin n) → ℂ) (i : Fin lam) :
    Matrix (Fin lam → Qb (Fin n)) (Qb (Fin n)) ℂ :=
  Matrix.of fun β y => if β i = y then ∏ j ∈ Finset.univ.erase i, τ j (β j) else 0

lemma piKet_update {n : ℕ} (τ : Fin lam → Qb (Fin n) → ℂ) (i : Fin lam) (v : Qb (Fin n) → ℂ) :
    piKet (Function.update τ i v) = Ins τ i *ᵥ v := by
  funext β
  simp only [piKet, Matrix.mulVec, dotProduct, Ins, Matrix.of_apply]
  rw [Finset.sum_eq_single (β i)]
  · rw [if_pos rfl, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self, mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  · intro b _ hb
    rw [if_neg (Ne.symm hb), zero_mul]
  · simp

lemma Ins_update {n : ℕ} (τ : Fin lam → Qb (Fin n) → ℂ) (i : Fin lam) (v : Qb (Fin n) → ℂ) :
    Ins (Function.update τ i v) i = Ins τ i := by
  ext β y
  simp only [Ins, Matrix.of_apply]
  split_ifs
  · apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  · rfl

/-- tokens: the hidden-pair state on `T`, basis states elsewhere -/
def tokS {n : ℕ} (ψ : PairT k n → Qb (Fin n) → ℂ) (T : Finset (Fin lam))
    (u : Fin lam → PairT k n) (x : Fin lam → Qb (Fin n)) : Fin lam → Qb (Fin n) → ℂ :=
  fun i => if i ∈ T then ψ (u i) else ket (x i)

/-- the diagonal projector of a predicate -/
def maskM {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Prop) [DecidablePred P] : Matrix ι ι ℂ :=
  Matrix.diagonal fun y => if P y then 1 else 0

lemma maskM_mulVec {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Prop) [DecidablePred P]
    (v : ι → ℂ) : maskM P *ᵥ v = mask P v := by
  funext y
  simp only [maskM, Matrix.mulVec_diagonal, mask]
  split_ifs <;> simp

lemma vn_mask_le {ι : Type} [Fintype ι] (P : ι → Prop) [DecidablePred P] (v : ι → ℂ) :
    vnorm (mask P v) ≤ vnorm v := by
  unfold vnorm
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro y _
  unfold mask
  split_ifs <;> simp

lemma vn_mask_mono {ι : Type} [Fintype ι] (P Q : ι → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ y, P y → Q y) (v : ι → ℂ) : vnorm (mask P v) ≤ vnorm (mask Q v) := by
  unfold vnorm
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro y _
  unfold mask
  by_cases hP : P y
  · rw [if_pos hP, if_pos (hPQ y hP)]
  · rw [if_neg hP]; simp

lemma mask_mask {ι : Type} (P Q : ι → Prop) [DecidablePred P] [DecidablePred Q] (v : ι → ℂ) :
    mask P (mask Q v) = mask (fun y => P y ∧ Q y) v := by
  funext y
  unfold mask
  by_cases hP : P y <;> by_cases hQ : Q y <;> simp [hP, hQ]

lemma mask_sum {ι γ : Type} (P : ι → Prop) [DecidablePred P] (s : Finset γ) (f : γ → ι → ℂ) :
    mask P (∑ c ∈ s, f c) = ∑ c ∈ s, mask P (f c) := by
  funext y
  unfold mask
  split_ifs <;> simp [Finset.sum_apply, *]

end tokens

section avgs3

lemma avg_prod {α β : Type} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    avg f = avg (fun a => avg (fun b => f (a, b))) := by
  unfold avg
  rw [Fintype.card_prod, Fintype.sum_prod_type, ← Finset.sum_div, Nat.cast_mul, div_div, mul_comm]

lemma card_pairT (k n : ℕ) : (Fintype.card (PairT k n) : ℝ) = 2 ^ k * 2 ^ n := by
  simp [PairT, Fintype.card_prod, Fintype.card_fun, ZMod.card]

lemma card_qb (n : ℕ) : (Fintype.card (Qb (Fin n)) : ℝ) = 2 ^ n := by
  simp [Qb, Fintype.card_fun, ZMod.card]

lemma L2_le_mul {Ω ι κ : Type} [Fintype Ω] [Fintype ι] [Fintype κ] (g : Ω → ι → ℂ)
    (h : Ω → κ → ℂ) (K : ℝ) (hK : 0 ≤ K) (hgh : ∀ ω, vnorm (g ω) ≤ K * vnorm (h ω)) :
    L2 g ≤ K * L2 h := by
  unfold L2
  rw [show K = Real.sqrt (K ^ 2) from (Real.sqrt_sq hK).symm, ← Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  unfold avg
  rw [mul_div_assoc', Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro ω _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (vn_nonneg _) (hgh ω) 2

end avgs3

section seqlow

variable {lam k n : ℕ}

/-- one application of list-one-wayness, averaged -/
lemma low_avg {Y : Type} [Fintype Y] (ψ : PairT k n → Qb (Fin n) → ℂ)
    (hψ1 : ∀ v, vnorm (ψ v) = 1) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : ∀ v v', v ≠ v' → ‖braket (ψ v) (ψ v')‖ ≤ ε) (m : ℕ) (hm1 : 1 ≤ m)
    (hit : PairT k n → Y → Prop) [∀ v, DecidablePred (hit v)]
    (hm : ∀ y, (Finset.univ.filter (fun v => hit v y)).card ≤ m) (i : Fin lam)
    (L : (Fin lam → PairT k n) → (Fin lam → Qb (Fin n)) → Matrix Y (Qb (Fin n)) ℂ)
    (hL : ∀ u x v y, L (Function.update u i v) (Function.update x i y) = L u x) :
    avg (fun ω : (Fin lam → PairT k n) × (Fin lam → Qb (Fin n)) =>
        vnorm (mask (hit (ω.1 i)) (L ω.1 ω.2 *ᵥ ψ (ω.1 i))) ^ 2) ≤
      (1 + ((m : ℝ) - 1) * ε) / 2 ^ k *
        avg (fun ω : (Fin lam → PairT k n) × (Fin lam → Qb (Fin n)) =>
          vnorm (L ω.1 ω.2 *ᵥ ket (ω.2 i)) ^ 2) := by
  classical
  set c := (1 + ((m : ℝ) - 1) * ε) / 2 ^ k with hc
  have hc0 : 0 ≤ c := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have : 0 ≤ 1 + ((m : ℝ) - 1) * ε := by nlinarith
    positivity
  -- the one-copy bound for fixed `u`, `x`
  have hone : ∀ u x, avg (fun v : PairT k n => vnorm (mask (hit v) (L u x *ᵥ ψ v)) ^ 2) ≤
      c * avg (fun y : Qb (Fin n) => vnorm (L u x *ᵥ ket y) ^ 2) := by
    intro u x
    have h := low ψ hψ1 ε hε0 hε m hm1 hit hm (L u x)
    unfold avg
    rw [card_pairT, card_qb, hc]
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    rw [div_le_iff₀ (by positivity)]
    calc ∑ v, vnorm (mask (hit v) (L u x *ᵥ ψ v)) ^ 2
        ≤ (1 + ((m : ℝ) - 1) * ε) * ∑ y, vnorm (L u x *ᵥ ket y) ^ 2 := h
      _ = (1 + ((m : ℝ) - 1) * ε) / 2 ^ k * ((∑ y, vnorm (L u x *ᵥ ket y) ^ 2) / 2 ^ n) *
            (2 ^ k * 2 ^ n) := by field_simp
  have hLx : ∀ u x y, L u (Function.update x i y) = L u x := by
    intro u x y
    have := hL u x (u i) y
    rwa [Function.update_eq_self] at this
  have hLu : ∀ u x v, L (Function.update u i v) x = L u x := by
    intro u x v
    have := hL u x v (x i)
    rwa [Function.update_eq_self] at this
  rw [avg_prod, avg_prod]
  calc avg (fun u => avg (fun x => vnorm (mask (hit (u i)) (L u x *ᵥ ψ (u i))) ^ 2))
      = avg (fun x => avg (fun u => vnorm (mask (hit (u i)) (L u x *ᵥ ψ (u i))) ^ 2)) := avg_comm _
    _ = avg (fun x => avg (fun u => avg (fun v : PairT k n =>
          vnorm (mask (hit v) (L u x *ᵥ ψ v)) ^ 2))) := by
        congr 1; funext x
        rw [avg_update i]
        congr 1; funext u; congr 1; funext v
        rw [hLu, Function.update_self]
    _ ≤ avg (fun x => avg (fun u => c * avg (fun y : Qb (Fin n) =>
          vnorm (L u (Function.update x i y) *ᵥ ket ((Function.update x i y) i)) ^ 2))) := by
        apply avg_le; intro x
        apply avg_le; intro u
        refine le_trans (hone u x) (le_of_eq ?_)
        congr 1; congr 1; funext y
        rw [hLx, Function.update_self]
    _ = avg (fun u => avg (fun x => c * avg (fun y : Qb (Fin n) =>
          vnorm (L u (Function.update x i y) *ᵥ ket ((Function.update x i y) i)) ^ 2))) :=
        avg_comm _
    _ = avg (fun u => c * avg (fun x => vnorm (L u x *ᵥ ket (x i)) ^ 2)) := by
        congr 1; funext u
        rw [avg_mul, ← avg_update i (fun x => vnorm (L u x *ᵥ ket (x i)) ^ 2)]
    _ = c * avg (fun u => avg (fun x => vnorm (L u x *ᵥ ket (x i)) ^ 2)) := avg_mul _ _

end seqlow


lemma sqrt_pow' (a : ℝ) (ha : 0 ≤ a) (m : ℕ) : Real.sqrt (a ^ m) = Real.sqrt a ^ m := by
  rw [show a ^ m = (Real.sqrt a ^ m) ^ 2 by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt ha]]
  exact Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) _)

lemma mask_congr {ι : Type} (P Q : ι → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ y, P y ↔ Q y) (v : ι → ℂ) : mask P v = mask Q v := by
  funext y
  unfold mask
  by_cases h : P y
  · rw [if_pos h, if_pos ((hPQ y).mp h)]
  · rw [if_neg h, if_neg (fun hq => h ((hPQ y).mpr hq))]

lemma maskM_congr {ι : Type} [Fintype ι] [DecidableEq ι] (P Q : ι → Prop) [DecidablePred P]
    [DecidablePred Q] (hPQ : ∀ y, P y ↔ Q y) : maskM P = maskM Q := by
  unfold maskM
  congr 1
  funext y
  by_cases h : P y
  · rw [if_pos h, if_pos ((hPQ y).mp h)]
  · rw [if_neg h, if_neg (fun hq => h ((hPQ y).mpr hq))]

lemma mask_all {ι : Type} (P : ι → Prop) [DecidablePred P] (hP : ∀ y, P y) (v : ι → ℂ) :
    mask P v = v := by
  funext y; unfold mask; rw [if_pos (hP y)]

section seqlow2

variable {lam k n : ℕ}

lemma seq_low {Y : Type} [Fintype Y] [DecidableEq Y] (ψ : PairT k n → Qb (Fin n) → ℂ)
    (hψ1 : ∀ v, vnorm (ψ v) = 1) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : ∀ v v', v ≠ v' → ‖braket (ψ v) (ψ v')‖ ≤ ε) (m : ℕ) (hm1 : 1 ≤ m)
    (hit : Fin lam → PairT k n → Y → Prop) [∀ i v, DecidablePred (hit i v)]
    (hm : ∀ i y, (Finset.univ.filter (fun v => hit i v y)).card ≤ m)
    (T : Finset (Fin lam))
    (Wop : (Fin lam → PairT k n) → Matrix Y (Fin lam → Qb (Fin n)) ℂ) :
    ∀ R : Finset (Fin lam), Disjoint T R → (∀ i ∈ R, ∀ u v, Wop (Function.update u i v) = Wop u) →
      avg (fun ω : (Fin lam → PairT k n) × (Fin lam → Qb (Fin n)) =>
        vnorm (mask (fun y => ∀ i ∈ R, hit i (ω.1 i) y)
          (Wop ω.1 *ᵥ piKet (tokS ψ (T ∪ R) ω.1 ω.2))) ^ 2) ≤
      ((1 + ((m : ℝ) - 1) * ε) / 2 ^ k) ^ R.card *
        avg (fun ω : (Fin lam → PairT k n) × (Fin lam → Qb (Fin n)) =>
          vnorm (Wop ω.1 *ᵥ piKet (tokS ψ T ω.1 ω.2)) ^ 2) := by
  classical
  set c := (1 + ((m : ℝ) - 1) * ε) / 2 ^ k with hc
  have hc0 : 0 ≤ c := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have : 0 ≤ 1 + ((m : ℝ) - 1) * ε := by nlinarith
    positivity
  intro R
  induction R using Finset.induction_on with
  | empty =>
    intro _ _
    simp only [Finset.card_empty, pow_zero, one_mul, Finset.union_empty]
    apply le_of_eq
    congr 1
    funext ω
    rw [mask_all _ (fun y => by simp)]
  | insert i R0 hi ih =>
    intro hTR hW
    have hiT : i ∉ T := fun h => Finset.disjoint_left.mp hTR h (Finset.mem_insert_self i R0)
    have hTR0 : Disjoint T R0 := Finset.disjoint_of_subset_right (Finset.subset_insert i R0) hTR
    have hW0 : ∀ j ∈ R0, ∀ u v, Wop (Function.update u j v) = Wop u :=
      fun j hj => hW j (Finset.mem_insert_of_mem hj)
    have hiTR : i ∉ T ∪ R0 := by simp [hiT, hi]
    let L : (Fin lam → PairT k n) → (Fin lam → Qb (Fin n)) → Matrix Y (Qb (Fin n)) ℂ :=
      fun u x => maskM (fun y => ∀ j ∈ R0, hit j (u j) y) * Wop u * Ins (tokS ψ (T ∪ R0) u x) i
    have htok : ∀ u x y, tokS ψ (T ∪ R0) (Function.update u i (u i)) (Function.update x i y) =
        Function.update (tokS ψ (T ∪ R0) u x) i (ket y) := by
      intro u x y
      funext j
      by_cases hj : j = i
      · subst hj
        simp only [tokS, Function.update_self, if_neg hiTR]
      · simp only [tokS, Function.update_of_ne hj]
    have hL : ∀ u x v y, L (Function.update u i v) (Function.update x i y) = L u x := by
      intro u x v y
      simp only [L]
      have h1 : maskM (fun y => ∀ j ∈ R0, hit j (Function.update u i v j) y) =
          maskM (fun y => ∀ j ∈ R0, hit j (u j) y) := by
        apply maskM_congr
        intro y'
        constructor
        · intro h j hj
          have := h j hj
          have hji : j ≠ i := fun e => hi (e ▸ hj)
          rwa [Function.update_of_ne hji] at this
        · intro h j hj
          have hji : j ≠ i := fun e => hi (e ▸ hj)
          rw [Function.update_of_ne hji]
          exact h j hj
      have h2 : tokS ψ (T ∪ R0) (Function.update u i v) (Function.update x i y) =
          Function.update (tokS ψ (T ∪ R0) u x) i (ket y) := by
        funext j
        by_cases hj : j = i
        · subst hj
          simp only [tokS, Function.update_self, if_neg hiTR]
        · simp only [tokS, Function.update_of_ne hj]
      rw [h1, hW i (Finset.mem_insert_self i R0), h2, Ins_update]
    have hupd : ∀ u x, tokS ψ (T ∪ insert i R0) u x =
        Function.update (tokS ψ (T ∪ R0) u x) i (ψ (u i)) := by
      intro u x
      funext j
      by_cases hj : j = i
      · subst hj
        simp [tokS]
      · simp only [tokS, Function.update_of_ne hj, Finset.mem_union, Finset.mem_insert, hj, false_or]
    have hLHS : ∀ u x, mask (fun y => ∀ j ∈ insert i R0, hit j (u j) y)
        (Wop u *ᵥ piKet (tokS ψ (T ∪ insert i R0) u x)) = mask (hit i (u i)) (L u x *ᵥ ψ (u i)) := by
      intro u x
      rw [hupd, piKet_update]
      simp only [L]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, maskM_mulVec, mask_mask]
      apply mask_congr
      intro y
      rw [Finset.forall_mem_insert]
    have hRHS : ∀ u x, L u x *ᵥ ket (x i) =
        mask (fun y => ∀ j ∈ R0, hit j (u j) y) (Wop u *ᵥ piKet (tokS ψ (T ∪ R0) u x)) := by
      intro u x
      simp only [L]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, maskM_mulVec, ← piKet_update]
      congr 3
      funext j
      by_cases hj : j = i
      · subst hj
        simp only [Function.update_self, tokS, if_neg hiTR]
      · rw [Function.update_of_ne hj]
    calc avg (fun ω : (Fin lam → PairT k n) × (Fin lam → Qb (Fin n)) =>
          vnorm (mask (fun y => ∀ j ∈ insert i R0, hit j (ω.1 j) y)
            (Wop ω.1 *ᵥ piKet (tokS ψ (T ∪ insert i R0) ω.1 ω.2))) ^ 2)
        = avg (fun ω : (Fin lam → PairT k n) × (Fin lam → Qb (Fin n)) =>
            vnorm (mask (hit i (ω.1 i)) (L ω.1 ω.2 *ᵥ ψ (ω.1 i))) ^ 2) := by
          congr 1; funext ω; rw [hLHS]
      _ ≤ c * avg (fun ω : (Fin lam → PairT k n) × (Fin lam → Qb (Fin n)) =>
            vnorm (L ω.1 ω.2 *ᵥ ket (ω.2 i)) ^ 2) :=
          low_avg ψ hψ1 ε hε0 hε m hm1 (hit i) (hm i) i L hL
      _ = c * avg (fun ω : (Fin lam → PairT k n) × (Fin lam → Qb (Fin n)) =>
            vnorm (mask (fun y => ∀ j ∈ R0, hit j (ω.1 j) y)
              (Wop ω.1 *ᵥ piKet (tokS ψ (T ∪ R0) ω.1 ω.2))) ^ 2) := by
          congr 2; funext ω; rw [hRHS]
      _ ≤ c * (c ^ R0.card * avg (fun ω : (Fin lam → PairT k n) × (Fin lam → Qb (Fin n)) =>
            vnorm (Wop ω.1 *ᵥ piKet (tokS ψ T ω.1 ω.2)) ^ 2)) :=
          mul_le_mul_of_nonneg_left (ih hTR0 hW0) hc0
      _ = c ^ (insert i R0).card * avg (fun ω : (Fin lam → PairT k n) × (Fin lam → Qb (Fin n)) =>
            vnorm (Wop ω.1 *ᵥ piKet (tokS ψ T ω.1 ω.2)) ^ 2) := by
          rw [Finset.card_insert_of_notMem hi, pow_succ]; ring

end seqlow2


section rec

variable {lam k r : ℕ} (A : QAdv (constrSpec lam k) (Pz lam k) (ZMod 2) r)

lemma Dl_upd (H : OracleFn (constrSpec lam k)) (u : Fin lam → PairT k (lam * k))
    (w : Fin lam → Fin lam → ZMod 2) (s : ℕ) (R S : Finset (Fin lam)) (hRS : R ⊆ S) (i : Fin lam)
    (hi : i ∉ S) (v : PairT k (lam * k)) :
    Dl A H (Function.update u i v) w s R S = Dl A H u w s R S := by
  unfold Dl
  apply Finset.sum_congr rfl
  intro R' hR'
  have : i ∉ (S \ R) ∪ R' := by
    simp only [Finset.mem_union, Finset.mem_sdiff, not_or, not_and, not_not]
    exact ⟨fun h => absurd h hi, fun h => hi (hRS (Finset.mem_powerset.mp hR' h))⟩
  rw [HX_upd_eq H u w _ i this v]

lemma DtM_upd (H : OracleFn (constrSpec lam k)) (u : Fin lam → PairT k (lam * k))
    (w : Fin lam → Fin lam → ZMod 2) {β : Type} [Fintype β] (E0 : Matrix (Qb (Fin A.q)) β ℂ)
    (i : Fin lam) (v : PairT k (lam * k)) :
    ∀ s S, i ∉ S → DtM A H (Function.update u i v) w E0 s S = DtM A H u w E0 s S := by
  intro s
  induction s with
  | zero => intro S _; rfl
  | succ s ih =>
    intro S hi
    simp only [DtM]
    apply Finset.sum_congr rfl
    intro R hR
    have hRS := Finset.mem_powerset.mp hR
    rw [Dl_upd A H u w s R S hRS i hi v, ih (S \ R) (fun h => hi (Finset.mem_sdiff.mp h).1)]

variable (ψ : PairT k (lam * k) → Qb (Fin (lam * k)) → ℂ) (hψ1 : ∀ v, vnorm (ψ v) = 1)
  (ε : ℝ) (hε0 : 0 ≤ ε) (hε : ∀ v v', v ≠ v' → ‖braket (ψ v) (ψ v')‖ ≤ ε)
  (p : ℕ) (hp1 : 1 ≤ p) (hA : A.WidthLE p)

include hψ1 hε0 hε hp1 hA in
lemma aa_bound (H : OracleFn (constrSpec lam k)) (w : Fin lam → Fin lam → ZMod 2) (cb : ZMod 2) :
    ∀ s S, L2 (fun ω : (Fin lam → PairT k (lam * k)) × (Fin lam → Qb (Fin (lam * k))) =>
      DtM A H ω.1 w (A.V * Emat (n := lam * k) w cb) s S *ᵥ piKet (tokS ψ S ω.1 ω.2)) ≤
      (2 * s * Real.sqrt ((1 + ((p : ℝ) - 1) * ε) / 2 ^ k)) ^ S.card := by
  classical
  set cc := (1 + ((p : ℝ) - 1) * ε) / 2 ^ k with hcc
  have hcc0 : 0 ≤ cc := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp1
    have : 0 ≤ 1 + ((p : ℝ) - 1) * ε := by nlinarith
    positivity
  set E0 := A.V * Emat (n := lam * k) w cb
  intro s
  induction s with
  | zero =>
    intro S
    by_cases hS : S = ∅
    · subst hS
      simp only [DtM, if_true, Finset.card_empty, pow_zero]
      apply L2_le_of_sq _ 1 zero_le_one
      rw [one_pow]
      apply le_of_eq
      have : ∀ ω : (Fin lam → PairT k (lam * k)) × (Fin lam → Qb (Fin (lam * k))),
          vnorm (E0 *ᵥ piKet (tokS ψ ∅ ω.1 ω.2)) ^ 2 = 1 := by
        intro ω
        rw [← Matrix.mulVec_mulVec, vn_isom _ A.isom, vn_isom _ (Emat_isom _ _), vn_piKet]
        · norm_num
        · intro i; simp only [tokS, Finset.notMem_empty, if_false]; exact vn_ket _
      simp only [this]
      unfold avg
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      have : (0 : ℝ) < Fintype.card ((Fin lam → PairT k (lam * k)) × (Fin lam → Qb (Fin (lam * k)))) := by
        exact_mod_cast Fintype.card_pos
      field_simp
    · simp only [DtM, if_neg hS, Matrix.zero_mulVec]
      have hc : S.card ≠ 0 := fun h => hS (Finset.card_eq_zero.mp h)
      rw [Nat.cast_zero, mul_zero, zero_mul, zero_pow hc]
      apply L2_le_of_sq _ 0 le_rfl
      simp [vnorm, avg]
  | succ s ih =>
    intro S
    have hexp : ∀ ω : (Fin lam → PairT k (lam * k)) × (Fin lam → Qb (Fin (lam * k))),
        DtM A H ω.1 w E0 (s + 1) S *ᵥ piKet (tokS ψ S ω.1 ω.2) =
        ∑ R ∈ S.powerset, Uop A s *ᵥ (Dl A H ω.1 w s R S *ᵥ
          (DtM A H ω.1 w E0 s (S \ R) *ᵥ piKet (tokS ψ S ω.1 ω.2))) := by
      intro ω
      simp only [DtM, Matrix.sum_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    simp only [hexp]
    refine le_trans (L2_sum _ _) ?_
    have hterm : ∀ R ∈ S.powerset,
        L2 (fun ω : (Fin lam → PairT k (lam * k)) × (Fin lam → Qb (Fin (lam * k))) =>
          Uop A s *ᵥ (Dl A H ω.1 w s R S *ᵥ (DtM A H ω.1 w E0 s (S \ R) *ᵥ
            piKet (tokS ψ S ω.1 ω.2)))) ≤
        (2 * Real.sqrt cc) ^ R.card * (2 * s * Real.sqrt cc) ^ (S \ R).card := by
      intro R hR
      have hRS := Finset.mem_powerset.mp hR
      -- the switching layer
      have h1 := L2_le_mul (fun ω : (Fin lam → PairT k (lam * k)) × (Fin lam → Qb (Fin (lam * k))) =>
          Uop A s *ᵥ (Dl A H ω.1 w s R S *ᵥ (DtM A H ω.1 w E0 s (S \ R) *ᵥ
            piKet (tokS ψ S ω.1 ω.2))))
        (fun ω => mask (fun y => ∀ i ∈ R, hitH (lay A s) i (ω.1 i) y)
          (DtM A H ω.1 w E0 s (S \ R) *ᵥ piKet (tokS ψ ((S \ R) ∪ R) ω.1 ω.2)))
        (2 ^ R.card) (by positivity) (by
          intro ω
          rw [vn_unitary _ (Uop_unitary A s), Finset.sdiff_union_of_subset hRS]
          refine le_trans (Dl_norm A H ω.1 w s R S _) (le_of_eq ?_)
          rw [mask_congr _ _ (fun y => Iff.rfl)]
          rfl)
      -- list-one-wayness for the switching copies
      have h2 := seq_low ψ hψ1 ε hε0 hε p hp1 (fun i v y => hitH (lay A s) i v y)
        (fun i y => le_trans (hitH_card (lay A s) i y) (lay_length A p hA s)) (S \ R)
        (fun u => DtM A H u w E0 s (S \ R)) R Finset.sdiff_disjoint
        (fun i hi u v => DtM_upd A H u w E0 i v s (S \ R) (fun h => (Finset.mem_sdiff.mp h).2 hi))
      have h3 : L2 (fun ω : (Fin lam → PairT k (lam * k)) × (Fin lam → Qb (Fin (lam * k))) =>
          mask (fun y => ∀ i ∈ R, hitH (lay A s) i (ω.1 i) y)
            (DtM A H ω.1 w E0 s (S \ R) *ᵥ piKet (tokS ψ ((S \ R) ∪ R) ω.1 ω.2))) ≤
          Real.sqrt cc ^ R.card * (2 * s * Real.sqrt cc) ^ (S \ R).card := by
        have hih := ih (S \ R)
        have hpos : 0 ≤ (2 * s * Real.sqrt cc) ^ (S \ R).card := by positivity
        apply L2_le_of_sq _ _ (by positivity)
        refine le_trans h2 ?_
        rw [mul_pow, ← pow_mul, mul_comm R.card 2, pow_mul, Real.sq_sqrt hcc0]
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hcc0 _)
        have hav : 0 ≤ avg (fun ω : (Fin lam → PairT k (lam * k)) × (Fin lam → Qb (Fin (lam * k))) =>
            vnorm (DtM A H ω.1 w E0 s (S \ R) *ᵥ piKet (tokS ψ (S \ R) ω.1 ω.2)) ^ 2) := by
          unfold avg; positivity
        have e : avg (fun ω : (Fin lam → PairT k (lam * k)) × (Fin lam → Qb (Fin (lam * k))) =>
            vnorm (DtM A H ω.1 w E0 s (S \ R) *ᵥ piKet (tokS ψ (S \ R) ω.1 ω.2)) ^ 2) =
            (L2 (fun ω : (Fin lam → PairT k (lam * k)) × (Fin lam → Qb (Fin (lam * k))) =>
              DtM A H ω.1 w E0 s (S \ R) *ᵥ piKet (tokS ψ (S \ R) ω.1 ω.2))) ^ 2 := by
          unfold L2; rw [Real.sq_sqrt hav]
        rw [e]
        exact pow_le_pow_left₀ (L2_nonneg _) hih 2
      calc _ ≤ 2 ^ R.card * _ := h1
        _ ≤ 2 ^ R.card * (Real.sqrt cc ^ R.card * (2 * s * Real.sqrt cc) ^ (S \ R).card) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = (2 * Real.sqrt cc) ^ R.card * (2 * s * Real.sqrt cc) ^ (S \ R).card := by
            rw [mul_pow]; ring
    refine le_trans (Finset.sum_le_sum hterm) (le_of_eq ?_)
    have hsum : ∀ R ∈ S.powerset, (2 * Real.sqrt cc) ^ R.card * (2 * s * Real.sqrt cc) ^ (S \ R).card =
        (2 * Real.sqrt cc) ^ S.card * ((1 : ℝ) ^ R.card * (s : ℝ) ^ (S.card - R.card)) := by
      intro R hR
      have hRS := Finset.mem_powerset.mp hR
      have e1 : (2 * (s : ℝ) * Real.sqrt cc) = (2 * Real.sqrt cc) * s := by ring
      rw [Finset.card_sdiff_of_subset hRS, e1, one_pow, one_mul, mul_pow (2 * Real.sqrt cc) (s : ℝ),
        ← mul_assoc, ← pow_add, Nat.add_sub_cancel' (Finset.card_le_card hRS)]
    rw [Finset.sum_congr rfl hsum, ← Finset.mul_sum, Finset.sum_pow_mul_eq_add_pow]
    push_cast
    rw [← mul_pow]
    congr 1
    ring

end rec


section hitF

variable {lam k r : ℕ} (A : QAdv (constrSpec lam k) (Pz lam k) (ZMod 2) r)
  (ψ : PairT k (lam * k) → Qb (Fin (lam * k)) → ℂ) (hψ1 : ∀ v, vnorm (ψ v) = 1)
  (ε : ℝ) (hε0 : 0 ≤ ε) (hε : ∀ v v', v ≠ v' → ‖braket (ψ v) (ψ v')‖ ≤ ε)
  (p : ℕ) (hp1 : 1 ≤ p) (hA : A.WidthLE p)

include hψ1 hε0 hε hp1 hA in
lemma hitF_bound (H : OracleFn (constrSpec lam k)) (w : Fin lam → Fin lam → ZMod 2) (cb : ZMod 2)
    (cF : Call (constrSpec lam k) (Fin A.q)) (t : ℕ) :
    L2 (fun ω : (Fin lam → PairT k (lam * k)) × (Fin lam → Qb (Fin (lam * k))) =>
      mask (fun y => ∀ i, qF cF i (ω.1 i) y)
        ((Pg (step A (HX H ω.1 w Finset.univ)) t * (A.V * Emat (n := lam * k) w cb)) *ᵥ
          piKet (tokS ψ Finset.univ ω.1 ω.2))) ≤
      (2 * t * Real.sqrt ((1 + ((p : ℝ) - 1) * ε) / 2 ^ k) + 1 / Real.sqrt (2 ^ k)) ^ lam := by
  classical
  set cc := (1 + ((p : ℝ) - 1) * ε) / 2 ^ k with hcc
  have hcc0 : 0 ≤ cc := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp1
    have : 0 ≤ 1 + ((p : ℝ) - 1) * ε := by nlinarith
    positivity
  set E0 := A.V * Emat (n := lam * k) w cb
  have hk : (0 : ℝ) ≤ 1 / 2 ^ k := by positivity
  have hexp : ∀ ω : (Fin lam → PairT k (lam * k)) × (Fin lam → Qb (Fin (lam * k))),
      mask (fun y => ∀ i, qF cF i (ω.1 i) y)
        ((Pg (step A (HX H ω.1 w Finset.univ)) t * E0) *ᵥ piKet (tokS ψ Finset.univ ω.1 ω.2)) =
      ∑ S : Finset (Fin lam), mask (fun y => ∀ i, qF cF i (ω.1 i) y)
        (DtM A H ω.1 w E0 t S *ᵥ piKet (tokS ψ Finset.univ ω.1 ω.2)) := by
    intro ω
    rw [← DtM_sum A H ω.1 w E0 t, Matrix.sum_mulVec, mask_sum]
  simp only [hexp]
  refine le_trans (L2_sum _ _) ?_
  have hterm : ∀ S : Finset (Fin lam),
      L2 (fun ω : (Fin lam → PairT k (lam * k)) × (Fin lam → Qb (Fin (lam * k))) =>
        mask (fun y => ∀ i, qF cF i (ω.1 i) y)
          (DtM A H ω.1 w E0 t S *ᵥ piKet (tokS ψ Finset.univ ω.1 ω.2))) ≤
      (2 * t * Real.sqrt cc) ^ S.card * (1 / Real.sqrt (2 ^ k)) ^ (lam - S.card) := by
    intro S
    set Wop : (Fin lam → PairT k (lam * k)) → Matrix (Qb (Fin A.q)) (Fin lam → Qb (Fin (lam * k))) ℂ :=
      fun u => maskM (fun y => ∀ i ∈ S, qF cF i (u i) y) * DtM A H u w E0 t S with hWop
    have hW : ∀ i ∈ Sᶜ, ∀ u v, Wop (Function.update u i v) = Wop u := by
      intro i hi u v
      have hiS : i ∉ S := Finset.mem_compl.mp hi
      simp only [hWop]
      rw [DtM_upd A H u w E0 i v t S hiS]
      congr 1
      apply maskM_congr
      intro y
      constructor
      · intro h j hj
        have := h j hj
        have hji : j ≠ i := fun e => hiS (e ▸ hj)
        rwa [Function.update_of_ne hji] at this
      · intro h j hj
        have hji : j ≠ i := fun e => hiS (e ▸ hj)
        rw [Function.update_of_ne hji]
        exact h j hj
    have h2 := seq_low ψ hψ1 ε hε0 hε 1 le_rfl (fun i v y => qF cF i v y)
      (fun i y => qF_card cF i y) S Wop Sᶜ disjoint_compl_right hW
    have hsplit : ∀ ω : (Fin lam → PairT k (lam * k)) × (Fin lam → Qb (Fin (lam * k))),
        mask (fun y => ∀ i, qF cF i (ω.1 i) y)
          (DtM A H ω.1 w E0 t S *ᵥ piKet (tokS ψ Finset.univ ω.1 ω.2)) =
        mask (fun y => ∀ i ∈ Sᶜ, qF cF i (ω.1 i) y) (Wop ω.1 *ᵥ piKet (tokS ψ (S ∪ Sᶜ) ω.1 ω.2)) := by
      intro ω
      simp only [hWop]
      rw [Finset.union_compl, ← Matrix.mulVec_mulVec, maskM_mulVec, mask_mask]
      apply mask_congr
      intro y
      constructor
      · intro h; exact ⟨fun i _ => h i, fun i _ => h i⟩
      · intro h i
        by_cases hi : i ∈ S
        · exact h.2 i hi
        · exact h.1 i (Finset.mem_compl.mpr hi)
    simp only [hsplit]
    have hav0 := aa_bound A ψ hψ1 ε hε0 hε p hp1 hA H w cb t S
    apply L2_le_of_sq _ _ (by positivity)
    refine le_trans h2 ?_
    simp only [Nat.cast_one, sub_self, zero_mul, add_zero]
    have hc : Sᶜ.card = lam - S.card := by rw [Finset.card_compl, Fintype.card_fin]
    rw [hc]
    have e3 : ((2 * t * Real.sqrt cc) ^ S.card * (1 / Real.sqrt (2 ^ k)) ^ (lam - S.card)) ^ 2 =
        (1 / 2 ^ k) ^ (lam - S.card) * ((2 * t * Real.sqrt cc) ^ S.card) ^ 2 := by
      rw [mul_pow, ← pow_mul ((1 / Real.sqrt (2 ^ k))), mul_comm (lam - S.card) 2, pow_mul, div_pow,
        one_pow, Real.sq_sqrt (by positivity), mul_comm]
    rw [e3]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hk _)
    have hle : avg (fun ω : (Fin lam → PairT k (lam * k)) × (Fin lam → Qb (Fin (lam * k))) =>
        vnorm (Wop ω.1 *ᵥ piKet (tokS ψ S ω.1 ω.2)) ^ 2) ≤
        (L2 (fun ω : (Fin lam → PairT k (lam * k)) × (Fin lam → Qb (Fin (lam * k))) =>
          DtM A H ω.1 w E0 t S *ᵥ piKet (tokS ψ S ω.1 ω.2))) ^ 2 := by
      unfold L2
      rw [Real.sq_sqrt (by unfold avg; positivity)]
      apply avg_le
      intro ω
      simp only [hWop]
      rw [← Matrix.mulVec_mulVec, maskM_mulVec]
      exact pow_le_pow_left₀ (vn_nonneg _) (vn_mask_le _ _) 2
    refine le_trans hle ?_
    exact pow_le_pow_left₀ (L2_nonneg _) hav0 2
  refine le_trans (Finset.sum_le_sum fun S _ => hterm S) (le_of_eq ?_)
  rw [← Finset.powerset_univ]
  have := Finset.sum_pow_mul_eq_add_pow (2 * (t : ℝ) * Real.sqrt cc) (1 / Real.sqrt (2 ^ k))
    (Finset.univ : Finset (Fin lam))
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact this

end hitF


section game

variable {lam k r : ℕ}

lemma vn_hadU {n : ℕ} (c : Fin n → ZMod 2) (x : Fin n → ZMod 2) : vnorm (hadU c *ᵥ ket x) = 1 := by
  set M : Fin n → Matrix (ZMod 2) (ZMod 2) ℂ := fun i => if c i = 1 then hadamard else 1 with hM
  have hcol : ∀ y, (hadU c *ᵥ ket x) y = ∏ i, M i (y i) (x i) := by
    intro y
    simp only [Matrix.mulVec, dotProduct, ket]
    rw [Finset.sum_eq_single x]
    · simp only [if_true, mul_one]; rfl
    · intro b _ hb; simp [hb]
    · simp
  have hone : ∀ i, ∑ b : ZMod 2, ‖M i b (x i)‖ ^ 2 = 1 := by
    intro i
    by_cases hci : c i = 1
    · have : ∀ b, ‖M i b (x i)‖ ^ 2 = 1 / 2 := by
        intro b
        simp only [hM, hci, if_true]
        have e : hadamard b (x i) = (if b * x i = 1 then (-1 : ℂ) else 1) / (Real.sqrt 2 : ℂ) := rfl
        rw [e, norm_div]
        have h1 : ‖(if b * x i = 1 then (-1 : ℂ) else 1)‖ = 1 := by split_ifs <;> simp
        rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), div_pow,
          Real.sq_sqrt (by norm_num)]
        norm_num
      simp only [this, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      norm_num
    · simp only [hM, hci, if_false, Matrix.one_apply]
      rw [Finset.sum_eq_single (x i)]
      · simp
      · intro b _ hb; simp [hb]
      · simp
  have h2 : vnorm (hadU c *ᵥ ket x) ^ 2 = 1 := by
    rw [vn_sq]
    simp only [hcol, norm_prod]
    simp only [← Finset.prod_pow]
    rw [← Fintype.prod_sum (fun i b => ‖M i b (x i)‖ ^ 2)]
    exact Finset.prod_eq_one (fun i _ => hone i)
  have := vn_nonneg (hadU c *ᵥ ket x)
  nlinarith

lemma avg_equiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℝ) :
    avg (fun a => f (e a)) = avg f := by
  unfold avg
  rw [Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e _ _ (fun a => rfl)

lemma avg_sqrt_le {α : Type} [Fintype α] [Nonempty α] (g : α → ℝ) (hg : ∀ a, 0 ≤ g a) :
    avg (fun a => Real.sqrt (g a)) ≤ Real.sqrt (avg g) := by
  have h := avg_le_sqrt (fun a => Real.sqrt (g a)) (fun a => Real.sqrt_nonneg _)
  simp only [Real.sq_sqrt (hg _)] at h
  exact h

lemma avg_nonneg {α : Type} [Fintype α] (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) : 0 ≤ avg f := by
  unfold avg
  exact div_nonneg (Finset.sum_nonneg fun a _ => hf a) (Nat.cast_nonneg _)

/-- the pairs of a sample `(a, x)` -/
def uOf (ax : (Fin lam → Fin k → ZMod 2) × (Fin lam → Fin (lam * k) → ZMod 2)) :
    Fin lam → PairT k (lam * k) := fun i => (ax.1 i, ax.2 i)

/-- the token of a pair -/
noncomputable def tokv (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (lam * k) → ZMod 2)) (v : PairT k (lam * k)) :
    Qb (Fin (lam * k)) → ℂ := token enc v.1 v.2

lemma tokv_unit (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (lam * k) → ZMod 2)) (v : PairT k (lam * k)) :
    vnorm (tokv enc v) = 1 := vn_hadU _ _

/-- the initial vector: tags `z`, tokens of `u`, bit `cb` -/
noncomputable def Zv (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (lam * k) → ZMod 2)) (z : Fin lam → Fin lam → ZMod 2)
    (cb : ZMod 2) (u : Fin lam → PairT k (lam * k)) : Pz lam k → ℂ :=
  Emat (n := lam * k) z cb *ᵥ piKet (fun i => tokv enc (u i))

lemma Zv_unit (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (lam * k) → ZMod 2)) (z : Fin lam → Fin lam → ZMod 2)
    (cb : ZMod 2) (u : Fin lam → PairT k (lam * k)) : vnorm (Zv enc z cb u) = 1 := by
  unfold Zv
  rw [vn_isom _ (Emat_isom _ _), vn_piKet _ (fun i => tokv_unit enc _)]

/-- the tags of the oracle at the pairs -/
def tagsOf (H : OracleFn (constrSpec lam k)) (u : Fin lam → PairT k (lam * k)) : Fin lam → Fin lam → ZMod 2 :=
  fun i => H (some i) (pairIn (u i))

lemma puzzleVec_Zv (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (lam * k) → ZMod 2))
    (H : OracleFn (constrSpec lam k)) (s : ZMod 2)
    (ax : (Fin lam → Fin k → ZMod 2) × (Fin lam → Fin (lam * k) → ZMod 2)) :
    puzzleVec enc H s ax.1 ax.2 = Zv enc (tagsOf H (uOf ax)) (s + H none (FIn (uOf ax)) ()) (uOf ax) := by
  rw [puzzleVec_eq (n := lam * k)]
  rfl

variable (A : QAdv (constrSpec lam k) (Pz lam k) (ZMod 2) r)

/-- the success value for a pure input -/
noncomputable def Fv (H : OracleFn (constrSpec lam k)) (ψ0 : Pz lam k → ℂ) (s : ZMod 2) : ℝ :=
  (star (A.runOp H *ᵥ ψ0) ⬝ᵥ (A.M s *ᵥ (A.runOp H *ᵥ ψ0))).re

lemma runOp_isom (H : OracleFn (constrSpec lam k)) (v : Pz lam k → ℂ) :
    vnorm (A.runOp H *ᵥ v) = vnorm v := by
  rw [runOp_eq, ← Matrix.mulVec_mulVec, vn_unitary _ (Pg_unitary _ (step_unitary A H) r), vn_isom _ A.isom]

lemma Fv_le_one (H : OracleFn (constrSpec lam k)) (ψ0 : Pz lam k → ℂ) (h : vnorm ψ0 = 1) (s : ZMod 2) :
    Fv A H ψ0 s ≤ 1 :=
  quad_le_one _ (one_sub_M_psd A s) _ (by rw [runOp_isom, h])

lemma outProb_avg (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (lam * k) → ZMod 2))
    (H : OracleFn (constrSpec lam k)) (s : ZMod 2) :
    A.outProb H (puzzleState enc H s) s =
      avg (fun ax : (Fin lam → Fin k → ZMod 2) × (Fin lam → Fin (lam * k) → ZMod 2) =>
        Fv A H (puzzleVec enc H s ax.1 ax.2) s) := by
  unfold QAdv.outProb puzzleState avg Fv
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  unfold probOf
  rw [Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
  set N := Fintype.card ((Fin lam → Fin k → ZMod 2) × (Fin lam → Fin (lam * k) → ZMod 2)) with hN
  have hsc : ((N : ℂ))⁻¹ = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hsc, Complex.re_ofReal_mul, Complex.re_sum, div_eq_inv_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro ax _
  have := probOf_conj (A.M s) (A.runOp H) (puzzleVec enc H s ax.1 ax.2)
  unfold probOf at this
  exact this

end game


section game2

variable {lam k r : ℕ}

instance instFtOutC (lam k : ℕ) (o : Option (Fin lam)) :
    Fintype ((constrSpec lam k).Out o → ZMod 2) := by
  unfold constrSpec; infer_instance

instance instNeOF (lam k : ℕ) : Nonempty (OracleFn (constrSpec lam k)) := ⟨fun _ _ _ => 0⟩

instance instNeOutF (lam k : ℕ) : Nonempty ((constrSpec lam k).Out none → ZMod 2) := ⟨fun _ => 0⟩

lemma reprogF (u : Fin lam → PairT k (lam * k))
    (f : OracleFn (constrSpec lam k) → ((constrSpec lam k).Out none → ZMod 2) → ℝ) :
    avg (fun H => f H (H none (FIn u))) = avg (fun H => avg (fun m => f (updF H (FIn u) m) m)) := by
  apply avg_reprog (fun H : OracleFn (constrSpec lam k) => H none (FIn u))
    (fun H m => updF H (FIn u) m)
  · intro H m
    show Function.update (H none) (FIn u) m (FIn u) = m
    exact Function.update_self _ _ _
  · intro H m m'
    funext o
    cases o with
    | none => exact Function.update_idem _ _ _
    | some j => rfl
  · intro H
    funext o
    cases o with
    | none => exact Function.update_eq_self _ _
    | some j => rfl

lemma reprogH (u : Fin lam → PairT k (lam * k))
    (f : OracleFn (constrSpec lam k) → (Fin lam → Fin lam → ZMod 2) → ℝ) :
    avg (fun H => f H (tagsOf H u)) = avg (fun H => avg (fun w => f (HX H u w Finset.univ) w)) := by
  apply avg_reprog (fun H : OracleFn (constrSpec lam k) => tagsOf H u)
    (fun H w => HX H u w Finset.univ)
  · intro H w
    funext i
    show (if i ∈ Finset.univ then Function.update (H (some i)) (pairIn (u i)) (w i) else H (some i))
      (pairIn (u i)) = w i
    rw [if_pos (Finset.mem_univ i)]
    exact Function.update_self _ _ _
  · intro H w w'
    funext o
    cases o with
    | none => rfl
    | some j =>
      show (if j ∈ Finset.univ then Function.update
          (if j ∈ Finset.univ then Function.update (H (some j)) (pairIn (u j)) (w j) else H (some j))
          (pairIn (u j)) (w' j) else _) =
        (if j ∈ Finset.univ then Function.update (H (some j)) (pairIn (u j)) (w' j) else H (some j))
      rw [if_pos (Finset.mem_univ j), if_pos (Finset.mem_univ j), if_pos (Finset.mem_univ j)]
      exact Function.update_idem _ _ _
  · intro H
    funext o
    cases o with
    | none => rfl
    | some j =>
      show (if j ∈ Finset.univ then Function.update (H (some j)) (pairIn (u j))
          (H (some j) (pairIn (u j))) else H (some j)) = H (some j)
      rw [if_pos (Finset.mem_univ j)]
      exact Function.update_eq_self _ _

variable (A : QAdv (constrSpec lam k) (Pz lam k) (ZMod 2) r)

lemma step_boundF (H : OracleFn (constrSpec lam k)) (u : Fin lam → PairT k (lam * k))
    (m : (constrSpec lam k).Out none → ZMod 2) (ψ0 : Pz lam k → ℂ) (hψ0 : vnorm ψ0 = 1)
    (s : ZMod 2) :
    Fv A (updF H (FIn u) m) ψ0 s ≤ Fv A H ψ0 s +
      2 * ∑ t ∈ Finset.range r, vnorm (mask (hitF (lay A t) u) (Pg (step A H) t *ᵥ (A.V *ᵥ ψ0))) := by
  set H₁ := updF H (FIn u) m
  have htd := td_bound (A.M s) (A.povm.1 s) (one_sub_M_psd A s) (A.runOp H₁ *ᵥ ψ0) (A.runOp H *ᵥ ψ0)
    (by rw [runOp_isom, hψ0]) (by rw [runOp_isom, hψ0])
  have hhyb := hybrid (step A H₁) (step A H) (step_unitary A H₁) (A.V *ᵥ ψ0) r
  have hterm : ∀ t ∈ Finset.range r, vnorm ((step A H₁ t - step A H t) *ᵥ
      (Pg (step A H) t *ᵥ (A.V *ᵥ ψ0))) ≤
      2 * vnorm (mask (hitF (lay A t) u) (Pg (step A H) t *ᵥ (A.V *ᵥ ψ0))) := by
    intro t _
    rw [step_eq, step_eq, ← Matrix.mul_sub, ← Matrix.mulVec_mulVec, vn_unitary _ (Uop_unitary A t)]
    apply layer_diff_gen H₁ H (lay A t) (lay_wf A t) (hitF (lay A t) u)
    intro x hx c hc
    apply updF_agree H u m c x
    intro hcq
    exact hx ⟨c, hc, hcq⟩
  have h1 : vnorm (A.runOp H₁ *ᵥ ψ0 - A.runOp H *ᵥ ψ0) ≤
      2 * ∑ t ∈ Finset.range r, vnorm (mask (hitF (lay A t) u) (Pg (step A H) t *ᵥ (A.V *ᵥ ψ0))) := by
    rw [runOp_eq, runOp_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Finset.mul_sum]
    exact le_trans hhyb (Finset.sum_le_sum hterm)
  have h2 := le_trans (le_abs_self _) htd
  unfold Fv
  linarith

lemma ideal_half (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (lam * k) → ZMod 2))
    (H : OracleFn (constrSpec lam k)) (z : Fin lam → Fin lam → ZMod 2) (u : Fin lam → PairT k (lam * k)) :
    avg (fun s : ZMod 2 => avg (fun m : (constrSpec lam k).Out none → ZMod 2 =>
      Fv A H (Zv enc z (s + m ()) u) s)) = 1 / 2 := by
  let e : ((constrSpec lam k).Out none → ZMod 2) ≃ ZMod 2 :=
    { toFun := fun m => m ()
      invFun := fun b _ => b
      left_inv := fun m => by funext x; cases x; rfl
      right_inv := fun b => rfl }
  have h1 : ∀ s : ZMod 2, avg (fun m : (constrSpec lam k).Out none → ZMod 2 =>
      Fv A H (Zv enc z (s + m ()) u) s) = avg (fun b : ZMod 2 => Fv A H (Zv enc z b u) s) := by
    intro s
    exact (avg_equiv e (fun b => Fv A H (Zv enc z (s + b) u) s)).trans
      (avg_equiv (Equiv.addLeft s) (fun b => Fv A H (Zv enc z b u) s))
  simp only [h1]
  rw [avg_comm]
  have h2 : ∀ b : ZMod 2, avg (fun s : ZMod 2 => Fv A H (Zv enc z b u) s) = 1 / 2 := by
    intro b
    unfold avg Fv
    rw [← Complex.re_sum]
    have : ∑ s : ZMod 2, star (A.runOp H *ᵥ Zv enc z b u) ⬝ᵥ (A.M s *ᵥ (A.runOp H *ᵥ Zv enc z b u)) =
        star (A.runOp H *ᵥ Zv enc z b u) ⬝ᵥ ((∑ s, A.M s) *ᵥ (A.runOp H *ᵥ Zv enc z b u)) := by
      rw [Matrix.sum_mulVec, dotProduct_sum]
    rw [this, A.povm.2, Matrix.one_mulVec, ← vn_sq_eq_re, runOp_isom, Zv_unit]
    simp [ZMod.card]
  simp only [h2]
  exact avg_const _

lemma jensen_step {α : Type} [Fintype α] [Nonempty α] (X Y : α → ℝ) (hXY : ∀ a, X a ≤ Real.sqrt (Y a))
    (hY : ∀ a, 0 ≤ Y a) : avg X ≤ Real.sqrt (avg Y) :=
  le_trans (avg_le _ _ hXY) (avg_sqrt_le Y hY)

/-- the security game, reduced to the query weights on the hidden tuple -/
lemma core1 (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (lam * k) → ZMod 2)) :
    secProb enc A ≤ 1 / 2 + 2 * ∑ t ∈ Finset.range r, Real.sqrt (
      avg (fun s : ZMod 2 => avg (fun ax : (Fin lam → Fin k → ZMod 2) × (Fin lam → Fin (lam * k) → ZMod 2) =>
        avg (fun H : OracleFn (constrSpec lam k) => avg (fun m : (constrSpec lam k).Out none → ZMod 2 =>
          vnorm (mask (hitF (lay A t) (uOf ax))
            (Pg (step A H) t *ᵥ (A.V *ᵥ Zv enc (tagsOf H (uOf ax)) (s + m ()) (uOf ax)))) ^ 2))))) := by
  classical
  set Q : ℕ → ZMod 2 → ((Fin lam → Fin k → ZMod 2) × (Fin lam → Fin (lam * k) → ZMod 2)) →
      OracleFn (constrSpec lam k) → ((constrSpec lam k).Out none → ZMod 2) → ℝ :=
    fun t s ax H m => vnorm (mask (hitF (lay A t) (uOf ax))
      (Pg (step A H) t *ᵥ (A.V *ᵥ Zv enc (tagsOf H (uOf ax)) (s + m ()) (uOf ax)))) with hQ
  have hstart : secProb enc A = avg (fun s : ZMod 2 =>
      avg (fun ax : (Fin lam → Fin k → ZMod 2) × (Fin lam → Fin (lam * k) → ZMod 2) =>
        avg (fun H : OracleFn (constrSpec lam k) => avg (fun m : (constrSpec lam k).Out none → ZMod 2 =>
          Fv A (updF H (FIn (uOf ax)) m) (Zv enc (tagsOf H (uOf ax)) (s + m ()) (uOf ax)) s)))) := by
    unfold secProb oracleAvg
    congr 1; funext s
    simp only [outProb_avg]
    rw [avg_comm]
    congr 1; funext ax
    simp only [puzzleVec_Zv]
    exact reprogF (uOf ax) (fun H y => Fv A H (Zv enc (tagsOf H (uOf ax)) (s + y ()) (uOf ax)) s)
  rw [hstart]
  have hle : ∀ s ax H m, Fv A (updF H (FIn (uOf ax)) m) (Zv enc (tagsOf H (uOf ax)) (s + m ()) (uOf ax)) s ≤
      Fv A H (Zv enc (tagsOf H (uOf ax)) (s + m ()) (uOf ax)) s + 2 * ∑ t ∈ Finset.range r, Q t s ax H m := by
    intro s ax H m
    exact step_boundF A H (uOf ax) m _ (Zv_unit _ _ _ _) s
  refine le_trans (avg_le _ _ fun s => avg_le _ _ fun ax => avg_le _ _ fun H => avg_le _ _ fun m =>
    hle s ax H m) ?_
  simp only [avg_add, avg_mul, avg_fsum]
  have hideal : avg (fun s : ZMod 2 =>
      avg (fun ax : (Fin lam → Fin k → ZMod 2) × (Fin lam → Fin (lam * k) → ZMod 2) =>
        avg (fun H : OracleFn (constrSpec lam k) => avg (fun m : (constrSpec lam k).Out none → ZMod 2 =>
          Fv A H (Zv enc (tagsOf H (uOf ax)) (s + m ()) (uOf ax)) s)))) = 1 / 2 := by
    rw [avg_comm]
    have : ∀ ax : (Fin lam → Fin k → ZMod 2) × (Fin lam → Fin (lam * k) → ZMod 2),
        avg (fun s : ZMod 2 => avg (fun H : OracleFn (constrSpec lam k) =>
          avg (fun m : (constrSpec lam k).Out none → ZMod 2 =>
            Fv A H (Zv enc (tagsOf H (uOf ax)) (s + m ()) (uOf ax)) s))) = 1 / 2 := by
      intro ax
      rw [avg_comm]
      simp only [ideal_half]
      exact avg_const _
    simp only [this]
    exact avg_const _
  rw [hideal]
  refine add_le_add le_rfl ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro t _
  apply jensen_step _ _ _ (fun s => avg_nonneg _ fun _ => avg_nonneg _ fun _ => avg_nonneg _ fun _ =>
    sq_nonneg _)
  intro s
  apply jensen_step _ _ _ (fun ax => avg_nonneg _ fun _ => avg_nonneg _ fun _ => sq_nonneg _)
  intro ax
  apply jensen_step _ _ _ (fun H => avg_nonneg _ fun _ => sq_nonneg _)
  intro H
  apply jensen_step _ _ _ (fun m => sq_nonneg _)
  intro m
  rw [Real.sqrt_sq (vn_nonneg _)]

end game2


section game3

variable {lam k r : ℕ}

lemma mask_or_sq {ι : Type} [Fintype ι] (P Q : ι → Prop) [DecidablePred P] [DecidablePred Q]
    (v : ι → ℂ) :
    vnorm (mask (fun y => P y ∨ Q y) v) ^ 2 ≤ vnorm (mask P v) ^ 2 + vnorm (mask Q v) ^ 2 := by
  rw [mask_vn_sq, mask_vn_sq, mask_vn_sq, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro y _
  by_cases hP : P y <;> by_cases hQ : Q y <;> simp [hP, hQ]

lemma avg_congr' {α : Type} [Fintype α] (f g : α → ℝ) (h : ∀ a, f a = g a) : avg f = avg g := by
  rw [funext h]

lemma tokS_univ {n : ℕ} (ψ : PairT k n → Qb (Fin n) → ℂ) (u : Fin lam → PairT k n)
    (x : Fin lam → Qb (Fin n)) : tokS ψ Finset.univ u x = fun i => ψ (u i) := by
  funext i; simp [tokS]

lemma hitF_split {W : Type} [Fintype W] [DecidableEq W] (L : List (Call (constrSpec lam k) W))
    (u : Fin lam → PairT k (lam * k)) (v : Qb W → ℂ) :
    vnorm (mask (hitF L u) v) ^ 2 ≤
      (L.map (fun c => vnorm (mask (fun y => ∀ i, qF c i (u i) y) v) ^ 2)).sum := by
  classical
  induction L with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    rw [mask_vn_sq]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro y _
    rw [if_neg]
    simp [hitF]
  | cons c L ih =>
    simp only [List.map_cons, List.sum_cons]
    have heq : mask (hitF (c :: L) u) v = mask (fun y => fq c y = some u ∨ hitF L u y) v := by
      apply mask_congr
      intro y
      simp [hitF]
    rw [heq]
    refine le_trans (mask_or_sq _ _ v) (add_le_add ?_ ih)
    apply pow_le_pow_left₀ (vn_nonneg _)
    apply vn_mask_mono
    intro y hy i
    exact ⟨u, hy, rfl⟩

variable (A : QAdv (constrSpec lam k) (Pz lam k) (ZMod 2) r)
  (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (lam * k) → ZMod 2))
  (ε : ℝ) (hε0 : 0 ≤ ε) (hε : ∀ v v', v ≠ v' → ‖braket (tokv enc v) (tokv enc v')‖ ≤ ε)
  (p : ℕ) (hp1 : 1 ≤ p) (hA : A.WidthLE p)

include hε0 hε hp1 hA in
lemma core2 (t : ℕ) :
    avg (fun s : ZMod 2 => avg (fun ax : (Fin lam → Fin k → ZMod 2) × (Fin lam → Fin (lam * k) → ZMod 2) =>
        avg (fun H : OracleFn (constrSpec lam k) => avg (fun m : (constrSpec lam k).Out none → ZMod 2 =>
          vnorm (mask (hitF (lay A t) (uOf ax))
            (Pg (step A H) t *ᵥ (A.V *ᵥ Zv enc (tagsOf H (uOf ax)) (s + m ()) (uOf ax)))) ^ 2)))) ≤
      p * ((2 * t * Real.sqrt ((1 + ((p : ℝ) - 1) * ε) / 2 ^ k) + 1 / Real.sqrt (2 ^ k)) ^ lam) ^ 2 := by
  classical
  set B := (2 * t * Real.sqrt ((1 + ((p : ℝ) - 1) * ε) / 2 ^ k) + 1 / Real.sqrt (2 ^ k)) ^ lam with hB
  have hB0 : 0 ≤ B := by positivity
  -- the bound for fixed oracle data
  have hfix : ∀ (H : OracleFn (constrSpec lam k)) (w : Fin lam → Fin lam → ZMod 2) (cb : ZMod 2),
      avg (fun u : Fin lam → PairT k (lam * k) =>
        vnorm (mask (hitF (lay A t) u) (Pg (step A (HX H u w Finset.univ)) t *ᵥ
          (A.V *ᵥ Zv enc w cb u))) ^ 2) ≤ p * B ^ 2 := by
    intro H w cb
    have hω : avg (fun u : Fin lam → PairT k (lam * k) =>
        vnorm (mask (hitF (lay A t) u) (Pg (step A (HX H u w Finset.univ)) t *ᵥ
          (A.V *ᵥ Zv enc w cb u))) ^ 2) =
        avg (fun ω : (Fin lam → PairT k (lam * k)) × (Fin lam → Qb (Fin (lam * k))) =>
          vnorm (mask (hitF (lay A t) ω.1) ((Pg (step A (HX H ω.1 w Finset.univ)) t *
            (A.V * Emat (n := lam * k) w cb)) *ᵥ piKet (tokS (tokv enc) Finset.univ ω.1 ω.2))) ^ 2) := by
      rw [avg_prod]
      apply avg_congr'
      intro u
      simp only [tokS_univ]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      exact (avg_const _).symm
    rw [hω]
    have hsplit : ∀ ω : (Fin lam → PairT k (lam * k)) × (Fin lam → Qb (Fin (lam * k))),
        vnorm (mask (hitF (lay A t) ω.1) ((Pg (step A (HX H ω.1 w Finset.univ)) t *
            (A.V * Emat (n := lam * k) w cb)) *ᵥ piKet (tokS (tokv enc) Finset.univ ω.1 ω.2))) ^ 2 ≤
        ((lay A t).map (fun c => vnorm (mask (fun y => ∀ i, qF c i (ω.1 i) y)
          ((Pg (step A (HX H ω.1 w Finset.univ)) t * (A.V * Emat (n := lam * k) w cb)) *ᵥ
            piKet (tokS (tokv enc) Finset.univ ω.1 ω.2))) ^ 2)).sum :=
      fun ω => hitF_split _ _ _
    refine le_trans (avg_le _ _ hsplit) ?_
    have hlist : ∀ (L : List (Call (constrSpec lam k) (Fin A.q))),
        avg (fun ω : (Fin lam → PairT k (lam * k)) × (Fin lam → Qb (Fin (lam * k))) =>
          (L.map (fun c => vnorm (mask (fun y => ∀ i, qF c i (ω.1 i) y)
            ((Pg (step A (HX H ω.1 w Finset.univ)) t * (A.V * Emat (n := lam * k) w cb)) *ᵥ
              piKet (tokS (tokv enc) Finset.univ ω.1 ω.2))) ^ 2)).sum) ≤ L.length * B ^ 2 := by
      intro L
      induction L with
      | nil => simp [avg]
      | cons c L ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        rw [avg_add]
        have hc := hitF_bound A (tokv enc) (tokv_unit enc) ε hε0 hε p hp1 hA H w cb c t
        have hc2 : avg (fun ω : (Fin lam → PairT k (lam * k)) × (Fin lam → Qb (Fin (lam * k))) =>
            vnorm (mask (fun y => ∀ i, qF c i (ω.1 i) y)
              ((Pg (step A (HX H ω.1 w Finset.univ)) t * (A.V * Emat (n := lam * k) w cb)) *ᵥ
                piKet (tokS (tokv enc) Finset.univ ω.1 ω.2))) ^ 2) ≤ B ^ 2 := by
          have hav : 0 ≤ avg (fun ω : (Fin lam → PairT k (lam * k)) × (Fin lam → Qb (Fin (lam * k))) =>
              vnorm (mask (fun y => ∀ i, qF c i (ω.1 i) y)
                ((Pg (step A (HX H ω.1 w Finset.univ)) t * (A.V * Emat (n := lam * k) w cb)) *ᵥ
                  piKet (tokS (tokv enc) Finset.univ ω.1 ω.2))) ^ 2) :=
            avg_nonneg _ fun _ => sq_nonneg _
          unfold L2 at hc
          rw [← Real.sq_sqrt hav]
          exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hc 2
        push_cast
        linarith
    refine le_trans (hlist (lay A t)) ?_
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact_mod_cast lay_length A p hA t
  -- reduce to the fixed bound
  set f : ZMod 2 → ((Fin lam → Fin k → ZMod 2) × (Fin lam → Fin (lam * k) → ZMod 2)) →
      OracleFn (constrSpec lam k) → ((constrSpec lam k).Out none → ZMod 2) → ℝ :=
    fun s ax H m => vnorm (mask (hitF (lay A t) (uOf ax))
      (Pg (step A H) t *ᵥ (A.V *ᵥ Zv enc (tagsOf H (uOf ax)) (s + m ()) (uOf ax)))) ^ 2 with hf
  have hsm : ∀ (s : ZMod 2) (m : (constrSpec lam k).Out none → ZMod 2),
      avg (fun ax : (Fin lam → Fin k → ZMod 2) × (Fin lam → Fin (lam * k) → ZMod 2) =>
        avg (fun H : OracleFn (constrSpec lam k) => f s ax H m)) ≤ p * B ^ 2 := by
    intro s m
    set g : ((Fin lam → Fin k → ZMod 2) × (Fin lam → Fin (lam * k) → ZMod 2)) →
        OracleFn (constrSpec lam k) → (Fin lam → Fin lam → ZMod 2) → ℝ :=
      fun ax H w => vnorm (mask (hitF (lay A t) (uOf ax))
        (Pg (step A (HX H (uOf ax) w Finset.univ)) t *ᵥ (A.V *ᵥ Zv enc w (s + m ()) (uOf ax)))) ^ 2
      with hg
    have h1 : ∀ ax, avg (fun H : OracleFn (constrSpec lam k) => f s ax H m) =
        avg (fun H : OracleFn (constrSpec lam k) => avg (fun w => g ax H w)) := by
      intro ax
      exact reprogH (uOf ax) (fun H z => vnorm (mask (hitF (lay A t) (uOf ax))
        (Pg (step A H) t *ᵥ (A.V *ᵥ Zv enc z (s + m ()) (uOf ax)))) ^ 2)
    let e : ((Fin lam → Fin k → ZMod 2) × (Fin lam → Fin (lam * k) → ZMod 2)) ≃
        (Fin lam → PairT k (lam * k)) := (Equiv.arrowProdEquivProdArrow _ _ _).symm
    calc avg (fun ax : (Fin lam → Fin k → ZMod 2) × (Fin lam → Fin (lam * k) → ZMod 2) =>
          avg (fun H : OracleFn (constrSpec lam k) => f s ax H m))
        = avg (fun ax : (Fin lam → Fin k → ZMod 2) × (Fin lam → Fin (lam * k) → ZMod 2) =>
            avg (fun H : OracleFn (constrSpec lam k) => avg (fun w => g ax H w))) := by
          exact avg_congr' _ _ h1
      _ = avg (fun H : OracleFn (constrSpec lam k) =>
            avg (fun ax : (Fin lam → Fin k → ZMod 2) × (Fin lam → Fin (lam * k) → ZMod 2) =>
              avg (fun w => g ax H w))) := avg_comm _
      _ = avg (fun H : OracleFn (constrSpec lam k) => avg (fun w : Fin lam → Fin lam → ZMod 2 =>
            avg (fun ax : (Fin lam → Fin k → ZMod 2) × (Fin lam → Fin (lam * k) → ZMod 2) =>
              g ax H w))) := by
          exact avg_congr' _ _ (fun H => avg_comm _)
      _ ≤ avg (fun _ : OracleFn (constrSpec lam k) => avg (fun _ : Fin lam → Fin lam → ZMod 2 =>
            (p : ℝ) * B ^ 2)) := by
          apply avg_le; intro H
          apply avg_le; intro w
          refine le_trans (le_of_eq ?_) (hfix H w (s + m ()))
          exact avg_equiv e (fun u => vnorm (mask (hitF (lay A t) u)
            (Pg (step A (HX H u w Finset.univ)) t *ᵥ (A.V *ᵥ Zv enc w (s + m ()) u))) ^ 2)
      _ = p * B ^ 2 := by rw [avg_const, avg_const]
  calc avg (fun s : ZMod 2 => avg (fun ax : (Fin lam → Fin k → ZMod 2) × (Fin lam → Fin (lam * k) → ZMod 2) =>
          avg (fun H : OracleFn (constrSpec lam k) => avg (fun m : (constrSpec lam k).Out none → ZMod 2 =>
            f s ax H m))))
      = avg (fun s : ZMod 2 => avg (fun ax : (Fin lam → Fin k → ZMod 2) × (Fin lam → Fin (lam * k) → ZMod 2) =>
          avg (fun m : (constrSpec lam k).Out none → ZMod 2 => avg (fun H : OracleFn (constrSpec lam k) =>
            f s ax H m)))) := by
        exact avg_congr' _ _ (fun s => avg_congr' _ _ (fun ax => avg_comm _))
    _ = avg (fun s : ZMod 2 => avg (fun m : (constrSpec lam k).Out none → ZMod 2 =>
          avg (fun ax : (Fin lam → Fin k → ZMod 2) × (Fin lam → Fin (lam * k) → ZMod 2) =>
            avg (fun H : OracleFn (constrSpec lam k) => f s ax H m)))) := by
        exact avg_congr' _ _ (fun s => avg_comm _)
    _ ≤ avg (fun _ : ZMod 2 => avg (fun _ : (constrSpec lam k).Out none → ZMod 2 => (p : ℝ) * B ^ 2)) :=
        avg_le _ _ (fun s => avg_le _ _ (fun m => hsm s m))
    _ = p * B ^ 2 := by rw [avg_const, avg_const]

end game3


section final1

variable {lam k r : ℕ}

lemma secProb_le_one (A : QAdv (constrSpec lam k) (Pz lam k) (ZMod 2) r)
    (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (lam * k) → ZMod 2)) : secProb enc A ≤ 1 := by
  unfold secProb oracleAvg
  refine le_trans (avg_le _ (fun _ => (1 : ℝ)) (fun s => ?_)) (le_of_eq (avg_const 1))
  refine le_trans (avg_le _ (fun _ => (1 : ℝ)) (fun H => ?_)) (le_of_eq (avg_const 1))
  rw [outProb_avg]
  refine le_trans (avg_le _ (fun _ => (1 : ℝ)) (fun ax => ?_)) (le_of_eq (avg_const 1))
  apply Fv_le_one
  rw [puzzleVec_Zv]
  exact Zv_unit _ _ _ _

lemma overlap_tok (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (lam * k) → ZMod 2))
    (hEnc : IsCodeEncoder enc lam) :
    ∀ v v' : PairT k (lam * k), v ≠ v' →
      ‖braket (tokv enc v) (tokv enc v')‖ ≤ (2 : ℝ) ^ (-(lam : ℝ) / 2) := by
  intro v v' hne
  have h := (eq_2 (LinearMap.range enc) hEnc.2).2.2
  apply h (enc v.1) (LinearMap.mem_range_self _ _) (enc v'.1) (LinearMap.mem_range_self _ _) v.2 v'.2
  intro he
  apply hne
  have h1 : enc v.1 = enc v'.1 := (Prod.mk.inj he).1
  have h2 : v.2 = v'.2 := (Prod.mk.inj he).2
  exact Prod.ext (hEnc.1 h1) h2

lemma sq_bound (t rr : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hba : b ≤ a) (ht : t + 1 ≤ rr)
    (hr : 2 * rr * a < 1) : (2 * t * a + b) ^ 2 ≤ b ^ 2 + 2 * rr * a := by
  have ht' : (t : ℝ) + 1 ≤ rr := by exact_mod_cast ht
  have h0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have e1 : (2 * t * a + b) ^ 2 ≤ 4 * t * a ^ 2 * (t + 1) + b ^ 2 := by
    nlinarith [mul_nonneg h0 ha, mul_le_mul_of_nonneg_left hba (mul_nonneg h0 ha)]
  have e2 : 4 * t * a ^ 2 * (t + 1) ≤ 4 * t * a ^ 2 * rr :=
    mul_le_mul_of_nonneg_left ht' (by positivity)
  have e3 : 4 * t * a ^ 2 * rr = (2 * t * a) * (2 * rr * a) := by ring
  have e4 : (2 * t * a) * (2 * rr * a) ≤ 2 * t * a := by
    have : 0 ≤ 2 * t * a := by positivity
    nlinarith
  have e5 : 2 * (t : ℝ) * a ≤ 2 * rr * a := by
    have : (t : ℝ) ≤ rr := by linarith
    nlinarith
  linarith

/-- the security bound for one value of the security parameter -/
lemma first_conj (A : QAdv (constrSpec lam k) (Pz lam k) (ZMod 2) r)
    (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (lam * k) → ZMod 2))
    (hEnc : 1 ≤ lam → IsCodeEncoder enc lam) (p : ℕ) (hp1 : 1 ≤ p) (hA : A.WidthLE p) :
    secProb enc A ≤ 1 / 2 + 2 * (r : ℝ) * Real.sqrt ((p : ℝ) *
      beta r p ((2 : ℝ) ^ (-(lam : ℝ) / 2)) ((2 : ℝ) ^ k) ^ lam) := by
  classical
  set ε : ℝ := (2 : ℝ) ^ (-(lam : ℝ) / 2) with hεdef
  set β := beta r p ε ((2 : ℝ) ^ k) with hβ
  have hε0 : 0 ≤ ε := by positivity
  have hp1' : (1 : ℝ) ≤ p := by exact_mod_cast hp1
  have hβ0 : 0 ≤ β := by
    rw [hβ]; unfold beta; positivity
  have hcore := core1 A enc
  by_cases hr0 : r = 0
  · subst hr0
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, Nat.cast_zero, zero_mul] at hcore ⊢
    exact hcore
  by_cases htriv : 1 / 2 ≤ 2 * (r : ℝ) * Real.sqrt ((p : ℝ) * β ^ lam)
  · have := secProb_le_one A enc
    linarith
  rw [not_le] at htriv
  have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
  have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  -- `β^λ < 1/16`
  have hsq : Real.sqrt ((p : ℝ) * β ^ lam) < 1 / 4 := by
    have : 2 * (r : ℝ) * Real.sqrt ((p : ℝ) * β ^ lam) ≥ 2 * Real.sqrt ((p : ℝ) * β ^ lam) := by
      have := Real.sqrt_nonneg ((p : ℝ) * β ^ lam)
      nlinarith
    linarith
  have hpb : (p : ℝ) * β ^ lam < 1 / 16 := by
    have h0 : 0 ≤ (p : ℝ) * β ^ lam := by positivity
    have := Real.sq_sqrt h0
    nlinarith [Real.sqrt_nonneg ((p : ℝ) * β ^ lam)]
  have hbl : β ^ lam < 1 := by
    have : β ^ lam ≤ (p : ℝ) * β ^ lam := by
      have := pow_nonneg hβ0 lam
      nlinarith
    linarith
  have hlam : 1 ≤ lam := by
    rcases Nat.eq_zero_or_pos lam with h | h
    · subst h; simp at hbl
    · exact h
  have hβ1 : β < 1 := by
    by_contra hc
    rw [not_lt] at hc
    have := one_le_pow₀ (n := lam) hc
    linarith
  set δ := (1 + ((p : ℝ) - 1) * ε) / 2 ^ k with hδ
  have hδ0 : 0 ≤ δ := by
    have : 0 ≤ ((p : ℝ) - 1) * ε := mul_nonneg (by linarith) hε0
    positivity
  have hβeq : β = 1 / 2 ^ k + 2 * r * Real.sqrt δ := by rw [hβ]; rfl
  have hrδ : 2 * (r : ℝ) * Real.sqrt δ < 1 := by
    have : 0 ≤ 1 / (2 : ℝ) ^ k := by positivity
    linarith
  have hov := overlap_tok enc (hEnc hlam)
  have hb : 1 / Real.sqrt (2 ^ k) ≤ Real.sqrt δ := by
    rw [show 1 / Real.sqrt (2 ^ k) = Real.sqrt (1 / 2 ^ k) by
      rw [Real.sqrt_div' _ (by positivity), Real.sqrt_one]]
    apply Real.sqrt_le_sqrt
    rw [hδ]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : 0 ≤ ((p : ℝ) - 1) * ε := mul_nonneg (by linarith) hε0
    linarith
  have hb2 : (1 / Real.sqrt (2 ^ k)) ^ 2 = 1 / (2 : ℝ) ^ k := by
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  refine le_trans hcore ?_
  apply add_le_add le_rfl
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hterm : ∀ t ∈ Finset.range r, Real.sqrt (
      avg (fun s : ZMod 2 => avg (fun ax : (Fin lam → Fin k → ZMod 2) × (Fin lam → Fin (lam * k) → ZMod 2) =>
        avg (fun H : OracleFn (constrSpec lam k) => avg (fun m : (constrSpec lam k).Out none → ZMod 2 =>
          vnorm (mask (hitF (lay A t) (uOf ax))
            (Pg (step A H) t *ᵥ (A.V *ᵥ Zv enc (tagsOf H (uOf ax)) (s + m ()) (uOf ax)))) ^ 2))))) ≤
      Real.sqrt ((p : ℝ) * β ^ lam) := by
    intro t ht
    have htr : t + 1 ≤ r := Finset.mem_range.mp ht
    apply Real.sqrt_le_sqrt
    refine le_trans (core2 A enc ε hε0 hov p hp1 hA t) ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← pow_mul, mul_comm lam 2, pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    have := sq_bound t r (Real.sqrt δ) (1 / Real.sqrt (2 ^ k)) (Real.sqrt_nonneg _) (by positivity) hb htr hrδ
    rw [hb2] at this
    rw [hβeq]
    exact this
  refine le_trans (Finset.sum_le_sum hterm) (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end final1


open Filter Topology PPADSIS.SubexpSIS

lemma kOf_facts (T : ℕ) (hT : 3 ≤ T) :
    (4 : ℝ) ≤ 2 ^ (kOf T) ∧ (T : ℝ) ≤ 4 * Real.sqrt (2 ^ (kOf T)) := by
  set m := Nat.log 2 (T + 1) with hm
  have hm2 : 2 ≤ m := by
    apply Nat.le_log_of_pow_le (by norm_num)
    omega
  have hk : kOf T = 2 * (m - 1) := by unfold kOf; rw [← hm]; omega
  have hlt : T + 1 < 2 ^ (m + 1) := by
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (T + 1)
    rw [← hm] at this
    exact this
  have hsq : Real.sqrt ((2 : ℝ) ^ (kOf T)) = 2 ^ (m - 1) := by
    rw [hk, pow_mul, show ((2 : ℝ) ^ 2) ^ (m - 1) = (2 ^ (m - 1)) ^ 2 by rw [← pow_mul, ← pow_mul, mul_comm]]
    exact Real.sqrt_sq (by positivity)
  constructor
  · rw [hk]
    have : 2 ≤ 2 * (m - 1) := by omega
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (2 * (m - 1)) := pow_le_pow_right₀ (by norm_num) this
  · rw [hsq]
    have h1 : (T : ℝ) + 1 < 2 ^ (m + 1) := by exact_mod_cast hlt
    have h2 : (2 : ℝ) ^ (m + 1) = 4 * 2 ^ (m - 1) := by
      rw [show m + 1 = (m - 1) + 2 by omega, pow_add]; norm_num; ring
    linarith

lemma rpow_neg_half (lam : ℕ) : (2 : ℝ) ^ (-(lam : ℝ) / 2) = 1 / Real.sqrt 2 ^ lam := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div,
    ← Real.rpow_neg (by norm_num)]
  congr 1
  ring

lemma negl_part (T p r : ℕ → ℕ) (hT3 : ∀ lam, 3 ≤ T lam) (hTpoly : PolyBounded T)
    (hp1 : ∀ lam, 1 ≤ p lam) (hppoly : PolyBounded p)
    (hr : Tendsto (fun lam => (r lam : ℝ) / (T lam : ℝ)) atTop (𝓝 0)) :
    Negligible (fun lam => 2 * (r lam : ℝ) * Real.sqrt ((p lam : ℝ) *
      beta (r lam) (p lam) ((2 : ℝ) ^ (-(lam : ℝ) / 2)) ((2 : ℝ) ^ kOf (T lam)) ^ lam)) := by
  constructor
  · intro lam
    positivity
  intro c hc
  obtain ⟨aT, haT⟩ := hTpoly
  obtain ⟨ap, hap⟩ := hppoly
  set C := ⌈c⌉₊ with hC
  set M := aT + ap + C with hM
  set K : ℝ := 2 * 2 ^ (aT + ap) with hK
  have hK0 : 0 < K := by positivity
  have hs2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hg := tendsto_pow_const_div_const_pow_of_one_lt M hs2
  have hev1 : ∀ᶠ lam : ℕ in atTop, (lam : ℝ) ^ M / Real.sqrt 2 ^ lam ≤ 1 / K :=
    hg.eventually (ge_mem_nhds (by positivity))
  have hev2 : ∀ᶠ lam : ℕ in atTop, (r lam : ℝ) / (T lam : ℝ) ≤ 1 / 64 :=
    hr.eventually (ge_mem_nhds (by norm_num))
  have hev3 : ∀ᶠ lam : ℕ in atTop, 2 ≤ lam := eventually_ge_atTop 2
  obtain ⟨lam₀, hlam₀⟩ := (hev1.and (hev2.and hev3)).exists_forall_of_atTop
  refine ⟨lam₀, fun lam hlam => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hlam₀ lam hlam
  -- abbreviations
  set N : ℝ := (2 : ℝ) ^ kOf (T lam) with hN
  set ε : ℝ := (2 : ℝ) ^ (-(lam : ℝ) / 2) with hε
  have hε' : ε = 1 / Real.sqrt 2 ^ lam := rpow_neg_half lam
  have hlam1 : (1 : ℝ) ≤ lam := by exact_mod_cast (le_trans (by norm_num) h3)
  have hlam2 : (2 : ℝ) ≤ lam := by exact_mod_cast h3
  have hs2l : 0 < Real.sqrt 2 ^ lam := by positivity
  obtain ⟨hN4, hTN⟩ := kOf_facts (T lam) (hT3 lam)
  have hT0 : (0 : ℝ) < T lam := by have := hT3 lam; positivity
  -- polynomial bounds
  have hpoly : ∀ a : ℕ, ((lam : ℝ) + 2) ^ a ≤ 2 ^ a * (lam : ℝ) ^ a := by
    intro a
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) a
  have hTb : (T lam : ℝ) ≤ 2 ^ aT * (lam : ℝ) ^ aT := by
    refine le_trans ?_ (hpoly aT)
    exact_mod_cast haT lam
  have hpb : (p lam : ℝ) ≤ 2 ^ ap * (lam : ℝ) ^ ap := by
    refine le_trans ?_ (hpoly ap)
    exact_mod_cast hap lam
  have hlamM : ∀ a, a ≤ M → (lam : ℝ) ^ a ≤ (lam : ℝ) ^ M := fun a ha =>
    pow_le_pow_right₀ hlam1 ha
  have hgM : (lam : ℝ) ^ M ≤ Real.sqrt 2 ^ lam / K := by
    rw [div_le_iff₀ hs2l] at h1
    rw [le_div_iff₀ hK0]
    have := mul_le_mul_of_nonneg_right h1 hK0.le
    calc (lam : ℝ) ^ M * K ≤ 1 / K * Real.sqrt 2 ^ lam * K := this
      _ = Real.sqrt 2 ^ lam := by field_simp
  -- `p ε ≤ 1`
  have hpe : (p lam : ℝ) * ε ≤ 1 := by
    rw [hε', mul_one_div, div_le_one hs2l]
    calc (p lam : ℝ) ≤ 2 ^ ap * (lam : ℝ) ^ ap := hpb
      _ ≤ 2 ^ (aT + ap) * (lam : ℝ) ^ M := by
          apply mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) (hlamM ap (by omega))
            (by positivity) (by positivity)
      _ ≤ 2 ^ (aT + ap) * (Real.sqrt 2 ^ lam / K) := mul_le_mul_of_nonneg_left hgM (by positivity)
      _ ≤ Real.sqrt 2 ^ lam := by
          rw [hK, mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
  -- `β ≤ 1/2`
  have hβ : beta (r lam) (p lam) ε N ≤ 1 / 2 := by
    unfold beta
    have hN0 : 0 < N := by positivity
    have ha : 1 / N ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hN0 (by norm_num)]; linarith
    have hε0 : 0 ≤ ε := by positivity
    have hnum : 1 + ((p lam : ℝ) - 1) * ε ≤ 2 := by nlinarith
    have hsqN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN0
    have hb : Real.sqrt ((1 + ((p lam : ℝ) - 1) * ε) / N) ≤ Real.sqrt 2 / Real.sqrt N := by
      rw [Real.sqrt_div' _ hN0.le]
      apply div_le_div_of_nonneg_right _ hsqN.le
      exact Real.sqrt_le_sqrt hnum
    have hrT : (r lam : ℝ) ≤ T lam / 64 := by
      rw [div_le_iff₀ hT0] at h2; linarith
    have hs2le : Real.sqrt 2 ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hc2 : 2 * (r lam : ℝ) * (Real.sqrt 2 / Real.sqrt N) ≤ 1 / 4 := by
      rw [mul_div_assoc', div_le_iff₀ hsqN]
      have : 2 * (r lam : ℝ) * Real.sqrt 2 ≤ 2 * (T lam / 64) * 2 := by
        apply mul_le_mul (by linarith) hs2le (Real.sqrt_nonneg _) (by positivity)
      nlinarith
    have hc3 : 2 * (r lam : ℝ) * Real.sqrt ((1 + ((p lam : ℝ) - 1) * ε) / N) ≤
        2 * (r lam : ℝ) * (Real.sqrt 2 / Real.sqrt N) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    linarith
  have hβ0 : 0 ≤ beta (r lam) (p lam) ε N := by unfold beta; positivity
  -- the bound
  have hβl : beta (r lam) (p lam) ε N ^ lam ≤ (1 / Real.sqrt 2 ^ lam) ^ 2 := by
    rw [div_pow, one_pow, ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
    rw [← _root_.one_div_pow]
    exact pow_le_pow_left₀ hβ0 hβ lam
  have hrT1 : (r lam : ℝ) ≤ T lam := by
    rw [div_le_iff₀ hT0] at h2; linarith
  have hν : 2 * (r lam : ℝ) * Real.sqrt ((p lam : ℝ) * beta (r lam) (p lam) ε N ^ lam) ≤
      2 * (T lam : ℝ) * (p lam : ℝ) * (1 / Real.sqrt 2 ^ lam) := by
    have hp1' : (1 : ℝ) ≤ p lam := by exact_mod_cast hp1 lam
    have e1 : Real.sqrt ((p lam : ℝ) * beta (r lam) (p lam) ε N ^ lam) ≤
        Real.sqrt ((p lam : ℝ) * (1 / Real.sqrt 2 ^ lam) ^ 2) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hβl (by positivity))
    have e2 : Real.sqrt ((p lam : ℝ) * (1 / Real.sqrt 2 ^ lam) ^ 2) =
        Real.sqrt (p lam) * (1 / Real.sqrt 2 ^ lam) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have e3 : Real.sqrt (p lam : ℝ) ≤ p lam := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    rw [e2] at e1
    calc 2 * (r lam : ℝ) * Real.sqrt ((p lam : ℝ) * beta (r lam) (p lam) ε N ^ lam)
        ≤ 2 * (r lam : ℝ) * (Real.sqrt (p lam) * (1 / Real.sqrt 2 ^ lam)) :=
          mul_le_mul_of_nonneg_left e1 (by positivity)
      _ ≤ 2 * (T lam : ℝ) * ((p lam : ℝ) * (1 / Real.sqrt 2 ^ lam)) := by
          apply mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right e3 (by positivity))
            (by positivity) (by positivity)
      _ = 2 * (T lam : ℝ) * (p lam : ℝ) * (1 / Real.sqrt 2 ^ lam) := by ring
  refine le_trans hν ?_
  -- compare with `λ^{-c}`
  have hcC : c ≤ C := Nat.le_ceil c
  have hlc : (lam : ℝ) ^ (-(C : ℝ)) ≤ (lam : ℝ) ^ (-c) :=
    Real.rpow_le_rpow_of_exponent_le hlam1 (by linarith)
  refine le_trans ?_ hlc
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  have hlC : 0 < (lam : ℝ) ^ C := by positivity
  rw [mul_one_div, div_le_iff₀ hs2l, inv_mul_eq_div, le_div_iff₀ hlC]
  calc 2 * (T lam : ℝ) * (p lam : ℝ) * (lam : ℝ) ^ C
      ≤ 2 * (2 ^ aT * (lam : ℝ) ^ aT) * (2 ^ ap * (lam : ℝ) ^ ap) * (lam : ℝ) ^ C := by
        gcongr
    _ = K * (lam : ℝ) ^ M := by
        rw [hK, hM, pow_add, pow_add, pow_add]; ring
    _ ≤ K * (Real.sqrt 2 ^ lam / K) := mul_le_mul_of_nonneg_left hgM hK0.le
    _ = Real.sqrt 2 ^ lam := by field_simp

end L56

open PPADSIS.SubexpSIS Filter Topology

theorem solution
    (Enc : (lam k : ℕ) → (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (lam * k) → ZMod 2))
    (hEnc : ∀ lam k, 1 ≤ lam → IsCodeEncoder (Enc lam k) lam)
    (T p r : ℕ → ℕ) (hT3 : ∀ lam, 3 ≤ T lam) (hTpoly : PolyBounded T)
    (hp1 : ∀ lam, 1 ≤ p lam) (hppoly : PolyBounded p)
    (hr : Tendsto (fun lam => (r lam : ℝ) / (T lam : ℝ)) atTop (𝓝 0)) :
    (∀ (lam : ℕ)
        (A : QAdv (constrSpec lam (kOf (T lam))) (Qb (PzWire lam (lam * kOf (T lam)))) (ZMod 2)
          (r lam)),
        A.WidthLE (p lam) →
          secProb (Enc lam (kOf (T lam))) A ≤
            1 / 2 + 2 * (r lam : ℝ) * Real.sqrt ((p lam : ℝ) *
              beta (r lam) (p lam) ((2 : ℝ) ^ (-(lam : ℝ) / 2)) ((2 : ℝ) ^ kOf (T lam)) ^ lam)) ∧
    Negligible (fun lam => 2 * (r lam : ℝ) * Real.sqrt ((p lam : ℝ) *
      beta (r lam) (p lam) ((2 : ℝ) ^ (-(lam : ℝ) / 2)) ((2 : ℝ) ^ kOf (T lam)) ^ lam)) := by
  refine ⟨fun lam A hA => ?_, L56.negl_part T p r hT3 hTpoly hp1 hppoly hr⟩
  exact L56.first_conj A (Enc lam (kOf (T lam))) (hEnc lam (kOf (T lam))) (p lam) (hp1 lam) hA
