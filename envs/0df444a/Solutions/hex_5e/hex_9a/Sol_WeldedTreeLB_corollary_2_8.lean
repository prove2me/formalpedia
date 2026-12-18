-- Prove2me | solution 1 for WeldedTreeLB.corollary_2_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:28:29.403897+00:00
-- url     : https://prove2.me/submissions/4f5dd38b-3e6d-4e9e-9e4b-afcbbf79d555

import Mathlib
import Definitions.hex_99.hex_b4.Def_WeldedTreeLB_Basic
import Definitions.hex_48.hex_7b.Def_WeldedTreeLB_CompPerm
import Definitions.hex_80.hex_74.Def_WeldedTreeLB_Injective
import Theorems.hex_4c.hex_b6.Thm_WeldedTreeLB_lemma_2_6

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

open WeldedTreeLB
open scoped ComplexConjugate

namespace L27

section Gen

variable {X : Type} [Fintype X] [DecidableEq X]

lemma ofMat_apply (A : Matrix X X ℂ) (v : Hil X) (i : X) :
    (ofMat A v) i = ∑ j, A i j * v j := by
  simp [ofMat, Matrix.mulVec, dotProduct]

lemma ofMat_entry (T : Op X) : ofMat (entry T) = T := by
  simp [ofMat, entry]

lemma entry_ofMat (A : Matrix X X ℂ) : entry (ofMat A) = A := by
  simp [ofMat, entry]

lemma apply_eq_sum (T : Op X) (v : Hil X) (i : X) : T v i = ∑ j, entry T i j * v j := by
  conv_lhs => rw [← ofMat_entry T]
  exact ofMat_apply _ _ _

lemma ket_apply (x y : X) : (ket x : Hil X) y = if y = x then 1 else 0 := by
  simp [ket, EuclideanSpace.single_apply]

lemma inner_ket_left (x : X) (w : Hil X) : inner ℂ (ket x) w = w x := by
  simp [ket, EuclideanSpace.inner_single_left]

lemma inner_eq_sum (v w : Hil X) : inner ℂ v w = ∑ j, conj (v j) * w j := by
  simp [PiLp.inner_apply, mul_comm]

lemma ketBra_apply (u v w : Hil X) : ketBra u v w = inner ℂ v w • u := by
  ext i
  simp only [ketBra, ofMat, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  rw [inner_eq_sum, PiLp.smul_apply, smul_eq_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.of_apply]
  simp [mul_comm, mul_left_comm, mul_assoc]

lemma diagProj_apply (S : X → Prop) [DecidablePred S] (v : Hil X) (i : X) :
    diagProj S v i = if S i then v i else 0 := by
  simp only [diagProj, ofMat, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]
  split_ifs <;> simp

lemma basisMap_apply (f : X → X) (v : Hil X) (i : X) :
    basisMap f v i = ∑ j, if i = f j then v j else 0 := by
  simp only [basisMap, ofMat, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i = f j <;> simp [h]

lemma basisMap_apply_invol (f : X → X) (hf : ∀ x, f (f x) = x) (v : Hil X) (i : X) :
    basisMap f v i = v (f i) := by
  rw [basisMap_apply, Finset.sum_eq_single (f i)]
  · rw [if_pos (hf i).symm]
  · intro j _ hj
    rw [if_neg]
    intro h
    exact hj (by rw [h, hf])
  · intro h; exact absurd (Finset.mem_univ _) h

lemma norm_sq_eq (v : Hil X) : ‖v‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := EuclideanSpace.norm_sq_eq v

lemma sum_apply_ofLp {ι : Type*} (s : Finset ι) (f : ι → Hil X) (x : X) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  rw [WithLp.ofLp_sum, Finset.sum_apply]

end Gen

section Reg

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

/-- The slice of a vector at a control value. -/
noncomputable def slice (v : Hil (C × D)) (c : C) : Hil D := WithLp.toLp 2 fun d => v (c, d)

lemma slice_apply (v : Hil (C × D)) (c : C) (d : D) : slice v c d = v (c, d) := rfl

lemma ctrl_apply (T : C → Op D) (v : Hil (C × D)) (c : C) (d : D) :
    ctrl T v (c, d) = T c (slice v c) d := by
  have h : ctrl T v (c, d) = ∑ j : C × D, (if c = j.1 then entry (T c) d j.2 else 0) * v j :=
    ofMat_apply _ _ _
  rw [h, Fintype.sum_prod_type, apply_eq_sum]
  rw [Finset.sum_eq_single c]
  · simp only [if_true, slice_apply]
  · intro c' _ hc'
    apply Finset.sum_eq_zero
    intro d' _
    rw [if_neg (Ne.symm hc'), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma onDb_apply (T : Op D) (v : Hil (C × D)) (c : C) (d : D) :
    onDb T v (c, d) = T (slice v c) d := by
  have h : onDb T v (c, d) = ∑ j : C × D, (if c = j.1 then entry T d j.2 else 0) * v j :=
    ofMat_apply _ _ _
  rw [h, Fintype.sum_prod_type, apply_eq_sum]
  rw [Finset.sum_eq_single c]
  · simp only [if_true, slice_apply]
  · intro c' _ hc'
    apply Finset.sum_eq_zero
    intro d' _
    rw [if_neg (Ne.symm hc'), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma norm_sq_prod (v : Hil (C × D)) : ‖v‖ ^ 2 = ∑ c, ‖slice v c‖ ^ 2 := by
  rw [norm_sq_eq, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro c _
  rw [norm_sq_eq]
  rfl

end Reg

/-! ### Partial injections -/

section PE

variable {M : ℕ}

lemma ext_mem {I J : PEquiv (Fin M) (Fin M)} {x : Fin M} :
    J ∈ extensions I x ↔ J x ≠ none ∧ ∀ x', x' ≠ x → J x' = I x' := by
  simp [extensions]

lemma ext_disj {I₁ I₂ J : PEquiv (Fin M) (Fin M)} {x : Fin M} (h1 : I₁ x = none)
    (h2 : I₂ x = none) (hJ1 : J ∈ extensions I₁ x) (hJ2 : J ∈ extensions I₂ x) : I₁ = I₂ := by
  apply PEquiv.ext
  intro u
  by_cases hu : u = x
  · subst hu; rw [h1, h2]
  · rw [← (ext_mem.mp hJ1).2 u hu, (ext_mem.mp hJ2).2 u hu]

lemma ext_ne {I J : PEquiv (Fin M) (Fin M)} {x : Fin M} (hI : I x = none)
    (hJ : J ∈ extensions I x) : J ≠ I := by
  intro h; rw [h] at hJ; exact (ext_mem.mp hJ).1 hI

/-- The one-point extension `I[x ↦ y]`. -/
def addP (I : PEquiv (Fin M) (Fin M)) (x y : Fin M) (hx : I x = none) (hy : I.symm y = none) :
    PEquiv (Fin M) (Fin M) where
  toFun u := if u = x then some y else I u
  invFun v := if v = y then some x else I.symm v
  inv := by
    intro u v
    by_cases hu : u = x
    · subst hu
      by_cases hv : v = y
      · subst hv; simp
      · simp only [if_neg hv, if_true]
        constructor
        · intro h
          rw [PEquiv.eq_some_iff] at h
          rw [hx] at h
          exact absurd h (by simp)
        · intro h; exact absurd (Option.some.inj h).symm hv
    · by_cases hv : v = y
      · subst hv
        simp only [if_true, if_neg hu]
        constructor
        · intro h; exact absurd (Option.some.inj h).symm hu
        · intro h
          rw [← PEquiv.eq_some_iff] at h
          rw [hy] at h
          exact absurd h (by simp)
      · simp only [if_neg hv, if_neg hu]
        exact PEquiv.eq_some_iff I

lemma addP_apply_self (I : PEquiv (Fin M) (Fin M)) (x y : Fin M) (hx : I x = none)
    (hy : I.symm y = none) : addP I x y hx hy x = some y := by
  show (if x = x then some y else I x) = some y
  simp

lemma addP_apply_ne (I : PEquiv (Fin M) (Fin M)) (x y : Fin M) (hx : I x = none)
    (hy : I.symm y = none) (u : Fin M) (hu : u ≠ x) : addP I x y hx hy u = I u := by
  show (if u = x then some y else I u) = I u
  simp [hu]

lemma addP_mem (I : PEquiv (Fin M) (Fin M)) (x y : Fin M) (hx : I x = none)
    (hy : I.symm y = none) : addP I x y hx hy ∈ extensions I x := by
  rw [ext_mem]
  refine ⟨by rw [addP_apply_self]; simp, fun x' hx' => addP_apply_ne I x y hx hy x' hx'⟩

/-- The value of an extension at `x`. -/
lemma ext_val {I J : PEquiv (Fin M) (Fin M)} {x : Fin M} (hI : I x = none)
    (hJ : J ∈ extensions I x) : ∃ y, J x = some y ∧ I.symm y = none := by
  obtain ⟨hJx, hJo⟩ := ext_mem.mp hJ
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hJx
  refine ⟨y, hy, ?_⟩
  by_contra hne
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hne
  have hu' : I u = some y := (PEquiv.eq_some_iff I).mp hu
  have hux : u ≠ x := by
    intro h; rw [h, hI] at hu'; exact absurd hu' (by simp)
  have h1 : J u = some y := by rw [hJo u hux, hu']
  have h2 : u = x := by
    have e1 := (PEquiv.eq_some_iff J).mpr h1
    have e2 := (PEquiv.eq_some_iff J).mpr hy
    rw [e1] at e2
    exact Option.some.inj e2
  exact hux h2

lemma ext_eq_addP {I J : PEquiv (Fin M) (Fin M)} {x y : Fin M} (hI : I x = none)
    (hJ : J ∈ extensions I x) (hy : J x = some y) (hy' : I.symm y = none) :
    J = addP I x y hI hy' := by
  apply PEquiv.ext
  intro u
  by_cases hu : u = x
  · subst hu; rw [hy, addP_apply_self]
  · rw [addP_apply_ne I x y hI hy' u hu, (ext_mem.mp hJ).2 u hu]

open Classical in
lemma card_symm_none (I : PEquiv (Fin M) (Fin M)) :
    (Finset.univ.filter fun y => I.symm y = none).card = M - dbSize I := by
  have hdom : dbSize I = (Finset.univ.filter fun y => I.symm y ≠ none).card := by
    rw [dbSize]
    apply Finset.card_bij (fun u hu => (I u).get (Option.isSome_iff_ne_none.mpr
      (Finset.mem_filter.mp hu).2))
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have e : I u = some ((I u).get (Option.isSome_iff_ne_none.mpr
          (Finset.mem_filter.mp hu).2)) := (Option.some_get _).symm
      rw [(PEquiv.eq_some_iff I).mpr e]
      simp
    · intro u1 hu1 u2 hu2 h
      have e1 : I u1 = some ((I u1).get (Option.isSome_iff_ne_none.mpr
          (Finset.mem_filter.mp hu1).2)) := (Option.some_get _).symm
      have e2 : I u2 = some ((I u2).get (Option.isSome_iff_ne_none.mpr
          (Finset.mem_filter.mp hu2).2)) := (Option.some_get _).symm
      rw [h] at e1
      have f1 := (PEquiv.eq_some_iff I).mpr e1
      have f2 := (PEquiv.eq_some_iff I).mpr e2
      rw [f1] at f2
      exact Option.some.inj f2
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hy
      have hu' : I u = some y := (PEquiv.eq_some_iff I).mp hu
      refine ⟨u, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hu']; simp
      · simp [hu']
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M)))
    (fun y => I.symm y = none)
  rw [Finset.card_univ, Fintype.card_fin] at htot
  simp only [ne_eq] at hdom
  omega

open Classical in
lemma dbSize_symm (I : PEquiv (Fin M) (Fin M)) : dbSize I.symm = dbSize I := by
  have h1 := card_symm_none I
  have h2 := card_symm_none I.symm
  rw [PEquiv.symm_symm] at h2
  have e1 : (Finset.univ.filter fun y => I.symm y = none).card + dbSize I.symm = M := by
    rw [dbSize]
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M)))
      (fun y => I.symm y = none)
    rw [Finset.card_univ, Fintype.card_fin] at this
    simpa using this
  have e2 : (Finset.univ.filter fun y => I y = none).card + dbSize I = M := by
    rw [dbSize]
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M)))
      (fun y => I y = none)
    rw [Finset.card_univ, Fintype.card_fin] at this
    simpa using this
  omega

open Classical in
lemma card_ext (I : PEquiv (Fin M) (Fin M)) (x : Fin M) (hI : I x = none) :
    (extensions I x).card = M - dbSize I := by
  rw [← card_symm_none]
  symm
  apply Finset.card_bij (fun y hy => addP I x y hI (Finset.mem_filter.mp hy).2)
  · intro y hy; exact addP_mem _ _ _ _ _
  · intro y1 hy1 y2 hy2 h
    have := congrArg (fun J : PEquiv (Fin M) (Fin M) => J x) h
    simp only [addP_apply_self] at this
    exact Option.some.inj this
  · intro J hJ
    obtain ⟨y, hy, hy'⟩ := ext_val hI hJ
    refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy'⟩, ?_⟩
    exact (ext_eq_addP hI hJ hy hy').symm

open Classical in
lemma dbSize_lt (I : PEquiv (Fin M) (Fin M)) (x : Fin M) (hI : I x = none) : dbSize I < M := by
  have : dbSize I ≤ (Finset.univ.erase x).card := by
    rw [dbSize]
    apply Finset.card_le_card
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rw [Finset.mem_erase]
    exact ⟨fun h => hu (h ▸ hI), Finset.mem_univ _⟩
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
  have : 0 < M := Fin.pos x
  omega

open Classical in
lemma dbSize_ext (I J : PEquiv (Fin M) (Fin M)) (x : Fin M) (hI : I x = none)
    (hJ : J ∈ extensions I x) : dbSize J = dbSize I + 1 := by
  rw [dbSize, dbSize]
  have : (Finset.univ.filter fun u => J u ≠ none) =
      insert x (Finset.univ.filter fun u => I u ≠ none) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hu : u = x
    · subst hu; simp [(ext_mem.mp hJ).1]
    · rw [(ext_mem.mp hJ).2 u hu]; simp [hu]
  rw [this, Finset.card_insert_of_notMem]
  simp [hI]

end PE

/-! ### The compression as a reflection -/

section Comp

variable {M : ℕ}

/-- `m_I = M − |I|`. -/
noncomputable def mI (I : PEquiv (Fin M) (Fin M)) : ℝ := (M : ℝ) - dbSize I

/-- `u_{x,I} = |I⟩ − |+_{x,I}⟩`. -/
noncomputable def uvec (x : Fin M) (I : PEquiv (Fin M) (Fin M)) : Hil (PEquiv (Fin M) (Fin M)) :=
  ket I - plusVec I x

lemma plusVec_eq (I : PEquiv (Fin M) (Fin M)) (x : Fin M) :
    plusVec I x = ((Real.sqrt (mI I))⁻¹ : ℂ) • ∑ J ∈ extensions I x, ket J := by
  rw [plusVec, mI, Fintype.card_fin]

lemma plusVec_apply (I J : PEquiv (Fin M) (Fin M)) (x : Fin M) :
    plusVec I x J = if J ∈ extensions I x then ((Real.sqrt (mI I))⁻¹ : ℂ) else 0 := by
  rw [plusVec_eq, PiLp.smul_apply, sum_apply_ofLp]
  simp only [ket_apply, Finset.sum_ite_eq', smul_eq_mul]
  by_cases h : J ∈ extensions I x <;> simp [h]

lemma uvec_apply (x : Fin M) (I J : PEquiv (Fin M) (Fin M)) :
    uvec x I J = (if J = I then 1 else 0) -
      (if J ∈ extensions I x then ((Real.sqrt (mI I))⁻¹ : ℂ) else 0) := by
  rw [uvec, PiLp.sub_apply, ket_apply, plusVec_apply]

lemma mI_pos (I : PEquiv (Fin M) (Fin M)) (x : Fin M) (hI : I x = none) : 0 < mI I := by
  have := dbSize_lt I x hI
  rw [mI]
  have : (dbSize I : ℝ) < M := by exact_mod_cast this
  linarith

lemma card_ext_real (I : PEquiv (Fin M) (Fin M)) (x : Fin M) (hI : I x = none) :
    ((extensions I x).card : ℝ) = mI I := by
  rw [card_ext I x hI, mI, Nat.cast_sub (dbSize_lt I x hI).le]

lemma inner_ket_plus (I J : PEquiv (Fin M) (Fin M)) (x : Fin M) (hI : I x = none) :
    inner ℂ (ket I) (plusVec J x) = 0 := by
  rw [inner_ket_left, plusVec_apply, if_neg]
  intro h
  exact (ext_mem.mp h).1 hI

lemma inner_plus_plus (I J : PEquiv (Fin M) (Fin M)) (x : Fin M) (hI : I x = none)
    (hJ : J x = none) : inner ℂ (plusVec I x) (plusVec J x) = if I = J then 1 else 0 := by
  rw [inner_eq_sum]
  simp only [plusVec_apply]
  by_cases hIJ : I = J
  · subst hIJ
    rw [if_pos rfl]
    have : ∀ K, (starRingEnd ℂ) (if K ∈ extensions I x then ((Real.sqrt (mI I))⁻¹ : ℂ) else 0) *
        (if K ∈ extensions I x then ((Real.sqrt (mI I))⁻¹ : ℂ) else 0) =
        if K ∈ extensions I x then (((mI I)⁻¹ : ℝ) : ℂ) else 0 := by
      intro K
      split_ifs
      · rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (mI_pos I x hI).le, Complex.ofReal_inv]
      · simp
    simp only [this, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    rw [show ((extensions I x).card : ℂ) = ((mI I : ℝ) : ℂ) by
      rw [← card_ext_real I x hI]; push_cast; rfl]
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (mI_pos I x hI).ne', Complex.ofReal_one]
  · rw [if_neg hIJ]
    apply Finset.sum_eq_zero
    intro K _
    by_cases h1 : K ∈ extensions I x
    · by_cases h2 : K ∈ extensions J x
      · exact absurd (ext_disj hI hJ h1 h2) hIJ
      · simp [h2]
    · simp [h1]

lemma inner_uvec (x : Fin M) (I J : PEquiv (Fin M) (Fin M)) (hI : I x = none)
    (hJ : J x = none) : inner ℂ (uvec x I) (uvec x J) = if I = J then 2 else 0 := by
  rw [uvec, uvec, inner_sub_left, inner_sub_right, inner_sub_right, inner_ket_left,
    inner_ket_plus I J x hI, ← inner_conj_symm, inner_ket_plus J I x hJ, inner_plus_plus I J x hI hJ,
    ket_apply]
  by_cases h : I = J <;> simp [h] <;> norm_num

open Classical in
/-- `Q_x = ½ ∑_{x ∉ Dom(I)} |u_{x,I}⟩⟨u_{x,I}|`. -/
noncomputable def Qx (x : Fin M) : Op (PEquiv (Fin M) (Fin M)) :=
  (1 / 2 : ℂ) • ∑ I ∈ Finset.univ.filter (fun I : PEquiv (Fin M) (Fin M) => I x = none),
    ketBra (uvec x I) (uvec x I)

open Classical in
lemma Qx_apply (x : Fin M) (w : Hil (PEquiv (Fin M) (Fin M))) :
    Qx x w = (1 / 2 : ℂ) • ∑ I ∈ Finset.univ.filter (fun I : PEquiv (Fin M) (Fin M) => I x = none),
      inner ℂ (uvec x I) w • uvec x I := by
  rw [Qx, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply]
  simp only [ketBra_apply]

open Classical in
lemma compress_eq (x : Fin M) : compress (β := Fin M) x = 1 - (2 : ℂ) • Qx x := by
  ext1 w
  simp only [compress, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply]
  rw [Qx_apply, smul_smul]
  norm_num
  have key : ∀ I : PEquiv (Fin M) (Fin M), inner ℂ (uvec x I) w • uvec x I =
      ketBra (ket I) (ket I) w - ketBra (ket I) (plusVec I x) w - ketBra (plusVec I x) (ket I) w +
        ketBra (plusVec I x) (plusVec I x) w := by
    intro I
    simp only [ketBra_apply, uvec, inner_sub_left, sub_smul, smul_sub]
    abel
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  abel

open Classical in
lemma inner_uvec_Qx (x : Fin M) (J : PEquiv (Fin M) (Fin M)) (hJ : J x = none)
    (w : Hil (PEquiv (Fin M) (Fin M))) : inner ℂ (uvec x J) (Qx x w) = inner ℂ (uvec x J) w := by
  rw [Qx_apply, inner_smul_right, inner_sum]
  simp only [inner_smul_right]
  rw [Finset.sum_eq_single J]
  · rw [inner_uvec x J J hJ hJ, if_pos rfl]; ring
  · intro I hI hne
    rw [inner_uvec x J I hJ (Finset.mem_filter.mp hI).2, if_neg (Ne.symm hne), mul_zero]
  · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ J, hJ⟩) h

lemma Qx_idem (x : Fin M) (w : Hil (PEquiv (Fin M) (Fin M))) : Qx x (Qx x w) = Qx x w := by
  rw [Qx_apply x (Qx x w)]
  conv_rhs => rw [Qx_apply x w]
  congr 1
  apply Finset.sum_congr rfl
  intro I hI
  rw [inner_uvec_Qx x I (Finset.mem_filter.mp hI).2]

open Classical in
lemma inner_Qx_self (x : Fin M) (w : Hil (PEquiv (Fin M) (Fin M))) :
    inner ℂ w (Qx x w) = (((1 / 2 : ℝ) * ∑ I ∈ Finset.univ.filter
      (fun I : PEquiv (Fin M) (Fin M) => I x = none), ‖inner ℂ (uvec x I) w‖ ^ 2 : ℝ) : ℂ) := by
  rw [Qx_apply, inner_smul_right, inner_sum]
  simp only [inner_smul_right]
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro I _
  rw [← inner_conj_symm w (uvec x I), mul_comm, Complex.conj_mul']

lemma Qx_sa (x : Fin M) (v w : Hil (PEquiv (Fin M) (Fin M))) :
    inner ℂ (Qx x v) w = inner ℂ v (Qx x w) := by
  rw [Qx_apply, Qx_apply, inner_smul_left, inner_smul_right, sum_inner, inner_sum]
  simp only [inner_smul_left, inner_smul_right]
  congr 1
  · rw [map_div₀, map_one, map_ofNat]
  · apply Finset.sum_congr rfl
    intro I _
    rw [inner_conj_symm]
    ring

lemma norm_Qx_sq (x : Fin M) (w : Hil (PEquiv (Fin M) (Fin M))) :
    ‖Qx x w‖ ^ 2 = (inner ℂ w (Qx x w)).re := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), Qx_sa, Qx_idem]
  rfl

open Classical in
lemma bessel (x : Fin M) (w : Hil (PEquiv (Fin M) (Fin M))) :
    ∑ I ∈ Finset.univ.filter (fun I : PEquiv (Fin M) (Fin M) => I x = none),
      ‖inner ℂ (uvec x I) w‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 := by
  have h1 := norm_Qx_sq x w
  rw [inner_Qx_self, Complex.ofReal_re] at h1
  have h2 : ‖Qx x w‖ ≤ ‖w‖ := by
    have h3 : ‖Qx x w‖ ^ 2 ≤ ‖w‖ * ‖Qx x w‖ := by
      rw [norm_Qx_sq]
      calc (inner ℂ w (Qx x w)).re ≤ ‖inner ℂ w (Qx x w)‖ := Complex.re_le_norm _
        _ ≤ ‖w‖ * ‖Qx x w‖ := norm_inner_le_norm _ _
    by_cases h0 : ‖Qx x w‖ = 0
    · rw [h0]; exact norm_nonneg _
    · have hp : 0 < ‖Qx x w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  have h4 : ‖Qx x w‖ ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  linarith

end Comp

/-! ### Global operators on the query registers and the database -/

section Glob

variable {M k : ℕ}

abbrev Om (M k : ℕ) := CPReg M k × PPerm M

lemma inner_prod (v w : Hil (Om M k)) :
    inner ℂ v w = ∑ a : CPReg M k, inner ℂ (slice v a) (slice w a) := by
  rw [inner_eq_sum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [inner_eq_sum]
  rfl

/-- `Q = ∑_a |a⟩⟨a| ⊗ Q_{x(a)}`. -/
noncomputable def Qg : Op (Om M k) := ctrl fun a : CPReg M k => Qx a.2.1

lemma slice_Qg (v : Hil (Om M k)) (a : CPReg M k) : slice (Qg v) a = Qx a.2.1 (slice v a) := by
  ext J
  rw [slice_apply, Qg, ctrl_apply]

lemma Qg_apply (v : Hil (Om M k)) (a : CPReg M k) (J : PPerm M) :
    Qg v (a, J) = Qx a.2.1 (slice v a) J := by
  rw [Qg, ctrl_apply]

lemma Qg_idem (v : Hil (Om M k)) : Qg (Qg v) = Qg v := by
  ext ⟨a, J⟩
  rw [Qg_apply, slice_Qg, Qx_idem, ← Qg_apply]

lemma Qg_sa (v w : Hil (Om M k)) : inner ℂ (Qg v) w = inner ℂ v (Qg w) := by
  rw [inner_prod, inner_prod]
  apply Finset.sum_congr rfl
  intro a _
  rw [slice_Qg, slice_Qg, Qx_sa]

lemma norm_one_sub_Qg (v : Hil (Om M k)) : ‖v - Qg v‖ ≤ ‖v‖ := by
  have horth : inner ℂ (v - Qg v) (Qg v) = 0 := by
    rw [inner_sub_left, Qg_sa, Qg_idem, sub_self]
  have h : ‖v‖ ^ 2 = ‖v - Qg v‖ ^ 2 + ‖Qg v‖ ^ 2 := by
    have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (v - Qg v) (Qg v) horth
    rw [sub_add_cancel] at this
    rw [← sq, ← sq, ← sq] at this
    exact this
  have h2 : ‖v - Qg v‖ ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖Qg v‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp h2

lemma cC_eq : (cC : Op (CPReg M k × PPerm M)) = 1 - (2 : ℂ) • Qg := by
  ext1 v
  ext ⟨a, J⟩
  rw [cC, ctrl_apply, compress_eq, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.one_apply, PiLp.sub_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply,
    Qg_apply, slice_apply]

lemma Qg_adj : dag (Qg : Op (Om M k)) = Qg := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro v w
  exact Qg_sa v w

lemma cC_adj : dag (cC : Op (CPReg M k × PPerm M)) = cC := by
  rw [cC_eq, dag, map_sub, ContinuousLinearMap.adjoint_one, LinearIsometryEquiv.map_smulₛₗ]
  have h := (Qg_adj (M := M) (k := k))
  rw [dag] at h
  rw [h, map_ofNat]

/-- The flip. -/
lemma cF_apply (v : Hil (Om M k)) (a : CPReg M k) (J : PPerm M) : cF v (a, J) = v (a, J.symm) := by
  rw [cF, onDb_apply, WeldedTreeLB.flip, basisMap_apply_invol _ (fun I => PEquiv.symm_symm I),
    slice_apply]

lemma cF_cF (v : Hil (Om M k)) : cF (cF v) = v := by
  ext ⟨a, J⟩
  rw [cF_apply, cF_apply, PEquiv.symm_symm]

lemma cF_sa (v w : Hil (Om M k)) : inner ℂ (cF v) w = inner ℂ v (cF w) := by
  rw [inner_eq_sum, inner_eq_sum]
  rw [← Equiv.sum_comp (Equiv.prodCongr (Equiv.refl (CPReg M k))
    ⟨PEquiv.symm, PEquiv.symm, fun I => PEquiv.symm_symm I, fun I => PEquiv.symm_symm I⟩)]
  apply Finset.sum_congr rfl
  intro p _
  obtain ⟨a, J⟩ := p
  simp only [Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id, Equiv.coe_fn_mk]
  rw [cF_apply, cF_apply, PEquiv.symm_symm]

lemma cF_adj : dag (cF : Op (CPReg M k × PPerm M)) = cF := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro v w
  exact cF_sa v w

lemma norm_cF (v : Hil (Om M k)) : ‖cF v‖ = ‖v‖ := by
  have h : ‖cF v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), cF_sa, cF_cF]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

/-- The XOR shift of the answer register in the forward `[N]`-lookup. -/
def shz (N : ℕ) (enc : Fin M ↪ Bits k) (x : Fin M) (J : PPerm M) (z : Bits k) : Bits k :=
  match J x with
  | some y => if y.val < N then bxor z (enc y) else z
  | none => z

lemma bxor_bxor (z e : Bits k) : bxor (bxor z e) e = z := by
  funext i; simp [bxor]

lemma shz_shz (N : ℕ) (enc : Fin M ↪ Bits k) (x : Fin M) (J : PPerm M) (z : Bits k) :
    shz N enc x J (shz N enc x J z) = z := by
  unfold shz
  cases h : J x with
  | none => rfl
  | some y =>
    simp only
    split_ifs
    · exact bxor_bxor z (enc y)
    · rfl

/-- `σ(a, J)`. -/
def sig (N : ℕ) (enc : Fin M ↪ Bits k) (p : Om M k) : Om M k :=
  ((p.1.1, p.1.2.1, shz N enc p.1.2.1 p.2 p.1.2.2), p.2)

lemma lookup1_apply (N : ℕ) (enc : Fin M ↪ Bits k) (v : Hil (Om M k)) (a : CPReg M k)
    (K : PPerm M) :
    lookup1 N enc v (a, K) = v ((a.1, a.2.1, shz N enc a.2.1 K.symm a.2.2), K) := by
  rw [lookup1, basisMap_apply_invol]
  · rfl
  · intro p
    obtain ⟨⟨b, x, z⟩, K⟩ := p
    refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl
    exact shz_shz N enc x K.symm z

/-- `P' = F P₁ F`. -/
noncomputable def Pp (N : ℕ) (enc : Fin M ↪ Bits k) : Op (Om M k) := cF * lookup1 N enc * cF

lemma Pp_apply (N : ℕ) (enc : Fin M ↪ Bits k) (v : Hil (Om M k)) (p : Om M k) :
    Pp N enc v p = v (sig N enc p) := by
  obtain ⟨a, J⟩ := p
  rw [Pp, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, cF_apply, lookup1_apply,
    cF_apply, PEquiv.symm_symm]
  rfl

end Glob
/-! ### The two estimates -/

section Est

variable {M k : ℕ}

open Classical in
noncomputable def FF (x : Fin M) : Finset (PPerm M) := Finset.univ.filter fun I => I x = none

lemma mem_FF {x : Fin M} {I : PPerm M} : I ∈ FF x ↔ I x = none := by simp [FF]
/-- `c(a, I) = ⟨u_{x(a),I}, v_a⟩`. -/
noncomputable def cc (v : Hil (Om M k)) (a : CPReg M k) (I : PPerm M) : ℂ :=
  inner ℂ (uvec a.2.1 I) (slice v a)

lemma Qg_apply' (v : Hil (Om M k)) (a : CPReg M k) (J : PPerm M) :
    Qg v (a, J) = (1 / 2 : ℂ) * ∑ I ∈ FF a.2.1, cc v a I * uvec a.2.1 I J := by
  rw [Qg_apply, Qx_apply, PiLp.smul_apply, sum_apply_ofLp, smul_eq_mul]
  rfl

/-- Support in database sizes `≤ s`. -/
def suppLe (v : Hil (Om M k)) (s : ℕ) : Prop := ∀ a J, s < dbSize J → v (a, J) = 0

lemma cc_zero (v : Hil (Om M k)) (t : ℕ) (hv : suppLe v t) (a : CPReg M k) (I : PPerm M)
    (hI : I a.2.1 = none) (ht : t < dbSize I) : cc v a I = 0 := by
  rw [cc, inner_eq_sum]
  apply Finset.sum_eq_zero
  intro K _
  rw [uvec_apply, slice_apply]
  by_cases h1 : K = I
  · subst h1; rw [hv a K ht]; simp
  · by_cases h2 : K ∈ extensions I a.2.1
    · rw [hv a K (by rw [dbSize_ext I K a.2.1 hI h2]; omega)]; simp
    · simp [h1, h2]

lemma supp_Qg (v : Hil (Om M k)) (t : ℕ) (hv : suppLe v t) : suppLe (Qg v) (t + 1) := by
  intro a J hJ
  rw [Qg_apply', Finset.sum_eq_zero, mul_zero]
  intro I hI
  have hIx := mem_FF.mp hI
  by_cases h1 : J = I
  · subst h1; rw [cc_zero v t hv a J hIx (by omega), zero_mul]
  · by_cases h2 : J ∈ extensions I a.2.1
    · have := dbSize_ext I J a.2.1 hIx h2
      rw [cc_zero v t hv a I hIx (by omega), zero_mul]
    · rw [uvec_apply, if_neg h1, if_neg h2]; simp
end Est

/-! ### Slices over the workspace, `liftW`, `onReg`, `selDir` -/

section Lift

variable {Q W D : Type} [Fintype Q] [DecidableEq Q] [Fintype W] [DecidableEq W]
  [Fintype D] [DecidableEq D]

/-- The `w`-slice of a vector on `(Q × W) × D`. -/
noncomputable def sliceW (ψ : Hil ((Q × W) × D)) (w : W) : Hil (Q × D) :=
  WithLp.toLp 2 fun p => ψ ((p.1, w), p.2)

lemma sliceW_apply (ψ : Hil ((Q × W) × D)) (w : W) (a : Q) (d : D) :
    sliceW ψ w (a, d) = ψ ((a, w), d) := rfl

lemma liftW_apply (O : Op (Q × D)) (ψ : Hil ((Q × W) × D)) (a : Q) (w : W) (d : D) :
    liftW O ψ ((a, w), d) = O (sliceW ψ w) (a, d) := by
  have h : liftW O ψ ((a, w), d) = ∑ j : (Q × W) × D,
      (if w = j.1.2 then entry O (a, d) (j.1.1, j.2) else 0) * ψ j := ofMat_apply _ _ _
  rw [h, apply_eq_sum]
  let e : (Q × D) × W ≃ (Q × W) × D :=
    { toFun := fun u => ((u.1.1, u.2), u.1.2)
      invFun := fun j => ((j.1.1, j.2), j.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rw [Finset.sum_eq_single w]
  · apply Finset.sum_congr rfl
    intro p _
    obtain ⟨a', d'⟩ := p
    simp [e, sliceW_apply]
  · intro w' _ hw'
    apply Finset.sum_eq_zero
    intro p _
    simp [e, Ne.symm hw']
  · intro h; exact absurd (Finset.mem_univ _) h

lemma sliceW_liftW (O : Op (Q × D)) (ψ : Hil ((Q × W) × D)) (w : W) :
    sliceW (liftW O ψ) w = O (sliceW ψ w) := by
  ext ⟨a, d⟩
  rw [sliceW_apply, liftW_apply]

lemma norm_sq_sliceW (ψ : Hil ((Q × W) × D)) : ‖ψ‖ ^ 2 = ∑ w, ‖sliceW ψ w‖ ^ 2 := by
  rw [norm_sq_eq]
  simp only [norm_sq_eq]
  let e : W × (Q × D) ≃ (Q × W) × D :=
    { toFun := fun u => ((u.2.1, u.1), u.2.2)
      invFun := fun j => (j.1.2, (j.1.1, j.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  rfl

lemma norm_sq_liftW (O : Op (Q × D)) (ψ : Hil ((Q × W) × D)) :
    ‖liftW O ψ‖ ^ 2 = ∑ w, ‖O (sliceW ψ w)‖ ^ 2 := by
  rw [norm_sq_sliceW]
  simp only [sliceW_liftW]

lemma liftW_ext {ψ φ : Hil ((Q × W) × D)} (h : ∀ w, sliceW ψ w = sliceW φ w) : ψ = φ := by
  ext ⟨⟨a, w⟩, d⟩
  have := congrArg (fun v : Hil (Q × D) => v (a, d)) (h w)
  simpa [sliceW_apply] using this

lemma liftW_mul (O₁ O₂ : Op (Q × D)) (ψ : Hil ((Q × W) × D)) :
    liftW (O₁ * O₂) ψ = liftW O₁ (liftW O₂ ψ) := by
  apply liftW_ext
  intro w
  rw [sliceW_liftW, sliceW_liftW, sliceW_liftW, ContinuousLinearMap.mul_apply]

lemma sliceW_sub (ψ φ : Hil ((Q × W) × D)) (w : W) :
    sliceW (ψ - φ) w = sliceW ψ w - sliceW φ w := by
  ext ⟨a, d⟩; simp [sliceW_apply]

lemma sliceW_add (ψ φ : Hil ((Q × W) × D)) (w : W) :
    sliceW (ψ + φ) w = sliceW ψ w + sliceW φ w := by
  ext ⟨a, d⟩; simp [sliceW_apply]

lemma liftW_sub_apply (O₁ O₂ : Op (Q × D)) (ψ : Hil ((Q × W) × D)) :
    liftW (O₁ - O₂) ψ = liftW O₁ ψ - liftW O₂ ψ := by
  apply liftW_ext
  intro w
  rw [sliceW_sub, sliceW_liftW, sliceW_liftW, sliceW_liftW, ContinuousLinearMap.sub_apply]

/-- Norm comparison of lifted operators from a pointwise comparison. -/
lemma norm_liftW_le (O₁ O₂ : Op (Q × D)) (ψ φ : Hil ((Q × W) × D))
    (h : ∀ w, ‖O₁ (sliceW ψ w)‖ ≤ ‖O₂ (sliceW φ w)‖) :
    ‖liftW O₁ ψ‖ ≤ ‖liftW O₂ φ‖ := by
  have h2 : ‖liftW O₁ ψ‖ ^ 2 ≤ ‖liftW O₂ φ‖ ^ 2 := by
    rw [norm_sq_liftW, norm_sq_liftW]
    apply Finset.sum_le_sum
    intro w _
    exact pow_le_pow_left₀ (norm_nonneg _) (h w) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp h2

end Lift

section OnReg

variable {R D : Type} [Fintype R] [DecidableEq R] [Fintype D] [DecidableEq D]

/-- The `d`-slice of a vector on `R × D`. -/
noncomputable def sliceD (φ : Hil (R × D)) (d : D) : Hil R := WithLp.toLp 2 fun r => φ (r, d)

lemma sliceD_apply (φ : Hil (R × D)) (d : D) (r : R) : sliceD φ d r = φ (r, d) := rfl

lemma onReg_apply (U : Op R) (φ : Hil (R × D)) (r : R) (d : D) :
    onReg U φ (r, d) = U (sliceD φ d) r := by
  have h : onReg U φ (r, d) = ∑ j : R × D,
      (if d = j.2 then entry U r j.1 else 0) * φ j := ofMat_apply _ _ _
  rw [h, apply_eq_sum, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single d]
  · apply Finset.sum_congr rfl
    intro r' _
    simp [sliceD_apply]
  · intro d' _ hd'
    apply Finset.sum_eq_zero
    intro r' _
    simp [Ne.symm hd']
  · intro h; exact absurd (Finset.mem_univ _) h

lemma norm_sq_sliceD (φ : Hil (R × D)) : ‖φ‖ ^ 2 = ∑ d, ‖sliceD φ d‖ ^ 2 := by
  rw [norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [norm_sq_eq]
  rfl

lemma unitary_norm (U : Op R) (hU : U ∈ unitary (Op R)) (v : Hil R) : ‖U v‖ = ‖v‖ := by
  have h1 : star U * U = 1 := Unitary.star_mul_self_of_mem hU
  have h : ‖U v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← ContinuousLinearMap.mul_apply, h1, ContinuousLinearMap.one_apply]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

lemma norm_onReg (U : Op R) (hU : U ∈ unitary (Op R)) (φ : Hil (R × D)) :
    ‖onReg U φ‖ = ‖φ‖ := by
  have h : ‖onReg U φ‖ ^ 2 = ‖φ‖ ^ 2 := by
    rw [norm_sq_sliceD, norm_sq_sliceD]
    apply Finset.sum_congr rfl
    intro d _
    have : sliceD (onReg U φ) d = U (sliceD φ d) := by
      ext r; rw [sliceD_apply, onReg_apply]
    rw [this, unitary_norm U hU]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

end OnReg

section Dir

variable {M k : ℕ} {D : Type} [Fintype D] [DecidableEq D]

/-- The direction projector `|b⟩⟨b|`. -/
noncomputable def dirP (b : Bool) : Op (CPReg M k × D) :=
  diagProj fun q : CPReg M k × D => q.1.1 = b

lemma dirP_apply (b : Bool) (v : Hil (CPReg M k × D)) (q : CPReg M k × D) :
    dirP b v q = if q.1.1 = b then v q else 0 := diagProj_apply _ _ _

lemma selDir_apply (T : Bool → Op (CPReg M k × D)) (v : Hil (CPReg M k × D))
    (p : CPReg M k × D) : selDir T v p = T p.1.1 (dirP p.1.1 v) p := by
  have h : selDir T v p = ∑ q : CPReg M k × D,
      (if p.1.1 = q.1.1 then entry (T p.1.1) p q else 0) * v q := ofMat_apply _ _ _
  rw [h, apply_eq_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [dirP_apply]
  by_cases hq : p.1.1 = q.1.1
  · rw [if_pos hq, if_pos hq.symm]
  · rw [if_neg hq, if_neg (fun h => hq h.symm)]; ring

/-- `v` is supported on the direction sector `b`. -/
def suppB (v : Hil (CPReg M k × D)) (b : Bool) : Prop := ∀ q : CPReg M k × D, q.1.1 ≠ b → v q = 0

/-- `T` preserves every direction sector. -/
def BPres (T : Op (CPReg M k × D)) : Prop := ∀ v b, suppB v b → suppB (T v) b

lemma suppB_dirP (v : Hil (CPReg M k × D)) (b : Bool) : suppB (dirP b v) b := by
  intro q hq; rw [dirP_apply, if_neg hq]

lemma dirP_of_suppB {v : Hil (CPReg M k × D)} {b : Bool} (hv : suppB v b) : dirP b v = v := by
  ext q; rw [dirP_apply]; split_ifs with h
  · rfl
  · rw [hv q h]

lemma BPres.mul {S T : Op (CPReg M k × D)} (hS : BPres S) (hT : BPres T) : BPres (S * T) :=
  fun v b hv => hS _ b (hT v b hv)

lemma BPres.apply_eq {T : Op (CPReg M k × D)} (hT : BPres T) (v : Hil (CPReg M k × D))
    (p : CPReg M k × D) : T v p = T (dirP p.1.1 v) p := by
  have hsplit : v = dirP p.1.1 v + dirP (!p.1.1) v := by
    ext q; rw [PiLp.add_apply, dirP_apply, dirP_apply]
    cases hq : q.1.1 <;> cases hp : p.1.1 <;> simp
  conv_lhs => rw [hsplit]
  rw [map_add, PiLp.add_apply, hT _ (!p.1.1) (suppB_dirP v _) p (by cases p.1.1 <;> simp),
    add_zero]

/-- `selDir T = Y` when `Y` is sector-preserving and agrees with `T b` on sector `b`. -/
lemma selDir_eq_of (T : Bool → Op (CPReg M k × D)) (Y : Op (CPReg M k × D)) (hY : BPres Y)
    (h : ∀ b v, suppB v b → Y v = T b v) : selDir T = Y := by
  ext1 v; ext p
  rw [selDir_apply, hY.apply_eq v p, h p.1.1 _ (suppB_dirP v _)]

end Dir
/-! ### Conjunct (a): `‖(ciO^db − ciO̅)ψ‖ = ‖R_bad ψ‖` -/

section PartA

variable {M k : ℕ}

lemma alg_fwd {R : Type*} [Ring R] (C P A Pi : R) (hCC : C * C = 1) (hAC : A * C = C * A)
    (hP1A : P * (1 - A) = 1 - A) (hPPi : P * Pi = Pi * P) (hPiPi : Pi * Pi = Pi)
    (hAPi : A * Pi = Pi * A) :
    C * P * C - (C * Pi * P * (Pi * C) * A + (1 - A)) = C * P * C * (A * (1 - C * Pi * C)) := by
  have e1 : C * P * C * (A * (C * Pi * C)) = C * P * Pi * C * A := by
    calc C * P * C * (A * (C * Pi * C)) = C * P * (C * (A * C)) * Pi * C := by
          simp only [mul_assoc]
      _ = C * P * (C * (C * A)) * Pi * C := by rw [hAC]
      _ = C * P * A * Pi * C := by rw [← mul_assoc C C A, hCC, one_mul]
      _ = C * P * (A * Pi) * C := by simp only [mul_assoc]
      _ = C * P * (Pi * A) * C := by rw [hAPi]
      _ = C * P * Pi * (A * C) := by simp only [mul_assoc]
      _ = C * P * Pi * (C * A) := by rw [hAC]
      _ = C * P * Pi * C * A := by simp only [mul_assoc]
  have e2 : C * Pi * P * (Pi * C) * A = C * P * Pi * C * A := by
    calc C * Pi * P * (Pi * C) * A = C * (Pi * P) * Pi * C * A := by simp only [mul_assoc]
      _ = C * (P * Pi) * Pi * C * A := by rw [hPPi]
      _ = C * P * (Pi * Pi) * C * A := by simp only [mul_assoc]
      _ = C * P * Pi * C * A := by rw [hPiPi]
  have hC1A : C * (1 - A) = (1 - A) * C := by
    rw [mul_sub, sub_mul, mul_one, one_mul, hAC]
  have e3 : C * P * C * (1 - A) = 1 - A := by
    calc C * P * C * (1 - A) = C * P * (C * (1 - A)) := by simp only [mul_assoc]
      _ = C * P * ((1 - A) * C) := by rw [hC1A]
      _ = C * (P * (1 - A)) * C := by simp only [mul_assoc]
      _ = C * (1 - A) * C := by rw [hP1A]
      _ = (1 - A) * C * C := by rw [hC1A]
      _ = (1 - A) * (C * C) := by rw [mul_assoc]
      _ = 1 - A := by rw [hCC, mul_one]
  have e4 : C * P * C = C * P * C * A + (1 - A) := by
    calc C * P * C = C * P * C * (A + (1 - A)) := by rw [add_sub_cancel, mul_one]
      _ = C * P * C * A + C * P * C * (1 - A) := mul_add _ _ _
      _ = C * P * C * A + (1 - A) := by rw [e3]
  rw [mul_sub A 1, mul_one, mul_sub, e1, e2]
  conv_lhs => rw [e4]
  abel

lemma cC_mul_self : (cC : Op (Om M k)) * cC = 1 := by
  have hQ : (Qg : Op (Om M k)) * Qg = Qg := by
    ext1 v; rw [ContinuousLinearMap.mul_apply, Qg_idem]
  rw [cC_eq]
  simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, hQ]
  module

lemma cC_apply' (v : Hil (Om M k)) (a : CPReg M k) (J : PPerm M) :
    (cC : Op (Om M k)) v (a, J) = compress a.2.1 (slice v a) J := by
  rw [cC, ctrl_apply]

lemma norm_cC (v : Hil (Om M k)) : ‖(cC : Op (Om M k)) v‖ = ‖v‖ := by
  have h : ‖(cC : Op (Om M k)) v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    have h1 : ContinuousLinearMap.adjoint (cC : Op (Om M k)) = cC := cC_adj
    rw [← ContinuousLinearMap.adjoint_inner_right, h1, ← ContinuousLinearMap.mul_apply,
      cC_mul_self, ContinuousLinearMap.one_apply]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

/-- The XOR shift of the forward lookup `P₀`. -/
def sh0 (N : ℕ) (enc : Fin M ↪ Bits k) (x : Fin M) (J : PPerm M) (z : Bits k) : Bits k :=
  match J x with
  | some y => if x.val < N then bxor z (enc y) else z
  | none => z

lemma sh0_sh0 (N : ℕ) (enc : Fin M ↪ Bits k) (x : Fin M) (J : PPerm M) (z : Bits k) :
    sh0 N enc x J (sh0 N enc x J z) = z := by
  unfold sh0
  cases J x with
  | none => rfl
  | some y =>
    simp only
    split_ifs
    · exact bxor_bxor z (enc y)
    · rfl

lemma sh0_of_not_lt (N : ℕ) (enc : Fin M ↪ Bits k) (x : Fin M) (J : PPerm M) (z : Bits k)
    (hx : ¬ x.val < N) : sh0 N enc x J z = z := by
  unfold sh0
  cases J x with
  | none => rfl
  | some y => simp [hx]

lemma lookup0_apply (N : ℕ) (enc : Fin M ↪ Bits k) (v : Hil (Om M k)) (a : CPReg M k)
    (J : PPerm M) :
    lookup0 N enc v (a, J) = v ((a.1, a.2.1, sh0 N enc a.2.1 J a.2.2), J) := by
  rw [lookup0, basisMap_apply_invol]
  · rfl
  · intro p
    obtain ⟨⟨b, x, z⟩, K⟩ := p
    refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl
    exact sh0_sh0 N enc x K z

/-- A basis map given by an involution of the labels is an isometry. -/
lemma norm_invol {X : Type} [Fintype X] [DecidableEq X] (T : Op X) (f : X → X)
    (hf : ∀ x, f (f x) = x) (hT : ∀ v x, T v x = v (f x)) (v : Hil X) : ‖T v‖ = ‖v‖ := by
  have h : ‖T v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq]
    simp only [hT]
    exact Equiv.sum_comp ⟨f, f, hf, hf⟩ (fun x => ‖v x‖ ^ 2)
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

lemma norm_lookup0 (N : ℕ) (enc : Fin M ↪ Bits k) (v : Hil (Om M k)) :
    ‖lookup0 N enc v‖ = ‖v‖ :=
  norm_invol _ (fun p => ((p.1.1, p.1.2.1, sh0 N enc p.1.2.1 p.2 p.1.2.2), p.2))
    (fun p => by
      obtain ⟨⟨b, x, z⟩, K⟩ := p
      exact Prod.ext (Prod.ext rfl (Prod.ext rfl (sh0_sh0 N enc x K z))) rfl)
    (fun v p => by obtain ⟨a, J⟩ := p; exact lookup0_apply N enc v a J) v

lemma projA_apply (N : ℕ) (v : Hil (Om M k)) (a : CPReg M k) (J : PPerm M) :
    (projA N : Op (Om M k)) v (a, J) = if a.2.1.val < N then v (a, J) else 0 := by
  rw [projA, diagProj_apply]

lemma projPi0_apply (v : Hil (Om M k)) (a : CPReg M k) (J : PPerm M) :
    (projPi0 : Op (Om M k)) v (a, J) = if J a.2.1 ≠ none then v (a, J) else 0 := by
  rw [projPi0, diagProj_apply]

lemma compress_zero (x : Fin M) : compress (β := Fin M) x (0 : Hil (PPerm M)) = 0 := map_zero _

lemma hAC (N : ℕ) : (projA N : Op (Om M k)) * cC = cC * projA N := by
  ext1 v; ext ⟨a, J⟩
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, projA_apply, cC_apply',
    cC_apply']
  have : slice ((projA N : Op (Om M k)) v) a = if a.2.1.val < N then slice v a else 0 := by
    ext K; rw [slice_apply, projA_apply]; split_ifs <;> simp [slice_apply]
  rw [this]
  split_ifs <;> simp

lemma hP1A (N : ℕ) (enc : Fin M ↪ Bits k) :
    lookup0 N enc * (1 - projA N) = (1 - projA N : Op (Om M k)) := by
  ext1 v; ext ⟨a, J⟩
  rw [ContinuousLinearMap.mul_apply, lookup0_apply]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, PiLp.sub_apply,
    projA_apply]
  by_cases hx : a.2.1.val < N
  · simp [hx]
  · simp only [hx, if_false, sub_zero, sh0_of_not_lt N enc a.2.1 J a.2.2 hx]

lemma hPPi (N : ℕ) (enc : Fin M ↪ Bits k) :
    lookup0 N enc * projPi0 = (projPi0 * lookup0 N enc : Op (Om M k)) := by
  ext1 v; ext ⟨a, J⟩
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, lookup0_apply,
    projPi0_apply, projPi0_apply, lookup0_apply]

lemma hPiPi : (projPi0 : Op (Om M k)) * projPi0 = projPi0 := by
  ext1 v; ext ⟨a, J⟩
  rw [ContinuousLinearMap.mul_apply, projPi0_apply, projPi0_apply]
  split_ifs <;> rfl

lemma hAPi (N : ℕ) : (projA N : Op (Om M k)) * projPi0 = projPi0 * projA N := by
  ext1 v; ext ⟨a, J⟩
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, projA_apply, projPi0_apply,
    projPi0_apply, projA_apply]
  split_ifs <;> rfl

lemma fwd_identity (N : ℕ) (enc : Fin M ↪ Bits k) :
    (cC0 : Op (Om M k)) * lookup0 N enc * dag cC0 -
        (cC0bar * lookup0 N enc * cC0barDag * projA N + (1 - projA N)) =
      (cC0 * lookup0 N enc * dag cC0) * (projA N * (1 - projPi0bar)) := by
  have h1 : dag (cC0 : Op (Om M k)) = cC := cC_adj
  simp only [cC0bar, cC0barDag, projPi0bar, h1]
  simp only [cC0]
  exact alg_fwd _ _ _ _ cC_mul_self (hAC N) (hP1A N enc) (hPPi N enc) hPiPi (hAPi N)

end PartA
section PartA2

variable {M k : ℕ}

lemma bp_cC : BPres (cC : Op (Om M k)) := by
  intro v b hv q hq
  obtain ⟨a, J⟩ := q
  rw [cC_apply']
  have : slice v a = 0 := by ext K; rw [slice_apply, hv (a, K) hq]; rfl
  rw [this, map_zero]; rfl

lemma bp_lookup0 (N : ℕ) (enc : Fin M ↪ Bits k) : BPres (lookup0 N enc : Op (Om M k)) := by
  intro v b hv q hq
  obtain ⟨a, J⟩ := q
  rw [lookup0_apply]
  exact hv _ hq

lemma bp_projA (N : ℕ) : BPres (projA N : Op (Om M k)) := by
  intro v b hv q hq
  obtain ⟨a, J⟩ := q
  rw [projA_apply, hv (a, J) hq]; simp

lemma bp_projPi0 : BPres (projPi0 : Op (Om M k)) := by
  intro v b hv q hq
  obtain ⟨a, J⟩ := q
  rw [projPi0_apply, hv (a, J) hq]; simp

lemma bp_one : BPres (1 : Op (Om M k)) := fun v b hv => hv

lemma BPres.sub' {S T : Op (Om M k)} (hS : BPres S) (hT : BPres T) : BPres (S - T) := by
  intro v b hv q hq
  rw [ContinuousLinearMap.sub_apply, PiLp.sub_apply, hS v b hv q hq, hT v b hv q hq, sub_zero]

/-- `R₀ = A(1 − Π̄₀)`. -/
noncomputable def R0 (N : ℕ) : Op (Om M k) := projA N * (1 - projPi0bar)

/-- `U₀ = C₀ P₀ C₀†`. -/
noncomputable def U0 (N : ℕ) (enc : Fin M ↪ Bits k) : Op (Om M k) :=
  cC0 * lookup0 N enc * dag cC0

lemma bp_R0 (N : ℕ) : BPres (R0 N : Op (Om M k)) := by
  have h1 : dag (cC0 : Op (Om M k)) = cC := cC_adj
  unfold R0 projPi0bar
  rw [h1]
  exact (bp_projA N).mul (bp_one.sub' ((bp_cC.mul bp_projPi0).mul bp_cC))

lemma bp_U0 (N : ℕ) (enc : Fin M ↪ Bits k) : BPres (U0 N enc : Op (Om M k)) := by
  have h1 : dag (cC0 : Op (Om M k)) = cC := cC_adj
  unfold U0
  rw [h1]
  exact (bp_cC.mul (bp_lookup0 N enc)).mul bp_cC

lemma norm_U0 (N : ℕ) (enc : Fin M ↪ Bits k) (v : Hil (Om M k)) : ‖U0 N enc v‖ = ‖v‖ := by
  have h1 : dag (cC0 : Op (Om M k)) = cC := cC_adj
  unfold U0
  rw [h1, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
  simp only [cC0]
  rw [norm_cC, norm_lookup0, norm_cC]

lemma diffA_vec (N : ℕ) (enc : Fin M ↪ Bits k) (v : Hil (Om M k)) :
    (ciOdb N enc - ciObar N enc) v = U0 N enc (R0 N (dirP false v)) := by
  ext p
  rw [ContinuousLinearMap.sub_apply, PiLp.sub_apply, ciOdb, ciObar, selDir_apply, selDir_apply]
  obtain ⟨⟨b, x, z⟩, J⟩ := p
  cases b with
  | true =>
    simp only [if_true, sub_self]
    exact ((bp_U0 N enc).mul (bp_R0 N) _ false (suppB_dirP v false) _ (by simp)).symm
  | false =>
    simp only [Bool.false_eq_true, if_false]
    rw [← PiLp.sub_apply, ← ContinuousLinearMap.sub_apply, fwd_identity]
    rfl

lemma Rbad_vec (N : ℕ) (v : Hil (Om M k)) : Rbad N v = R0 N (dirP false v) := by
  ext p
  rw [Rbad, selDir_apply]
  obtain ⟨⟨b, x, z⟩, J⟩ := p
  cases b with
  | true =>
    simp only [if_true, ContinuousLinearMap.zero_apply, PiLp.zero_apply]
    exact ((bp_R0 N) _ false (suppB_dirP v false) _ (by simp)).symm
  | false =>
    simp only [Bool.false_eq_true, if_false]
    rfl

lemma partA_Om (N : ℕ) (enc : Fin M ↪ Bits k) (v : Hil (Om M k)) :
    ‖(ciOdb N enc - ciObar N enc) v‖ = ‖Rbad (k := k) N v‖ := by
  rw [diffA_vec, Rbad_vec, norm_U0]

theorem partA (N M k : ℕ) (enc : Fin M ↪ Bits k) (W : Type) [Fintype W] [DecidableEq W]
    (ψ : Hil ((CPReg M k × W) × PPerm M)) :
    ‖liftW (ciOdb N enc - ciObar N enc) ψ‖ = ‖liftW (Rbad (k := k) N) ψ‖ := by
  apply le_antisymm
  · exact norm_liftW_le _ _ _ _ (fun w => (partA_Om N enc _).le)
  · exact norm_liftW_le _ _ _ _ (fun w => (partA_Om N enc _).ge)

/-! ### `‖R_bad φ‖ ≤ ‖φ − Π̄ φ‖` -/

open Classical in
lemma Qx_adj (x : Fin M) : dag (Qx x) = Qx x := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro v w
  exact Qx_sa x v w

lemma compress_adj (x : Fin M) : dag (compress (β := Fin M) x) = compress x := by
  rw [compress_eq, dag, map_sub, ContinuousLinearMap.adjoint_one, LinearIsometryEquiv.map_smulₛₗ]
  have h := Qx_adj (M := M) x
  rw [dag] at h
  rw [h, map_ofNat]

lemma slice_dirP_false (v : Hil (Om M k)) (a : CPReg M k) (ha : a.1 = false) :
    slice (dirP false v) a = slice v a := by
  ext K; rw [slice_apply, slice_apply, dirP_apply, if_pos ha]

lemma projPi0bar_apply (u : Hil (Om M k)) (a : CPReg M k) (J : PPerm M) :
    (projPi0bar : Op (Om M k)) u (a, J) = validProjAt a.2.1 (slice u a) J := by
  have h1 : dag (cC0 : Op (Om M k)) = cC := cC_adj
  unfold projPi0bar
  rw [h1, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
  simp only [cC0]
  rw [cC_apply']
  have e1 : slice ((projPi0 : Op (Om M k)) ((cC : Op (Om M k)) u)) a =
      domProj a.2.1 (compress a.2.1 (slice u a)) := by
    ext K
    rw [slice_apply, projPi0_apply, domProj, diagProj_apply, cC_apply']
  rw [e1, validProjAt, compress_adj, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]

lemma validProj_apply (v : Hil (Om M k)) (a : CPReg M k) (J : PPerm M) (ha : a.1 = false) :
    (validProj : Op (Om M k)) v (a, J) = validProjAt a.2.1 (slice v a) J := by
  rw [validProj, ctrl_apply]
  simp [ha]

lemma Rbad_le_Om (N : ℕ) (v : Hil (Om M k)) :
    ‖Rbad (k := k) N v‖ ≤ ‖v - (validProj : Op (Om M k)) v‖ := by
  have h : ‖Rbad (k := k) N v‖ ^ 2 ≤ ‖v - (validProj : Op (Om M k)) v‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq]
    apply Finset.sum_le_sum
    intro p _
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [Rbad_vec]
    obtain ⟨a, J⟩ := p
    by_cases ha : a.1 = false
    · rw [R0, ContinuousLinearMap.mul_apply, projA_apply, PiLp.sub_apply, validProj_apply v a J ha]
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, PiLp.sub_apply,
        projPi0bar_apply, slice_dirP_false v a ha, dirP_apply, ha, if_true]
      split_ifs
      · exact le_refl _
      · rw [norm_zero]; exact norm_nonneg _
    · rw [bp_R0 N _ false (suppB_dirP v false) (a, J) ha, norm_zero]
      exact norm_nonneg _
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp h

end PartA2
/-! ### Conjunct (b) -/

section PartB

variable {M k : ℕ}

/-- The XOR shift of the permutation lookup `P`. -/
def shL (enc : Fin M ↪ Bits k) (x : Fin M) (J : PPerm M) (z : Bits k) : Bits k :=
  match J x with
  | some y => bxor z (enc y)
  | none => z

lemma shL_shL (enc : Fin M ↪ Bits k) (x : Fin M) (J : PPerm M) (z : Bits k) :
    shL enc x J (shL enc x J z) = z := by
  unfold shL
  cases J x with
  | none => rfl
  | some y => exact bxor_bxor z (enc y)

lemma cLookup_apply (enc : Fin M ↪ Bits k) (v : Hil (Om M k)) (a : CPReg M k) (J : PPerm M) :
    cLookup enc v (a, J) = v ((a.1, a.2.1, shL enc a.2.1 J a.2.2), J) := by
  rw [cLookup, basisMap_apply_invol]
  · rfl
  · intro p
    obtain ⟨⟨b, x, z⟩, K⟩ := p
    exact Prod.ext (Prod.ext rfl (Prod.ext rfl (shL_shL enc x K z))) rfl

lemma norm_cLookup (enc : Fin M ↪ Bits k) (v : Hil (Om M k)) : ‖cLookup enc v‖ = ‖v‖ :=
  norm_invol _ (fun p => ((p.1.1, p.1.2.1, shL enc p.1.2.1 p.2 p.1.2.2), p.2))
    (fun p => by
      obtain ⟨⟨b, x, z⟩, K⟩ := p
      exact Prod.ext (Prod.ext rfl (Prod.ext rfl (shL_shL enc x K z))) rfl)
    (fun v p => by obtain ⟨a, J⟩ := p; exact cLookup_apply enc v a J) v

lemma bp_cLookup (enc : Fin M ↪ Bits k) : BPres (cLookup enc : Op (Om M k)) := by
  intro v b hv q hq
  obtain ⟨a, J⟩ := q
  rw [cLookup_apply]
  exact hv _ hq

lemma bp_cF : BPres (cF : Op (Om M k)) := by
  intro v b hv q hq
  obtain ⟨a, J⟩ := q
  rw [cF_apply]
  exact hv _ hq

lemma norm_sq_add_disj (x y : Hil (Om M k)) (hx : suppB x true) (hy : suppB y false) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [norm_sq_eq, norm_sq_eq, norm_sq_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [PiLp.add_apply]
  cases hp : p.1.1
  · rw [hx p (by simp [hp]), zero_add, norm_zero]; ring
  · rw [hy p (by simp [hp]), add_zero, norm_zero]; ring

lemma norm_selDir (T : Bool → Op (Om M k)) (hb : ∀ b, BPres (T b))
    (hn : ∀ b v, ‖T b v‖ = ‖v‖) (v : Hil (Om M k)) : ‖selDir T v‖ = ‖v‖ := by
  have hsplit : selDir T v = T true (dirP true v) + T false (dirP false v) := by
    ext p
    rw [selDir_apply, PiLp.add_apply]
    cases hp : p.1.1
    · rw [(hb true) _ true (suppB_dirP v true) p (by simp [hp]), zero_add]
    · rw [(hb false) _ false (suppB_dirP v false) p (by simp [hp]), add_zero]
  have hv : v = dirP true v + dirP false v := by
    ext p; rw [PiLp.add_apply, dirP_apply, dirP_apply]
    cases p.1.1 <;> simp
  have h : ‖selDir T v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [hsplit, norm_sq_add_disj _ _ ((hb true) _ true (suppB_dirP v true))
      ((hb false) _ false (suppB_dirP v false)), hn, hn]
    conv_rhs => rw [hv]
    rw [norm_sq_add_disj _ _ (suppB_dirP v true) (suppB_dirP v false)]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

lemma norm_cpO (enc : Fin M ↪ Bits k) (v : Hil (Om M k)) : ‖cpO enc v‖ = ‖v‖ := by
  have h1 : dag (cC : Op (Om M k)) = cC := cC_adj
  unfold cpO
  rw [h1]
  apply norm_selDir
  · intro b
    cases b
    · exact (bp_cC.mul (bp_cLookup enc)).mul bp_cC
    · exact (((bp_cF.mul bp_cC).mul (bp_cLookup enc)).mul bp_cC).mul bp_cF
  · intro b u
    cases b
    · simp only [Bool.false_eq_true, if_false, ContinuousLinearMap.mul_apply]
      rw [norm_cC, norm_cLookup, norm_cC]
    · simp only [if_true, ContinuousLinearMap.mul_apply]
      rw [norm_cF, norm_cC, norm_cLookup, norm_cC, norm_cF]

variable {W : Type} [Fintype W] [DecidableEq W]

lemma norm_liftW_iso (O : Op (Om M k)) (hO : ∀ v, ‖O v‖ = ‖v‖)
    (ψ : Hil ((CPReg M k × W) × PPerm M)) : ‖liftW O ψ‖ = ‖ψ‖ := by
  have h : ‖liftW O ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [norm_sq_liftW, norm_sq_sliceW]
    simp only [hO]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

lemma norm_tens {R D : Type} [Fintype R] [Fintype D] [DecidableEq R] [DecidableEq D] (u : Hil R) (v : Hil D) :
    ‖tens u v‖ = ‖u‖ * ‖v‖ := by
  have h : ‖tens u v‖ ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
    rw [mul_pow, norm_sq_eq, norm_sq_eq, norm_sq_eq, Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    simp only [tens, norm_mul, mul_pow]
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h

lemma norm_ket {X : Type} [Fintype X] [DecidableEq X] (x : X) : ‖(ket x : Hil X)‖ = 1 := by
  simp [ket]

lemma norm_run_cpO (enc : Fin M ↪ Bits k) (init : Hil (CPReg M k × W))
    (U : ℕ → Op (CPReg M k × W)) (hA : IsAlg init U) (j : ℕ) :
    ‖run U (cpO enc) (tens init (ket ⊥)) j‖ = 1 := by
  induction j with
  | zero =>
    show ‖onReg (U 0) (tens init (ket ⊥))‖ = 1
    rw [norm_onReg _ (hA.2 0), norm_tens, norm_ket, hA.1, mul_one]
  | succ j ih =>
    show ‖onReg (U (j + 1)) (liftW (cpO enc) (run U (cpO enc) (tens init (ket ⊥)) j))‖ = 1
    rw [norm_onReg _ (hA.2 _), norm_liftW_iso _ (norm_cpO enc), ih]

lemma norm_reached (enc : Fin M ↪ Bits k) (r : ℕ) (ψ : Hil ((CPReg M k × W) × PPerm M))
    (h : IsReachedCP enc W r ψ) : ‖ψ‖ = 1 := by
  obtain ⟨init, U, j, hA, _, rfl⟩ := h
  exact norm_run_cpO enc init U hA j

lemma liftW_one (ψ : Hil ((CPReg M k × W) × PPerm M)) : liftW (1 : Op (Om M k)) ψ = ψ := by
  apply liftW_ext
  intro w
  rw [sliceW_liftW, ContinuousLinearMap.one_apply]

/-- The inverse-sanitization estimate on vectors supported on small databases. -/
lemma invSan (N t : ℕ) (enc : Fin M ↪ Bits k) (hNM : N < M) (ht : t < M)
    (ψ : Hil ((CPReg M k × W) × PPerm M)) (hψ : ∀ a : (CPReg M k × W) × PPerm M,
      t < dbSize a.2 → ψ a = 0) :
    ‖liftW (ciO N enc - ciOdb N enc) ψ‖ ≤ 4 * Real.sqrt (2 * N / ((M : ℝ) - t)) * ‖ψ‖ := by
  set c := 4 * Real.sqrt (2 * N / ((M : ℝ) - t)) with hc
  have hc0 : 0 ≤ c := by positivity
  have hb := (WeldedTreeLB.lemma_2_6 N M k t enc hNM ht).1
  have hslice : ∀ w, ‖(ciO N enc - ciOdb N enc) (sliceW ψ w)‖ ≤ c * ‖sliceW ψ w‖ := by
    intro w
    have hs : (sizeLe t : Op (Om M k)) (sliceW ψ w) = sliceW ψ w := by
      ext p
      obtain ⟨a, J⟩ := p
      rw [sizeLe, diagProj_apply]
      split_ifs with h
      · rfl
      · rw [sliceW_apply, hψ _ (by simpa using h)]
    calc ‖(ciO N enc - ciOdb N enc) (sliceW ψ w)‖
        = ‖((ciO N enc - ciOdb N enc) * (sizeLe t : Op (Om M k))) (sliceW ψ w)‖ := by
          rw [ContinuousLinearMap.mul_apply, hs]
      _ ≤ ‖(ciO N enc - ciOdb N enc) * (sizeLe t : Op (Om M k))‖ * ‖sliceW ψ w‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ c * ‖sliceW ψ w‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  have h : ‖liftW (ciO N enc - ciOdb N enc) ψ‖ ^ 2 ≤ (c * ‖ψ‖) ^ 2 := by
    rw [norm_sq_liftW, mul_pow, norm_sq_sliceW, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro w _
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hslice w) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).mp h

/-- The core estimate shared by conjuncts (b) and (c). -/
lemma core_bound (N t : ℕ) (enc : Fin M ↪ Bits k) (hNM : N < M) (ht : t < M)
    (ψ : Hil ((CPReg M k × W) × PPerm M)) (hψ : ∀ a : (CPReg M k × W) × PPerm M,
      t < dbSize a.2 → ψ a = 0) (hn : ‖ψ‖ ≤ 1) :
    ‖liftW (ciO N enc - ciObar N enc) ψ‖ ≤
      ‖ψ - liftW (validProj (L := M) (k := k)) ψ‖ + 4 * Real.sqrt (2 * N / ((M : ℝ) - t)) := by
  have hsplit : liftW (ciO N enc - ciObar N enc) ψ =
      liftW (ciO N enc - ciOdb N enc) ψ + liftW (ciOdb N enc - ciObar N enc) ψ := by
    rw [liftW_sub_apply, liftW_sub_apply, liftW_sub_apply]; abel
  have h1 := invSan N t enc hNM ht ψ hψ
  have h2 : ‖liftW (ciOdb N enc - ciObar N enc) ψ‖ ≤
      ‖ψ - liftW (validProj (L := M) (k := k)) ψ‖ := by
    rw [partA]
    have e : ψ - liftW (validProj (L := M) (k := k)) ψ = liftW (1 - validProj) ψ := by
      rw [liftW_sub_apply, liftW_one]
    rw [e]
    apply norm_liftW_le
    intro w
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply]
    exact Rbad_le_Om N _
  have hc0 : 0 ≤ 4 * Real.sqrt (2 * N / ((M : ℝ) - t)) := by positivity
  calc ‖liftW (ciO N enc - ciObar N enc) ψ‖
      ≤ ‖liftW (ciO N enc - ciOdb N enc) ψ‖ + ‖liftW (ciOdb N enc - ciObar N enc) ψ‖ := by
        rw [hsplit]; exact norm_add_le _ _
    _ ≤ 4 * Real.sqrt (2 * N / ((M : ℝ) - t)) * 1 +
          ‖ψ - liftW (validProj (L := M) (k := k)) ψ‖ := by
        apply add_le_add (h1.trans (mul_le_mul_of_nonneg_left hn hc0)) h2
    _ = _ := by ring

end PartB

theorem partB (nu : ℕ → ℕ → ℝ) (hnu : IsReachValidityBound nu)
    (N M k : ℕ) (enc : Fin M ↪ Bits k) (W : Type) [Fintype W] [DecidableEq W]
    (r t : ℕ) (ψ : Hil ((CPReg M k × W) × PPerm M)) (hNM : N < M) (ht : t < M)
    (hr : IsReachedCP enc W r ψ) (hψ : ∀ a : (CPReg M k × W) × PPerm M, t < dbSize a.2 → ψ a = 0) :
    ‖liftW (ciO N enc - ciObar N enc) ψ‖ ≤ nu r M + 4 * Real.sqrt (2 * N / ((M : ℝ) - t)) := by
  have h := core_bound N t enc hNM ht ψ hψ (norm_reached enc r ψ hr).le
  have hv := hnu.2 M k enc W r ψ hr
  linarith
/-! ### Conjunct (c), step 1: the database grows by at most one per query -/

section Growth

variable {M k : ℕ}

/-- Support on databases `J` with `|J| ≤ s`, or `|J| ≤ s + 1` and `x ∈ Dom(J)`. -/
def suppT (v : Hil (Om M k)) (s : ℕ) : Prop :=
  ∀ a J, s < dbSize J → (J a.2.1 = none ∨ s + 1 < dbSize J) → v (a, J) = 0

lemma suppT_of_le {v : Hil (Om M k)} {s : ℕ} (h : suppLe v s) : suppT v s :=
  fun a J hJ _ => h a J hJ

lemma suppLe_of_T {v : Hil (Om M k)} {s : ℕ} (h : suppT v s) : suppLe v (s + 1) :=
  fun a J hJ => h a J (by omega) (Or.inr hJ)

lemma cc_zeroT (v : Hil (Om M k)) (s : ℕ) (hv : suppT v s) (a : CPReg M k) (I : PPerm M)
    (hI : I a.2.1 = none) (hs : s < dbSize I) : cc v a I = 0 := by
  rw [cc, inner_eq_sum]
  apply Finset.sum_eq_zero
  intro K _
  rw [uvec_apply, slice_apply]
  by_cases h1 : K = I
  · subst h1; rw [hv a K hs (Or.inl hI)]; simp
  · by_cases h2 : K ∈ extensions I a.2.1
    · have := dbSize_ext I K a.2.1 hI h2
      rw [hv a K (by omega) (Or.inr (by omega))]; simp
    · simp [h1, h2]

lemma suppT_Qg (v : Hil (Om M k)) (s : ℕ) (hv : suppT v s) : suppT (Qg v) s := by
  intro a J hJ hbad
  rw [Qg_apply', Finset.sum_eq_zero, mul_zero]
  intro I hI
  have hIx := mem_FF.mp hI
  by_cases h1 : J = I
  · subst h1; rw [cc_zeroT v s hv a J hIx hJ, zero_mul]
  · by_cases h2 : J ∈ extensions I a.2.1
    · have hsz := dbSize_ext I J a.2.1 hIx h2
      have hJx : J a.2.1 ≠ none := (ext_mem.mp h2).1
      have : s < dbSize I := by
        rcases hbad with h | h
        · exact absurd h hJx
        · omega
      rw [cc_zeroT v s hv a I hIx this, zero_mul]
    · rw [uvec_apply, if_neg h1, if_neg h2]; simp

lemma suppT_cC (v : Hil (Om M k)) (s : ℕ) (hv : suppT v s) :
    suppT ((cC : Op (Om M k)) v) s := by
  intro a J hJ hbad
  rw [cC_eq, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.smul_apply, PiLp.sub_apply, PiLp.smul_apply, hv a J hJ hbad,
    suppT_Qg v s hv a J hJ hbad]
  simp

/-- Basis maps that keep the query point and the database preserve `suppT`. -/
lemma suppT_basis (T : Op (Om M k)) (σ : Om M k → CPReg M k)
    (hσ : ∀ p, (σ p).2.1 = p.1.2.1) (hT : ∀ v p, T v p = v (σ p, p.2))
    (v : Hil (Om M k)) (s : ℕ) (hv : suppT v s) : suppT (T v) s := by
  intro a J hJ hbad
  rw [hT]
  apply hv _ J hJ
  simpa [hσ (a, J)] using hbad

lemma suppLe_cF (v : Hil (Om M k)) (s : ℕ) (hv : suppLe v s) :
    suppLe ((cF : Op (Om M k)) v) s := by
  intro a J hJ
  rw [cF_apply]
  exact hv a J.symm (by rw [dbSize_symm]; exact hJ)

lemma suppLe_dirP (b : Bool) (v : Hil (Om M k)) (s : ℕ) (hv : suppLe v s) :
    suppLe (dirP b v) s := by
  intro a J hJ
  rw [dirP_apply, hv a J hJ]; simp

lemma cC1_adj_apply (v : Hil (Om M k)) :
    dag (cC1 : Op (CPReg M k × PPerm M)) v = cF (cC (cF v)) := by
  have h1 : ContinuousLinearMap.adjoint (cF : Op (CPReg M k × PPerm M)) = cF := cF_adj
  have h2 : ContinuousLinearMap.adjoint (cC : Op (CPReg M k × PPerm M)) = cC := cC_adj
  have h : dag (cC1 : Op (CPReg M k × PPerm M)) = cF * cC * cF := by
    rw [dag, ← ContinuousLinearMap.star_eq_adjoint, cC1, star_mul, star_mul]
    simp only [ContinuousLinearMap.star_eq_adjoint]
    rw [h1, h2, mul_assoc]
  rw [h, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]

lemma suppLe_ciO (N : ℕ) (enc : Fin M ↪ Bits k) (v : Hil (Om M k)) (s : ℕ) (hv : suppLe v s) :
    suppLe (ciO N enc v) (s + 1) := by
  intro a J hJ
  rw [ciO, selDir_apply]
  have hd := suppLe_dirP a.1 v s hv
  cases ha : a.1 with
  | false =>
    simp only [Bool.false_eq_true, if_false]
    have h1 : dag (cC0 : Op (Om M k)) = cC := cC_adj
    rw [h1, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
    rw [ha] at hd
    have hP : ∀ u : Hil (Om M k), suppT u s → suppT (lookup0 N enc u) s := fun u hu =>
      suppT_basis _ (fun p => (p.1.1, p.1.2.1, sh0 N enc p.1.2.1 p.2 p.1.2.2)) (fun p => rfl)
        (fun w p => by obtain ⟨a', J'⟩ := p; exact lookup0_apply N enc w a' J') u s hu
    exact suppLe_of_T (suppT_cC _ s (hP _ (suppT_cC _ s (suppT_of_le hd)))) a J hJ
  | true =>
    simp only [if_true]
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, cC1_adj_apply]
    rw [ha] at hd
    have e : (cC1 : Op (Om M k)) (lookup1 N enc (cF (cC (cF (dirP true v))))) =
        cF (cC (Pp N enc (cC (cF (dirP true v))))) := by
      rw [cC1, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, Pp,
        ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
    rw [e]
    have hP : ∀ u : Hil (Om M k), suppT u s → suppT (Pp N enc u) s := fun u hu =>
      suppT_basis _ (fun p => (sig N enc p).1) (fun p => rfl)
        (fun w p => by rw [Pp_apply]; rfl) u s hu
    exact suppLe_cF _ (s + 1) (suppLe_of_T (suppT_cC _ s (hP _ (suppT_cC _ s
      (suppT_of_le (suppLe_cF _ s hd)))))) a J hJ

variable {W : Type} [Fintype W] [DecidableEq W]

/-- Support of a joint vector on databases of size `≤ s`. -/
def suppBig (ψ : Hil ((CPReg M k × W) × PPerm M)) (s : ℕ) : Prop :=
  ∀ a : (CPReg M k × W) × PPerm M, s < dbSize a.2 → ψ a = 0

lemma suppBig_liftW_ciO (N : ℕ) (enc : Fin M ↪ Bits k) (ψ : Hil ((CPReg M k × W) × PPerm M))
    (s : ℕ) (hψ : suppBig ψ s) : suppBig (liftW (ciO N enc) ψ) (s + 1) := by
  intro p hp
  obtain ⟨⟨a, w⟩, J⟩ := p
  rw [liftW_apply]
  exact suppLe_ciO N enc _ s (fun a' J' hJ' => hψ ((a', w), J') hJ') a J hp

lemma suppBig_onReg (U : Op (CPReg M k × W)) (ψ : Hil ((CPReg M k × W) × PPerm M)) (s : ℕ)
    (hψ : suppBig ψ s) : suppBig (onReg U ψ) s := by
  intro p hp
  obtain ⟨r, J⟩ := p
  rw [onReg_apply]
  have : sliceD ψ J = 0 := by ext r'; rw [sliceD_apply, hψ (r', J) hp]; rfl
  rw [this, map_zero]; rfl

lemma suppBig_ciOState (N : ℕ) (enc : Fin M ↪ Bits k) (init : Hil (CPReg M k × W))
    (U : ℕ → Op (CPReg M k × W)) (t : ℕ) : suppBig (ciOState N enc init U t) t := by
  induction t with
  | zero =>
    show suppBig (onReg (U 0) (tens init (ket ⊥))) 0
    apply suppBig_onReg
    intro p hp
    obtain ⟨r, J⟩ := p
    have hJ : J ≠ ⊥ := by
      intro h; subst h
      simp [dbSize] at hp
    simp [tens, ket_apply, hJ]
  | succ t ih =>
    show suppBig (onReg (U (t + 1)) (liftW (ciO N enc) (ciOState N enc init U t))) (t + 1)
    exact suppBig_onReg _ _ _ (suppBig_liftW_ciO N enc _ t ih)

end Growth
/-! ### Conjunct (c), step 2: simulating `ciO` by two `cpO` calls per query -/

section Sim

variable {M k : ℕ}

/-- The all-zero answer string. -/
def zb : Bits k := fun _ => false

lemma bxor_zb (z : Bits k) : bxor z zb = z := by funext i; simp [bxor, zb]

lemma zb_bxor (z : Bits k) : bxor zb z = z := by funext i; simp [bxor, zb]

/-- The direction-dependent flip `Φ = |0⟩⟨0| ⊗ 1 + |1⟩⟨1| ⊗ F`. -/
noncomputable def Phi : Op (Om M k) := ctrl fun a : CPReg M k => if a.1 then flip else 1

lemma Phi_apply (v : Hil (Om M k)) (a : CPReg M k) (J : PPerm M) :
    (Phi : Op (Om M k)) v (a, J) = if a.1 then v (a, J.symm) else v (a, J) := by
  rw [Phi, ctrl_apply]
  cases a.1
  · simp [slice_apply]
  · simp only [if_true]
    rw [WeldedTreeLB.flip, basisMap_apply_invol _ (fun I => PEquiv.symm_symm I), slice_apply]

lemma Phi_Phi (v : Hil (Om M k)) : (Phi : Op (Om M k)) (Phi v) = v := by
  ext ⟨a, J⟩
  rw [Phi_apply, Phi_apply, Phi_apply]
  cases a.1 <;> simp

lemma bp_Phi : BPres (Phi : Op (Om M k)) := by
  intro v b hv q hq
  obtain ⟨a, J⟩ := q
  rw [Phi_apply, hv (a, J) hq, hv (a, J.symm) hq]; simp

lemma Phi_false {v : Hil (Om M k)} (hv : suppB v false) : (Phi : Op (Om M k)) v = v := by
  ext ⟨a, J⟩
  rw [Phi_apply]
  cases ha : a.1
  · rfl
  · simp only [if_true]
    rw [hv (a, J.symm) (by simp [ha]), hv (a, J) (by simp [ha])]

lemma Phi_true {v : Hil (Om M k)} (hv : suppB v true) : (Phi : Op (Om M k)) v = cF v := by
  ext ⟨a, J⟩
  rw [Phi_apply, cF_apply]
  cases ha : a.1
  · simp only [Bool.false_eq_true, if_false]
    rw [hv (a, J.symm) (by simp [ha]), hv (a, J) (by simp [ha])]
  · rfl

lemma cpO_eq (enc : Fin M ↪ Bits k) :
    cpO enc = (Phi * cC * cLookup enc * cC * Phi : Op (Om M k)) := by
  have h1 : dag (cC : Op (Om M k)) = cC := cC_adj
  unfold cpO
  rw [h1]
  apply selDir_eq_of
  · exact (((bp_Phi.mul bp_cC).mul (bp_cLookup enc)).mul bp_cC).mul bp_Phi
  · intro b v hv
    simp only [ContinuousLinearMap.mul_apply]
    cases b
    · simp only [Bool.false_eq_true, if_false, ContinuousLinearMap.mul_apply]
      rw [Phi_false hv, Phi_false (bp_cC _ false (bp_cLookup enc _ false (bp_cC _ false hv)))]
    · simp only [if_true, ContinuousLinearMap.mul_apply]
      rw [Phi_true hv, Phi_true (bp_cC _ true (bp_cLookup enc _ true (bp_cC _ true
        (bp_cF _ true hv))))]

/-- The XOR shift of the mixed lookup (forward `P₀`, flipped inverse `P₁`). -/
def shM (N : ℕ) (enc : Fin M ↪ Bits k) (b : Bool) (x : Fin M) (J : PPerm M) (z : Bits k) :
    Bits k :=
  if b then shz N enc x J z else sh0 N enc x J z

lemma shM_shM (N : ℕ) (enc : Fin M ↪ Bits k) (b : Bool) (x : Fin M) (J : PPerm M) (z : Bits k) :
    shM N enc b x J (shM N enc b x J z) = z := by
  cases b
  · exact sh0_sh0 N enc x J z
  · exact shz_shz N enc x J z

/-- The label map of the mixed lookup. -/
def pmf (N : ℕ) (enc : Fin M ↪ Bits k) (p : Om M k) : Om M k :=
  ((p.1.1, p.1.2.1, shM N enc p.1.1 p.1.2.1 p.2 p.1.2.2), p.2)

lemma pmf_pmf (N : ℕ) (enc : Fin M ↪ Bits k) (p : Om M k) : pmf N enc (pmf N enc p) = p := by
  obtain ⟨⟨b, x, z⟩, J⟩ := p
  exact Prod.ext (Prod.ext rfl (Prod.ext rfl (shM_shM N enc b x J z))) rfl

/-- The mixed lookup `P_mix = |0⟩⟨0| ⊗ P₀ + |1⟩⟨1| ⊗ F P₁ F`. -/
noncomputable def Pmix (N : ℕ) (enc : Fin M ↪ Bits k) : Op (Om M k) := basisMap (pmf N enc)

lemma Pmix_apply (N : ℕ) (enc : Fin M ↪ Bits k) (v : Hil (Om M k)) (p : Om M k) :
    Pmix N enc v p = v (pmf N enc p) :=
  basisMap_apply_invol _ (pmf_pmf N enc) v p

lemma bp_Pmix (N : ℕ) (enc : Fin M ↪ Bits k) : BPres (Pmix N enc : Op (Om M k)) := by
  intro v b hv q hq
  rw [Pmix_apply]
  exact hv _ hq

lemma Pmix_false (N : ℕ) (enc : Fin M ↪ Bits k) {v : Hil (Om M k)} (hv : suppB v false) :
    Pmix N enc v = lookup0 N enc v := by
  ext ⟨a, J⟩
  rw [Pmix_apply, lookup0_apply]
  cases ha : a.1
  · simp [pmf, shM, ha]
  · rw [hv _ (by simp [pmf, ha]), hv _ (by simp [ha])]

lemma Pmix_true (N : ℕ) (enc : Fin M ↪ Bits k) {v : Hil (Om M k)} (hv : suppB v true) :
    Pmix N enc v = Pp N enc v := by
  ext ⟨a, J⟩
  rw [Pmix_apply, Pp_apply]
  cases ha : a.1
  · rw [hv _ (by simp [pmf, ha]), hv _ (by simp [sig, ha])]
  · simp [pmf, shM, sig, ha]

lemma ciO_eq (N : ℕ) (enc : Fin M ↪ Bits k) :
    ciO N enc = (Phi * cC * Pmix N enc * cC * Phi : Op (Om M k)) := by
  have h1 : dag (cC0 : Op (Om M k)) = cC := cC_adj
  unfold ciO
  apply selDir_eq_of
  · exact (((bp_Phi.mul bp_cC).mul (bp_Pmix N enc)).mul bp_cC).mul bp_Phi
  · intro b v hv
    simp only [ContinuousLinearMap.mul_apply]
    cases b
    · simp only [Bool.false_eq_true, if_false, ContinuousLinearMap.mul_apply, h1]
      rw [Phi_false hv, Pmix_false N enc (bp_cC _ false hv),
        Phi_false (bp_cC _ false (bp_lookup0 N enc _ false (bp_cC _ false hv)))]
      rfl
    · simp only [if_true, ContinuousLinearMap.mul_apply]
      rw [cC1_adj_apply, Phi_true hv, Pmix_true N enc (bp_cC _ true (bp_cF _ true hv))]
      have hP : suppB (Pp N enc (cC (cF v))) true := by
        intro q hq; rw [Pp_apply]; exact bp_cC _ true (bp_cF _ true hv) _ hq
      rw [Phi_true (bp_cC _ true hP), cC1, ContinuousLinearMap.mul_apply,
        ContinuousLinearMap.mul_apply, Pp, ContinuousLinearMap.mul_apply,
        ContinuousLinearMap.mul_apply]

variable {W : Type} [Fintype W] [DecidableEq W]

/-- The embedding `G`: the algorithm's answer register is moved to the temporary register,
and the answer slot holds `|0⟩`. -/
noncomputable def Gv (ψ : Hil ((CPReg M k × W) × PPerm M)) :
    Hil ((CPReg M k × (W × Bits k)) × PPerm M) :=
  WithLp.toLp 2 fun p => if p.1.1.2.2 = zb then
    ψ (((p.1.1.1, p.1.1.2.1, p.1.2.2), p.1.2.1), p.2) else 0

lemma Gv_apply (ψ : Hil ((CPReg M k × W) × PPerm M)) (b : Bool) (x : Fin M) (z : Bits k) (w : W)
    (e : Bits k) (I : PPerm M) :
    Gv ψ (((b, x, z), (w, e)), I) = if z = zb then ψ (((b, x, e), w), I) else 0 := rfl

lemma Gv_sub (ψ φ : Hil ((CPReg M k × W) × PPerm M)) : Gv (ψ - φ) = Gv ψ - Gv φ := by
  ext ⟨⟨⟨b, x, z⟩, ⟨w, e⟩⟩, I⟩
  rw [PiLp.sub_apply, Gv_apply, Gv_apply, Gv_apply]
  split_ifs <;> simp

lemma norm_Gv (ψ : Hil ((CPReg M k × W) × PPerm M)) : ‖Gv ψ‖ = ‖ψ‖ := by
  classical
  have h : ‖Gv ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq]
    let e : Bits k × ((CPReg M k × W) × PPerm M) ≃ (CPReg M k × (W × Bits k)) × PPerm M :=
      { toFun := fun u => (((u.2.1.1.1, u.2.1.1.2.1, u.1), (u.2.1.2, u.2.1.1.2.2)), u.2.2)
        invFun := fun p => (p.1.1.2.2, (((p.1.1.1, p.1.1.2.1, p.1.2.2), p.1.2.1), p.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single zb]
    · apply Finset.sum_congr rfl
      intro q _
      obtain ⟨⟨⟨b, x, z⟩, w⟩, I⟩ := q
      simp [e, Gv_apply]
    · intro z _ hz
      apply Finset.sum_eq_zero
      intro q _
      obtain ⟨⟨⟨b, x, z'⟩, w⟩, I⟩ := q
      simp [e, Gv_apply, hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

/-- `G` intertwines controlled operators depending only on the direction and the query point. -/
lemma Gv_ctrl (F : CPReg M k → Op (PPerm M)) (hF : ∀ b x z z', F (b, x, z) = F (b, x, z'))
    (ψ : Hil ((CPReg M k × W) × PPerm M)) :
    liftW (ctrl F) (Gv ψ) = Gv (liftW (ctrl F) ψ) := by
  ext ⟨⟨⟨b, x, z⟩, ⟨w, e⟩⟩, I⟩
  rw [liftW_apply, ctrl_apply, Gv_apply, liftW_apply, ctrl_apply]
  have hs : slice (sliceW (Gv ψ) (w, e)) (b, x, z) =
      if z = zb then slice (sliceW ψ w) (b, x, e) else 0 := by
    ext K
    rw [slice_apply, sliceW_apply, Gv_apply]
    split_ifs <;> simp [slice_apply, sliceW_apply]
  rw [hs, hF b x z e]
  split_ifs
  · rfl
  · rw [map_zero]; rfl

end Sim
section Sim2

variable {M k : ℕ} {W : Type} [Fintype W] [DecidableEq W]

open Classical in
/-- The value copied into the temporary register after the first `cpO` call. -/
noncomputable def cval (N : ℕ) (enc : Fin M ↪ Bits k) (a : CPReg M k) : Bits k :=
  if (if a.1 then (∃ y : Fin M, enc y = a.2.2 ∧ y.val < N) else a.2.1.val < N) then a.2.2 else zb

/-- The label map of the conditional copy. -/
noncomputable def cpf (N : ℕ) (enc : Fin M ↪ Bits k) (r : CPReg M k × (W × Bits k)) :
    CPReg M k × (W × Bits k) :=
  (r.1, (r.2.1, bxor r.2.2 (cval N enc r.1)))

lemma cpf_cpf (N : ℕ) (enc : Fin M ↪ Bits k) (r : CPReg M k × (W × Bits k)) :
    cpf N enc (cpf N enc r) = r := by
  obtain ⟨a, w, e⟩ := r
  simp only [cpf, bxor_bxor]

/-- The conditional copy `|b, x, z⟩|e⟩ ↦ |b, x, z⟩|e ⊕ c(b, x, z)⟩`. -/
noncomputable def Copy (N : ℕ) (enc : Fin M ↪ Bits k) : Op (CPReg M k × (W × Bits k)) :=
  basisMap (cpf N enc)

lemma onReg_Copy_apply (N : ℕ) (enc : Fin M ↪ Bits k)
    (φ : Hil ((CPReg M k × (W × Bits k)) × PPerm M)) (r : CPReg M k × (W × Bits k))
    (I : PPerm M) : onReg (Copy (W := W) N enc) φ (r, I) = φ (cpf N enc r, I) := by
  rw [onReg_apply, Copy, basisMap_apply_invol _ (cpf_cpf N enc), sliceD_apply]

lemma Copy_ctrl (N : ℕ) (enc : Fin M ↪ Bits k) (F : CPReg M k → Op (PPerm M))
    (φ : Hil ((CPReg M k × (W × Bits k)) × PPerm M)) :
    onReg (Copy (W := W) N enc) (liftW (ctrl F) φ) = liftW (ctrl F) (onReg (Copy N enc) φ) := by
  ext ⟨⟨a, w'⟩, I⟩
  rw [onReg_Copy_apply, cpf, liftW_apply, ctrl_apply, liftW_apply, ctrl_apply]
  have hs : slice (sliceW (onReg (Copy N enc) φ) w') a =
      slice (sliceW φ (w'.1, bxor w'.2 (cval N enc a))) a := by
    ext K; rw [slice_apply, sliceW_apply, onReg_Copy_apply]; rfl
  rw [hs]

/-- The core identity: compute, copy, uncompute is the `ciO` lookup. -/
lemma core_key (N : ℕ) (enc : Fin M ↪ Bits k) (b : Bool) (x : Fin M) (I : PPerm M)
    (e : Bits k) : bxor e (cval N enc (b, x, shL enc x I zb)) = shM N enc b x I e := by
  unfold cval shL shM
  cases b
  · simp only [Bool.false_eq_true, if_false, sh0]
    cases hI : I x with
    | none => simp [bxor_zb]
    | some y =>
      simp only [zb_bxor]
      by_cases hx : x.val < N <;> simp [hx, bxor_zb]
  · simp only [if_true, shz]
    cases hI : I x with
    | none => simp [bxor_zb]
    | some y =>
      simp only [zb_bxor]
      have hiff : (∃ y' : Fin M, enc y' = enc y ∧ y'.val < N) ↔ y.val < N := by
        constructor
        · rintro ⟨y', hy', hlt⟩; rw [enc.injective hy'] at hlt; exact hlt
        · intro h; exact ⟨y, rfl, h⟩
      by_cases hy : y.val < N
      · simp [hy, hiff]
      · simp [hy, hiff, bxor_zb]

lemma core_lookup (N : ℕ) (enc : Fin M ↪ Bits k) (ψ : Hil ((CPReg M k × W) × PPerm M)) :
    liftW (cLookup enc) (onReg (Copy N enc) (liftW (cLookup enc) (Gv ψ))) =
      Gv (liftW (Pmix N enc) ψ) := by
  ext ⟨⟨⟨b, x, z⟩, ⟨w, e⟩⟩, I⟩
  simp only [liftW_apply, cLookup_apply, sliceW_apply, onReg_Copy_apply, cpf, Gv_apply,
    Pmix_apply, pmf, shL_shL]
  by_cases hz : z = zb
  · subst hz
    rw [if_pos rfl, if_pos rfl, core_key]
  · rw [if_neg hz, if_neg hz]

lemma liftW_one' (ψ : Hil ((CPReg M k × (W × Bits k)) × PPerm M)) :
    liftW (1 : Op (Om M k)) ψ = ψ := liftW_one ψ

/-- The simulation identity `cpO ∘ Copy ∘ cpO ∘ G = G ∘ ciO`. -/
lemma sim_step (N : ℕ) (enc : Fin M ↪ Bits k) (ψ : Hil ((CPReg M k × W) × PPerm M)) :
    liftW (cpO enc) (onReg (Copy N enc) (liftW (cpO enc) (Gv ψ))) = Gv (liftW (ciO N enc) ψ) := by
  have hC : ∀ b x z z', (fun a : CPReg M k => compress (β := Fin M) a.2.1) (b, x, z) =
      (fun a : CPReg M k => compress (β := Fin M) a.2.1) (b, x, z') := fun _ _ _ _ => rfl
  have hP : ∀ b x z z', (fun a : CPReg M k => (if a.1 then flip else 1 : Op (PPerm M))) (b, x, z) =
      (fun a : CPReg M k => (if a.1 then flip else 1 : Op (PPerm M))) (b, x, z') :=
    fun _ _ _ _ => rfl
  have GC : ∀ χ : Hil ((CPReg M k × W) × PPerm M),
      liftW (cC : Op (Om M k)) (Gv χ) = Gv (liftW cC χ) := fun χ => Gv_ctrl _ hC χ
  have GP : ∀ χ : Hil ((CPReg M k × W) × PPerm M),
      liftW (Phi : Op (Om M k)) (Gv χ) = Gv (liftW Phi χ) := fun χ => Gv_ctrl _ hP χ
  have KC : ∀ φ : Hil ((CPReg M k × (W × Bits k)) × PPerm M),
      onReg (Copy N enc) (liftW (cC : Op (Om M k)) φ) = liftW cC (onReg (Copy N enc) φ) :=
    fun φ => Copy_ctrl N enc _ φ
  have KP : ∀ φ : Hil ((CPReg M k × (W × Bits k)) × PPerm M),
      onReg (Copy N enc) (liftW (Phi : Op (Om M k)) φ) = liftW Phi (onReg (Copy N enc) φ) :=
    fun φ => Copy_ctrl N enc _ φ
  have PP : ∀ φ : Hil ((CPReg M k × (W × Bits k)) × PPerm M),
      liftW (Phi : Op (Om M k)) (liftW Phi φ) = φ := by
    intro φ
    rw [← liftW_mul]
    have : (Phi : Op (Om M k)) * Phi = 1 := by
      ext1 v; rw [ContinuousLinearMap.mul_apply, Phi_Phi, ContinuousLinearMap.one_apply]
    rw [this, liftW_one]
  have CC : ∀ φ : Hil ((CPReg M k × (W × Bits k)) × PPerm M),
      liftW (cC : Op (Om M k)) (liftW cC φ) = φ := by
    intro φ
    rw [← liftW_mul, cC_mul_self, liftW_one]
  rw [cpO_eq, ciO_eq]
  simp only [liftW_mul]
  rw [GP, GC, KP, KC, PP, CC, core_lookup, GC, GP]

end Sim2
section Sim3

variable {M k : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-- The swap of the answer slot and the temporary register. -/
def swf (r : CPReg M k × (W × Bits k)) : CPReg M k × (W × Bits k) :=
  ((r.1.1, r.1.2.1, r.2.2), (r.2.1, r.1.2.2))

lemma swf_swf (r : CPReg M k × (W × Bits k)) : swf (swf r) = r := by
  obtain ⟨⟨b, x, z⟩, w, e⟩ := r; rfl

noncomputable def Sw : Op (CPReg M k × (W × Bits k)) := basisMap swf

/-- `V ⊗ 1` on the temporary register. -/
noncomputable def Uplus (V : Op (CPReg M k × W)) : Op (CPReg M k × (W × Bits k)) :=
  ofMat fun p q => if p.2.2 = q.2.2 then entry V (p.1, p.2.1) (q.1, q.2.1) else 0

/-- The `e`-slice of a vector on `Q × (W × E)`. -/
noncomputable def sliceE (v : Hil (CPReg M k × (W × Bits k))) (e : Bits k) :
    Hil (CPReg M k × W) :=
  WithLp.toLp 2 fun r => v (r.1, (r.2, e))

lemma sliceE_apply (v : Hil (CPReg M k × (W × Bits k))) (e : Bits k) (a : CPReg M k) (w : W) :
    sliceE v e (a, w) = v (a, (w, e)) := rfl

lemma Uplus_apply (V : Op (CPReg M k × W)) (v : Hil (CPReg M k × (W × Bits k))) (a : CPReg M k)
    (w : W) (e : Bits k) : Uplus V v (a, (w, e)) = V (sliceE v e) (a, w) := by
  have h : Uplus V v (a, (w, e)) = ∑ q : CPReg M k × (W × Bits k),
      (if e = q.2.2 then entry V (a, w) (q.1, q.2.1) else 0) * v q := ofMat_apply _ _ _
  rw [h, apply_eq_sum]
  let eq : (CPReg M k × W) × Bits k ≃ CPReg M k × (W × Bits k) :=
    { toFun := fun u => (u.1.1, (u.1.2, u.2))
      invFun := fun q => ((q.1, q.2.1), q.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← eq.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  obtain ⟨a', w'⟩ := r
  rw [Finset.sum_eq_single e]
  · simp [eq, sliceE_apply]
  · intro e' _ he'
    simp [eq, Ne.symm he']
  · intro h; exact absurd (Finset.mem_univ _) h

lemma sliceE_Uplus (V : Op (CPReg M k × W)) (v : Hil (CPReg M k × (W × Bits k))) (e : Bits k) :
    sliceE (Uplus V v) e = V (sliceE v e) := by
  ext ⟨a, w⟩; rw [sliceE_apply, Uplus_apply]

lemma inner_sliceE (v u : Hil (CPReg M k × (W × Bits k))) :
    inner ℂ v u = ∑ e, inner ℂ (sliceE v e) (sliceE u e) := by
  rw [inner_eq_sum]
  simp only [inner_eq_sum]
  let eq : Bits k × (CPReg M k × W) ≃ CPReg M k × (W × Bits k) :=
    { toFun := fun u => (u.2.1, (u.2.2, u.1))
      invFun := fun q => (q.2.2, (q.1, q.2.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← eq.sum_comp, Fintype.sum_prod_type]
  rfl

lemma unitary_invol {X : Type} [Fintype X] [DecidableEq X] (T : Op X) (f : X → X)
    (hf : ∀ x, f (f x) = x) (hT : ∀ v x, T v x = v (f x)) : T ∈ unitary (Op X) := by
  have hTT : T * T = 1 := by
    ext1 v; ext x
    rw [ContinuousLinearMap.mul_apply, hT, hT, hf, ContinuousLinearMap.one_apply]
  have hsa : star T = T := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    symm
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro v w
    rw [inner_eq_sum, inner_eq_sum]
    simp only [hT]
    rw [← Equiv.sum_comp ⟨f, f, hf, hf⟩ (fun x => conj (v x) * w (f x))]
    simp [hf]
  exact Unitary.mem_iff.mpr ⟨by rw [hsa, hTT], by rw [hsa, hTT]⟩

lemma Uplus_mul (A B : Op (CPReg M k × W)) : Uplus (A * B) = Uplus A * Uplus B := by
  ext1 v; ext ⟨a, w, e⟩
  rw [ContinuousLinearMap.mul_apply, Uplus_apply, Uplus_apply, sliceE_Uplus,
    ContinuousLinearMap.mul_apply]

lemma Uplus_one : Uplus (1 : Op (CPReg M k × W)) = 1 := by
  ext1 v; ext ⟨a, w, e⟩
  rw [Uplus_apply, ContinuousLinearMap.one_apply, ContinuousLinearMap.one_apply, sliceE_apply]

lemma Uplus_star (V : Op (CPReg M k × W)) : star (Uplus V) = Uplus (star V) := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [inner_sliceE, inner_sliceE]
  apply Finset.sum_congr rfl
  intro e _
  rw [sliceE_Uplus, sliceE_Uplus, ContinuousLinearMap.adjoint_inner_left]

lemma Uplus_unitary (V : Op (CPReg M k × W)) (hV : V ∈ unitary (Op (CPReg M k × W))) :
    Uplus V ∈ unitary (Op (CPReg M k × (W × Bits k))) := by
  rw [Unitary.mem_iff] at hV ⊢
  rw [Uplus_star, ← Uplus_mul, ← Uplus_mul, hV.1, hV.2, Uplus_one]
  exact ⟨rfl, rfl⟩

lemma onReg_mul' {R D : Type} [Fintype R] [DecidableEq R] [Fintype D] [DecidableEq D]
    (A B : Op R) (φ : Hil (R × D)) : onReg (A * B) φ = onReg A (onReg B φ) := by
  ext ⟨r, d⟩
  have hs : sliceD (onReg B φ) d = B (sliceD φ d) := by
    ext r'; rw [sliceD_apply, onReg_apply]
  rw [onReg_apply, onReg_apply, hs, ContinuousLinearMap.mul_apply]

lemma Sw_apply (v : Hil (CPReg M k × (W × Bits k))) (r : CPReg M k × (W × Bits k)) :
    (Sw : Op (CPReg M k × (W × Bits k))) v r = v (swf r) :=
  basisMap_apply_invol _ swf_swf v r

lemma onReg_conj_Gv (V : Op (CPReg M k × W)) (φ : Hil ((CPReg M k × W) × PPerm M)) :
    onReg (Sw * Uplus V * Sw) (Gv φ) = Gv (onReg V φ) := by
  ext ⟨⟨⟨b, x, z⟩, ⟨w, e⟩⟩, I⟩
  rw [onReg_apply, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, Sw_apply]
  simp only [swf]
  rw [Uplus_apply, Gv_apply, onReg_apply]
  have hs : sliceE ((Sw : Op (CPReg M k × (W × Bits k))) (sliceD (Gv φ) I)) z =
      if z = zb then sliceD φ I else 0 := by
    ext ⟨⟨b', x', z'⟩, w'⟩
    rw [sliceE_apply, Sw_apply]
    simp only [swf]
    rw [sliceD_apply, Gv_apply]
    split_ifs <;> simp [sliceD_apply]
  rw [hs]
  split_ifs
  · rfl
  · rw [map_zero]; rfl

/-- The simulating algorithm's initial state `G(init)`. -/
noncomputable def initS (init : Hil (CPReg M k × W)) : Hil (CPReg M k × (W × Bits k)) :=
  WithLp.toLp 2 fun r => if r.1.2.2 = zb then init ((r.1.1, r.1.2.1, r.2.2), r.2.1) else 0

lemma tens_initS (init : Hil (CPReg M k × W)) :
    tens (initS init) (ket (⊥ : PPerm M)) = Gv (tens init (ket ⊥)) := by
  ext ⟨⟨⟨b, x, z⟩, ⟨w, e⟩⟩, I⟩
  rw [Gv_apply]
  simp only [tens, initS]
  split_ifs <;> simp

/-- The simulating algorithm's unitaries. -/
noncomputable def US (N : ℕ) (enc : Fin M ↪ Bits k) (U : ℕ → Op (CPReg M k × W)) (j : ℕ) :
    Op (CPReg M k × (W × Bits k)) :=
  if j % 2 = 1 then Copy N enc else Sw * Uplus (U (j / 2)) * Sw

lemma isAlg_sim (N : ℕ) (enc : Fin M ↪ Bits k) (init : Hil (CPReg M k × W))
    (U : ℕ → Op (CPReg M k × W)) (hA : IsAlg init U) : IsAlg (initS init) (US N enc U) := by
  refine ⟨?_, ?_⟩
  · have h1 := norm_tens (initS init) (ket (⊥ : PPerm M))
    rw [tens_initS, norm_Gv, norm_tens, norm_ket, mul_one, mul_one, hA.1] at h1
    exact h1.symm
  · intro j
    have hSw : (Sw : Op (CPReg M k × (W × Bits k))) ∈ unitary _ :=
      unitary_invol _ swf swf_swf (fun v r => Sw_apply v r)
    unfold US
    split_ifs
    · exact unitary_invol _ (cpf N enc) (cpf_cpf N enc)
        (fun v r => basisMap_apply_invol _ (cpf_cpf N enc) v r)
    · exact mul_mem (mul_mem hSw (Uplus_unitary _ (hA.2 _))) hSw

lemma run_sim (N : ℕ) (enc : Fin M ↪ Bits k) (init : Hil (CPReg M k × W))
    (U : ℕ → Op (CPReg M k × W)) (j : ℕ) :
    run (US N enc U) (cpO enc) (tens (initS init) (ket ⊥)) (2 * j) =
      Gv (ciOState N enc init U j) := by
  induction j with
  | zero =>
    show onReg (US N enc U 0) (tens (initS init) (ket ⊥)) = Gv (onReg (U 0) (tens init (ket ⊥)))
    have h0 : US N enc U 0 = Sw * Uplus (U 0) * Sw := by simp [US]
    rw [h0, tens_initS, onReg_conj_Gv]
  | succ j ih =>
    have e1 : 2 * (j + 1) = 2 * j + 1 + 1 := by ring
    rw [e1]
    show onReg (US N enc U (2 * j + 1 + 1)) (liftW (cpO enc) (onReg (US N enc U (2 * j + 1))
        (liftW (cpO enc) (run (US N enc U) (cpO enc) (tens (initS init) (ket ⊥)) (2 * j))))) =
      Gv (onReg (U (j + 1)) (liftW (ciO N enc) (ciOState N enc init U j)))
    have h1 : US N enc U (2 * j + 1) = Copy N enc := by simp [US]
    have h2 : US N enc U (2 * j + 1 + 1) = Sw * Uplus (U (j + 1)) * Sw := by
      have : (2 * j + 1 + 1) % 2 = 0 := by omega
      have h3 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
      simp [US, this, h3]
    rw [h1, h2, ih, sim_step, onReg_conj_Gv]

end Sim3

theorem partC (nu : ℕ → ℕ → ℝ) (hnu : IsReachValidityBound nu)
    (N M k : ℕ) (enc : Fin M ↪ Bits k) (W : Type) [Fintype W] [DecidableEq W]
    (init : Hil (CPReg M k × W)) (U : ℕ → Op (CPReg M k × W)) (t : ℕ) (hNM : N < M) (ht : t < M)
    (hA : IsAlg init U) :
    ‖liftW (ciO N enc - ciObar N enc) (ciOState N enc init U t)‖ ≤
      nu (2 * t) M + 4 * Real.sqrt (2 * N / ((M : ℝ) - t)) := by
  set ψ := ciOState N enc init U t with hψ
  have hreach : IsReachedCP enc (W × Bits k) (2 * t) (Gv ψ) :=
    ⟨initS init, US N enc U, 2 * t, isAlg_sim N enc init U hA, le_refl _,
      (run_sim N enc init U t).symm⟩
  have hn : ‖ψ‖ ≤ 1 := by rw [← norm_Gv, norm_reached enc _ _ hreach]
  have hval := hnu.2 M k enc (W × Bits k) (2 * t) (Gv ψ) hreach
  have hG : Gv ψ - liftW (validProj (L := M) (k := k)) (Gv ψ) =
      Gv (ψ - liftW (validProj (L := M) (k := k)) ψ) := by
    rw [Gv_sub, validProj, Gv_ctrl _ (fun _ _ _ _ => rfl)]
  rw [hG, norm_Gv] at hval
  have h := core_bound N t enc hNM ht ψ (suppBig_ciOState N enc init U t) hn
  linarith
end L27

open scoped Matrix ComplexOrder


/-- The trace norm `Tr √(X†X)` via the continuous functional calculus. -/
noncomputable def tnc {κ : Type} [Fintype κ] [DecidableEq κ] (X : Matrix κ κ ℂ) : ℝ :=
  (cfc Real.sqrt (Xᴴ * X)).trace.re

open Matrix

namespace CQAux39T

open scoped MatrixOrder ComplexOrder

variable {κ : Type} [Fintype κ] [DecidableEq κ]

lemma spec_nonneg (M : Matrix κ κ ℂ) : ∀ x ∈ spectrum ℝ (Mᴴ * M), 0 ≤ x := by
  intro x hx
  have hA := posSemidef_conjTranspose_mul_self M
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  exact hA.eigenvalues_nonneg i

lemma sa (M : Matrix κ κ ℂ) : IsSelfAdjoint (Mᴴ * M) :=
  (posSemidef_conjTranspose_mul_self M).isHermitian

lemma fin_cont (M : Matrix κ κ ℂ) (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ (Mᴴ * M)) :=
  Matrix.finite_real_spectrum.continuousOn _

/-- `|M| = (M†M)^{1/2}`. -/
noncomputable def absM (M : Matrix κ κ ℂ) : Matrix κ κ ℂ := cfc Real.sqrt (Mᴴ * M)
/-- The pseudo-inverse of `|M|`. -/
noncomputable def pinvM (M : Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (Mᴴ * M)
/-- The support projection of `M†M`. -/
noncomputable def projM (M : Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  cfc (fun x : ℝ => if x = 0 then (0 : ℝ) else 1) (Mᴴ * M)
/-- The partial isometry of the polar decomposition `M = W |M|`. -/
noncomputable def polW (M : Matrix κ κ ℂ) : Matrix κ κ ℂ := M * pinvM M

lemma pinvM_herm (M : Matrix κ κ ℂ) : (pinvM M)ᴴ = pinvM M := by
  have : IsSelfAdjoint (pinvM M) := cfc_predicate _ _
  exact this

lemma projM_herm (M : Matrix κ κ ℂ) : (projM M)ᴴ = projM M := by
  have : IsSelfAdjoint (projM M) := cfc_predicate _ _
  exact this

lemma pinv_abs (M : Matrix κ κ ℂ) : pinvM M * absM M = projM M := by
  unfold pinvM absM projM
  rw [← cfc_mul _ _ _ (fin_cont M _) (fin_cont M _)]
  refine cfc_congr fun x hx => ?_
  have hx0 := spec_nonneg M x hx
  split_ifs with h
  · subst h; simp
  · have : Real.sqrt x ≠ 0 := by
      rw [Real.sqrt_ne_zero']; exact lt_of_le_of_ne hx0 (Ne.symm h)
    exact inv_mul_cancel₀ this

lemma mul_projM (M : Matrix κ κ ℂ) : M * projM M = M := by
  have h0 : (M * (1 - projM M))ᴴ * (M * (1 - projM M)) = 0 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, projM_herm]
    have e : (1 - projM M) * Mᴴ * (M * (1 - projM M)) = (1 - projM M) * (Mᴴ * M) * (1 - projM M) := by
      simp only [Matrix.mul_assoc]
    rw [e]
    have h1 : (1 - projM M) = cfc (fun x : ℝ => 1 - if x = 0 then (0 : ℝ) else 1) (Mᴴ * M) := by
      unfold projM
      rw [cfc_sub _ _ _ (fin_cont M _) (fin_cont M _), cfc_const_one ℝ (Mᴴ * M) (sa M)]
    rw [h1]
    calc cfc (fun x : ℝ => 1 - if x = 0 then (0 : ℝ) else 1) (Mᴴ * M) * (Mᴴ * M) *
          cfc (fun x : ℝ => 1 - if x = 0 then (0 : ℝ) else 1) (Mᴴ * M)
        = cfc (fun x : ℝ => 1 - if x = 0 then (0 : ℝ) else 1) (Mᴴ * M) *
            cfc (fun x : ℝ => x) (Mᴴ * M) *
          cfc (fun x : ℝ => 1 - if x = 0 then (0 : ℝ) else 1) (Mᴴ * M) := by
          rw [cfc_id' ℝ (Mᴴ * M) (sa M)]
      _ = cfc (fun x : ℝ => (1 - if x = 0 then (0 : ℝ) else 1) * x *
            (1 - if x = 0 then (0 : ℝ) else 1)) (Mᴴ * M) := by
          rw [← cfc_mul _ _ _ (fin_cont M _) (fin_cont M _),
            ← cfc_mul _ _ _ (fin_cont M _) (fin_cont M _)]
      _ = cfc (fun _ : ℝ => (0 : ℝ)) (Mᴴ * M) := by
          refine cfc_congr fun x _ => ?_
          split_ifs with h
          · subst h; simp
          · simp
      _ = 0 := cfc_zero ℝ _
  have h1 := (Matrix.conjTranspose_mul_self_eq_zero).mp h0
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h1
  exact h1.symm

lemma polW_abs (M : Matrix κ κ ℂ) : polW M * absM M = M := by
  unfold polW
  rw [Matrix.mul_assoc, pinv_abs, mul_projM]

lemma polW_star_polW (M : Matrix κ κ ℂ) : (polW M)ᴴ * polW M = projM M := by
  unfold polW
  rw [Matrix.conjTranspose_mul, pinvM_herm]
  have e : pinvM M * Mᴴ * (M * pinvM M) = pinvM M * (Mᴴ * M) * pinvM M := by
    simp only [Matrix.mul_assoc]
  rw [e]
  unfold pinvM projM
  calc cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (Mᴴ * M) * (Mᴴ * M) *
        cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (Mᴴ * M)
      = cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (Mᴴ * M) * cfc (fun x : ℝ => x) (Mᴴ * M) *
        cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (Mᴴ * M) := by rw [cfc_id' ℝ (Mᴴ * M) (sa M)]
    _ = cfc (fun x : ℝ => (Real.sqrt x)⁻¹ * x * (Real.sqrt x)⁻¹) (Mᴴ * M) := by
        rw [← cfc_mul _ _ _ (fin_cont M _) (fin_cont M _),
          ← cfc_mul _ _ _ (fin_cont M _) (fin_cont M _)]
    _ = cfc (fun x : ℝ => if x = 0 then (0 : ℝ) else 1) (Mᴴ * M) := by
        refine cfc_congr fun x hx => ?_
        have hx0 := spec_nonneg M x hx
        split_ifs with h
        · subst h; simp
        · have hs : Real.sqrt x ≠ 0 := by
            rw [Real.sqrt_ne_zero']; exact lt_of_le_of_ne hx0 (Ne.symm h)
          have h2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0
          calc (Real.sqrt x)⁻¹ * x * (Real.sqrt x)⁻¹
              = (Real.sqrt x)⁻¹ * (Real.sqrt x * Real.sqrt x) * (Real.sqrt x)⁻¹ := by rw [h2]
            _ = 1 := by field_simp

lemma polW_star_M (M : Matrix κ κ ℂ) : (polW M)ᴴ * M = absM M := by
  unfold polW
  rw [Matrix.conjTranspose_mul, pinvM_herm, Matrix.mul_assoc]
  unfold pinvM absM
  calc cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (Mᴴ * M) * (Mᴴ * M)
      = cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (Mᴴ * M) * cfc (fun x : ℝ => x) (Mᴴ * M) := by
        rw [cfc_id' ℝ (Mᴴ * M) (sa M)]
    _ = cfc (fun x : ℝ => (Real.sqrt x)⁻¹ * x) (Mᴴ * M) := by
        rw [← cfc_mul _ _ _ (fin_cont M _) (fin_cont M _)]
    _ = cfc Real.sqrt (Mᴴ * M) := by
        refine cfc_congr fun x hx => ?_
        have hx0 := spec_nonneg M x hx
        by_cases h : x = 0
        · subst h; simp
        · have hs : Real.sqrt x ≠ 0 := by
            rw [Real.sqrt_ne_zero']; exact lt_of_le_of_ne hx0 (Ne.symm h)
          have h2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0
          calc (Real.sqrt x)⁻¹ * x = (Real.sqrt x)⁻¹ * (Real.sqrt x * Real.sqrt x) := by rw [h2]
            _ = Real.sqrt x := by field_simp

lemma traceNorm_eq_polW (M : Matrix κ κ ℂ) :
    tnc M = ((polW M)ᴴ * M).trace.re := by
  rw [polW_star_M]; rfl

lemma projM_idem (M : Matrix κ κ ℂ) : projM M * projM M = projM M := by
  unfold projM
  rw [← cfc_mul _ _ _ (fin_cont M _) (fin_cont M _)]
  refine cfc_congr fun x _ => ?_
  split_ifs <;> simp

lemma one_sub_proj_psd {Q : Matrix κ κ ℂ} (hQ : Qᴴ = Q) (hQQ : Q * Q = Q) :
    (1 - Q).PosSemidef := by
  have : 1 - Q = (1 - Q)ᴴ * (1 - Q) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQ, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hQQ]
    abel
  rw [this]
  exact posSemidef_conjTranspose_mul_self _

lemma pinv_proj (M : Matrix κ κ ℂ) : pinvM M * projM M = pinvM M := by
  unfold pinvM projM
  rw [← cfc_mul _ _ _ (fin_cont M _) (fin_cont M _)]
  refine cfc_congr fun x _ => ?_
  split_ifs with h
  · subst h; simp
  · simp

lemma polW_polW_star_idem (M : Matrix κ κ ℂ) :
    polW M * (polW M)ᴴ * (polW M * (polW M)ᴴ) = polW M * (polW M)ᴴ := by
  have e : polW M * (polW M)ᴴ * (polW M * (polW M)ᴴ) =
      polW M * ((polW M)ᴴ * polW M) * (polW M)ᴴ := by simp only [Matrix.mul_assoc]
  rw [e, polW_star_polW]
  have h : polW M * projM M = polW M := by
    unfold polW; rw [Matrix.mul_assoc, pinv_proj]
  rw [h]

lemma one_sub_WWs_psd (M : Matrix κ κ ℂ) : (1 - polW M * (polW M)ᴴ).PosSemidef := by
  apply one_sub_proj_psd
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  · exact polW_polW_star_idem M

lemma one_sub_WsW_psd (M : Matrix κ κ ℂ) : (1 - (polW M)ᴴ * polW M).PosSemidef := by
  rw [polW_star_polW]
  exact one_sub_proj_psd (projM_herm M) (projM_idem M)

lemma absM_psd (M : Matrix κ κ ℂ) : (absM M).PosSemidef := by
  rw [← Matrix.nonneg_iff_posSemidef]
  unfold absM
  exact cfc_nonneg fun x _ => Real.sqrt_nonneg x


/-- Hölder-type bound: `|Tr(XP)| ≤ s Tr P` for `P ≥ 0` and `X†X ≤ s²`. -/
lemma abs_trace_mul_psd_le (X P : Matrix κ κ ℂ) (hP : P.PosSemidef) (s : ℝ) (hs : 0 ≤ s)
    (hX : (((s ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - Xᴴ * X).PosSemidef) :
    ‖(X * P).trace‖ ≤ s * P.trace.re := by
  obtain ⟨V, d, hspec, hVV, hVV', hdnn, htrP⟩ : ∃ (V : Matrix κ κ ℂ) (d : κ → ℝ),
      P = V * Matrix.diagonal (fun k => (d k : ℂ)) * Vᴴ ∧ Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
        (∀ k, 0 ≤ d k) ∧ P.trace.re = ∑ k, d k := by
    refine ⟨(hP.isHermitian.eigenvectorUnitary : Matrix κ κ ℂ), hP.isHermitian.eigenvalues,
      ?_, ?_, ?_, hP.eigenvalues_nonneg, ?_⟩
    · have := hP.isHermitian.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at this
      exact this
    · have := (hP.isHermitian.eigenvectorUnitary).2
      rw [Matrix.mem_unitaryGroup_iff'] at this
      exact this
    · have := (hP.isHermitian.eigenvectorUnitary).2
      rw [Matrix.mem_unitaryGroup_iff] at this
      exact this
    · rw [hP.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
      simp
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix κ κ ℂ, Y = Vᴴ * X * V := ⟨_, rfl⟩
  have htr : (X * P).trace = ∑ k, Y k k * (d k : ℂ) := by
    rw [hspec]
    have e : X * (V * Matrix.diagonal (fun k => (d k : ℂ)) * Vᴴ) =
        (X * V * Matrix.diagonal (fun k => (d k : ℂ))) * Vᴴ := by simp only [Matrix.mul_assoc]
    rw [e, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hY, Matrix.trace]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_diagonal]
  have hpsd : (((s ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - Yᴴ * Y).PosSemidef := by
    have h := hX.conjTranspose_mul_mul_same V
    have e : Vᴴ * (((s ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - Xᴴ * X) * V =
        ((s ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - Yᴴ * Y := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVV,
        sub_right_inj, hY, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
      have e2 : Vᴴ * (Xᴴ * V) * (Vᴴ * X * V) = Vᴴ * Xᴴ * (V * Vᴴ) * X * V := by
        simp only [Matrix.mul_assoc]
      rw [e2, hVV', Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    rw [e] at h
    exact h
  -- the diagonal entries of `Y` are bounded by `s`
  have hYkk : ∀ k, ‖Y k k‖ ≤ s := by
    intro k
    have h0 : 0 ≤ (((s ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - Yᴴ * Y) k k := hpsd.diag_nonneg
    have hre := (Complex.nonneg_iff.mp h0).1
    have hent : ((((s ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - Yᴴ * Y) k k).re =
        s ^ 2 - ∑ j, ‖Y j k‖ ^ 2 := by
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        Matrix.mul_apply, Complex.sub_re, Complex.ofReal_re, Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
        Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hent] at hre
    have hle : ‖Y k k‖ ^ 2 ≤ ∑ j, ‖Y j k‖ ^ 2 :=
      Finset.single_le_sum (f := fun j => ‖Y j k‖ ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ k)
    have : ‖Y k k‖ ^ 2 ≤ s ^ 2 := by linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hs (by norm_num)).mp this
  rw [htr, htrP]
  calc ‖∑ k, Y k k * (d k : ℂ)‖ ≤ ∑ k, ‖Y k k * (d k : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ k, s * d k := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hdnn k)]
        exact mul_le_mul_of_nonneg_right (hYkk k) (hdnn k)
    _ = s * ∑ k, d k := by rw [Finset.mul_sum]


lemma psd_smul_nonneg {A : Matrix κ κ ℂ} (hA : A.PosSemidef) {r : ℝ} (hr : 0 ≤ r) :
    (((r : ℝ) : ℂ) • A).PosSemidef :=
  hA.smul (Complex.zero_le_real.mpr hr)

/-- **Key estimate.** If `U` is unitary and `‖U − c‖ ≤ s` (in the form `(U−c)†(U−c) ≤ s²`), then
`‖U Z U† − Z‖₁ ≤ 2 s ‖Z‖₁`. -/
lemma conj_sub_bound (U Z : Matrix κ κ ℂ) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) (c : ℂ) (s : ℝ)
    (hs : 0 ≤ s)
    (hUc : (((s ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - (U - c • 1)ᴴ * (U - c • 1)).PosSemidef) :
    tnc (U * Z * Uᴴ - Z) ≤ 2 * s * tnc Z := by
  obtain ⟨M, hM⟩ : ∃ M, M = U * Z * Uᴴ - Z := ⟨_, rfl⟩
  rw [← hM]
  obtain ⟨W, hW⟩ : ∃ W, W = polW M := ⟨_, rfl⟩
  have hWW : (1 - W * Wᴴ).PosSemidef := by rw [hW]; exact one_sub_WWs_psd M
  obtain ⟨E, hE⟩ : ∃ E, E = U - c • (1 : Matrix κ κ ℂ) := ⟨_, rfl⟩
  rw [← hE] at hUc
  set S : Matrix κ κ ℂ := ((s ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) with hS
  -- the operator `B` with `Tr(W† M) = Tr(B Z)`
  set B : Matrix κ κ ℂ := Uᴴ * Wᴴ * U - Wᴴ with hB
  have htrace : (Wᴴ * M).trace = (B * Z).trace := by
    rw [hM, hB, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_sub]
    congr 1
    rw [show Wᴴ * (U * Z * Uᴴ) = (Wᴴ * U * Z) * Uᴴ by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  -- `B = U† (A − A')`
  set A : Matrix κ κ ℂ := Wᴴ * E with hA
  set A' : Matrix κ κ ℂ := E * Wᴴ with hA'
  have hBA : B = Uᴴ * (A - A') := by
    rw [hB, hA, hA', hE]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, ← Matrix.mul_assoc, hU1]
    abel
  have hBB : Bᴴ * B = (A - A')ᴴ * (A - A') := by
    rw [hBA, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [show (A - A')ᴴ * U * (Uᴴ * (A - A')) = (A - A')ᴴ * (U * Uᴴ) * (A - A') by
      simp only [Matrix.mul_assoc], hU2, Matrix.mul_one]
  -- `S − A†A ≥ 0` and `S − A'†A' ≥ 0`
  have hAA : (S - Aᴴ * A).PosSemidef := by
    have e : S - Aᴴ * A = (S - Eᴴ * E) + Eᴴ * (1 - W * Wᴴ) * E := by
      rw [hA, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      abel
    rw [e]
    exact hUc.add (hWW.conjTranspose_mul_mul_same E)
  have hAA' : (S - A'ᴴ * A').PosSemidef := by
    have e : S - A'ᴴ * A' = ((s ^ 2 : ℝ) : ℂ) • (1 - W * Wᴴ) + W * (S - Eᴴ * E) * Wᴴ := by
      rw [hA', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hS]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc, smul_sub,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul]
      abel
    rw [e]
    have h2 := hUc.mul_mul_conjTranspose_same W
    exact (psd_smul_nonneg hWW (sq_nonneg s)).add h2
  -- `4 s² − B†B ≥ 0`
  have hB4 : ((((2 * s) ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - Bᴴ * B).PosSemidef := by
    rw [hBB]
    have e : (((2 * s) ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - (A - A')ᴴ * (A - A') =
        ((2 : ℝ) : ℂ) • (S - Aᴴ * A) + ((2 : ℝ) : ℂ) • (S - A'ᴴ * A') + (A + A')ᴴ * (A + A') := by
      rw [hS, Matrix.conjTranspose_sub, Matrix.conjTranspose_add]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, smul_sub,
        smul_add, smul_smul]
      have : ((2 * s) ^ 2 : ℝ) = 2 * s ^ 2 + 2 * s ^ 2 := by ring
      rw [this, Complex.ofReal_add, add_smul]
      simp only [Complex.ofReal_mul]
      module
    rw [e]
    exact ((psd_smul_nonneg hAA (by norm_num)).add (psd_smul_nonneg hAA' (by norm_num))).add
      (posSemidef_conjTranspose_mul_self _)
  -- Hölder with the polar decomposition of `Z`
  obtain ⟨WZ, hWZ⟩ : ∃ WZ, WZ = polW Z := ⟨_, rfl⟩
  have hZ : Z = WZ * absM Z := by rw [hWZ, polW_abs]
  have hWZ1 : (1 - WZᴴ * WZ).PosSemidef := by rw [hWZ]; exact one_sub_WsW_psd Z
  have hX : ((((2 * s) ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - (B * WZ)ᴴ * (B * WZ)).PosSemidef := by
    have e : (((2 * s) ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - (B * WZ)ᴴ * (B * WZ) =
        WZᴴ * ((((2 * s) ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - Bᴴ * B) * WZ +
          (((2 * s) ^ 2 : ℝ) : ℂ) • (1 - WZᴴ * WZ) := by
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.one_mul, smul_sub, Matrix.mul_assoc]
      abel
    rw [e]
    exact (hB4.conjTranspose_mul_mul_same WZ).add (psd_smul_nonneg hWZ1 (sq_nonneg _))
  have hmain := abs_trace_mul_psd_le (B * WZ) (absM Z) (absM_psd Z) (2 * s) (by linarith) hX
  have htrZ : (B * Z).trace = (B * WZ * absM Z).trace := by
    conv_lhs => rw [hZ]
    rw [Matrix.mul_assoc]
  rw [traceNorm_eq_polW, ← hW, htrace, htrZ]
  calc ((B * WZ * absM Z).trace).re ≤ ‖(B * WZ * absM Z).trace‖ := Complex.re_le_norm _
    _ ≤ 2 * s * (absM Z).trace.re := hmain
    _ = 2 * s * tnc Z := rfl



end CQAux39T

namespace CQAux39T

open scoped MatrixOrder ComplexOrder

section tn

variable {κ : Type} [Fintype κ] [DecidableEq κ]

local notation "N" => tnc

lemma hold_contr (W Z : Matrix κ κ ℂ) (hW : (1 - W * Wᴴ).PosSemidef) :
    ‖(Wᴴ * Z).trace‖ ≤ N Z := by
  obtain ⟨WZ, hWZ⟩ : ∃ WZ, WZ = polW Z := ⟨_, rfl⟩
  have hZ : Z = WZ * absM Z := by rw [hWZ, polW_abs]
  have hWZ1 : (1 - WZᴴ * WZ).PosSemidef := by rw [hWZ]; exact one_sub_WsW_psd Z
  have hX : ((((1 : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - (Wᴴ * WZ)ᴴ * (Wᴴ * WZ)).PosSemidef := by
    have e : ((((1 : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - (Wᴴ * WZ)ᴴ * (Wᴴ * WZ)) =
        WZᴴ * (1 - W * Wᴴ) * WZ + (1 - WZᴴ * WZ) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [one_pow, Complex.ofReal_one, one_smul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_one, Matrix.mul_assoc]
      abel
    rw [e]
    exact (hW.conjTranspose_mul_mul_same WZ).add hWZ1
  have h := abs_trace_mul_psd_le (Wᴴ * WZ) (absM Z) (absM_psd Z) 1 zero_le_one hX
  rw [one_mul] at h
  have e2 : (Wᴴ * Z).trace = (Wᴴ * WZ * absM Z).trace := by
    conv_lhs => rw [hZ]
    rw [Matrix.mul_assoc]
  rw [e2]
  exact h

lemma tn_nonneg (A : Matrix κ κ ℂ) : 0 ≤ N A := by
  have h := (absM_psd A).trace_nonneg
  exact (Complex.nonneg_iff.mp h).1

lemma tn_add (A B : Matrix κ κ ℂ) : N (A + B) ≤ N A + N B := by
  rw [traceNorm_eq_polW]
  have hW := one_sub_WWs_psd (A + B)
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  have h1 := hold_contr (polW (A + B)) A hW
  have h2 := hold_contr (polW (A + B)) B hW
  have h3 := Complex.re_le_norm ((polW (A + B))ᴴ * A).trace
  have h4 := Complex.re_le_norm ((polW (A + B))ᴴ * B).trace
  linarith

lemma tn_conj_unitary (U Y : Matrix κ κ ℂ) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) :
    N (U * Y * Uᴴ) ≤ N Y := by
  rw [traceNorm_eq_polW]
  set W := polW (U * Y * Uᴴ) with hWdef
  have hW := one_sub_WWs_psd (U * Y * Uᴴ)
  rw [← hWdef] at hW
  set V := Uᴴ * W * U with hV
  have hVc : (1 - V * Vᴴ).PosSemidef := by
    have hU2' : ∀ X : Matrix κ κ ℂ, U * (Uᴴ * X) = X := by
      intro X; rw [← Matrix.mul_assoc, hU2, Matrix.one_mul]
    have e : 1 - V * Vᴴ = Uᴴ * (1 - W * Wᴴ) * U := by
      rw [hV, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU1]
      simp only [Matrix.mul_assoc, hU2']
    rw [e]
    have := hW.conjTranspose_mul_mul_same U
    exact this
  have htr : (Wᴴ * (U * Y * Uᴴ)).trace = (Vᴴ * Y).trace := by
    rw [hV, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [show Wᴴ * (U * Y * Uᴴ) = (Wᴴ * U * Y) * Uᴴ by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [htr]
  exact (Complex.re_le_norm _).trans (hold_contr V Y hVc)

lemma absM_smul (c : ℂ) (A : Matrix κ κ ℂ) : absM (c • A) = (‖c‖ : ℂ) • absM A := by
  unfold absM
  have e : (c • A)ᴴ * (c • A) = ((‖c‖ ^ 2 : ℝ) : ℂ) • (Aᴴ * A) := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  rw [e, Complex.coe_smul, ← cfc_comp_smul (‖c‖ ^ 2) Real.sqrt (Aᴴ * A)
    Real.continuous_sqrt.continuousOn (sa A)]
  rw [cfc_congr (g := fun x => ‖c‖ * Real.sqrt x) (fun x hx => by
    simp only [smul_eq_mul]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)])]
  rw [cfc_const_mul _ _ _ (fin_cont A _), Complex.coe_smul]

lemma tn_smul (c : ℂ) (A : Matrix κ κ ℂ) : N (c • A) = ‖c‖ * N A := by
  show (absM (c • A)).trace.re = ‖c‖ * (absM A).trace.re
  rw [absM_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

lemma tn_neg (A : Matrix κ κ ℂ) : N (-A) = N A := by
  rw [show -A = (-1 : ℂ) • A by simp, tn_smul]
  simp

lemma tn_sub_comm (A B : Matrix κ κ ℂ) : N (A - B) = N (B - A) := by
  rw [← tn_neg, neg_sub]

lemma tn_sum {ι' : Type} (s : Finset ι') (f : ι' → Matrix κ κ ℂ) :
    N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [show (0 : Matrix κ κ ℂ) = (0 : ℂ) • (0 : Matrix κ κ ℂ) by simp, tn_smul]
    simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (tn_add _ _).trans (by linarith)

end tn


section bridge

variable {κ : Type} [Fintype κ] [DecidableEq κ]

lemma traceNorm_eq_tnc (X : Matrix κ κ ℂ) : WeldedTreeLB.traceNorm X = tnc X := by
  unfold WeldedTreeLB.traceNorm tnc
  set hA := Matrix.isHermitian_conjTranspose_mul_self X
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  set U : Matrix κ κ ℂ := (hA.eigenvectorUnitary : Matrix κ κ ℂ)
  have hUU : star U * U = 1 := by
    have := (hA.eigenvectorUnitary).2
    rw [Matrix.mem_unitaryGroup_iff'] at this
    exact this
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul, Matrix.trace_diagonal,
    Complex.re_sum]
  simp

/-- For `Y ≥ 0`, `‖Y‖₁ = Tr Y`. -/
lemma tnc_psd {Y : Matrix κ κ ℂ} (hY : Y.PosSemidef) : tnc Y = Y.trace.re := by
  apply le_antisymm
  · rw [traceNorm_eq_polW]
    have hW := one_sub_WWs_psd Y
    have hX : ((((1 : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) -
        ((polW Y)ᴴ)ᴴ * (polW Y)ᴴ).PosSemidef := by
      rw [Matrix.conjTranspose_conjTranspose]
      simpa using hW
    have h := abs_trace_mul_psd_le (polW Y)ᴴ Y hY 1 zero_le_one hX
    rw [one_mul] at h
    exact (Complex.re_le_norm _).trans h
  · have h1 : (1 - (1 : Matrix κ κ ℂ) * (1 : Matrix κ κ ℂ)ᴴ).PosSemidef := by
      simp only [Matrix.conjTranspose_one, Matrix.mul_one, sub_self]
      exact Matrix.PosSemidef.zero
    have h := hold_contr 1 Y h1
    rw [Matrix.conjTranspose_one, Matrix.one_mul] at h
    exact (Complex.re_le_norm _).trans h

lemma tnc_vecMulVec (x : κ → ℂ) : tnc (Matrix.vecMulVec x (star x)) = (star x ⬝ᵥ x).re := by
  rw [tnc_psd (Matrix.posSemidef_vecMulVec_self_star x), Matrix.trace_vecMulVec,
    dotProduct_comm]

end bridge

end CQAux39T

namespace C28

open WeldedTreeLB CQAux39T L27

open scoped Matrix ComplexOrder ComplexConjugate

/-! ### The trace norm through the characteristic polynomial -/

lemma sum_sqrt_eig {κ : Type} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℂ) (hA : A.IsHermitian) :
    ∑ i, Real.sqrt (hA.eigenvalues i) =
      (A.charpoly.roots.map (fun c : ℂ => Real.sqrt c.re)).sum := by
  rw [hA.roots_charpoly_eq_eigenvalues, Multiset.map_map, Finset.sum_eq_multiset_sum]
  congr 1

lemma tn_charpoly {κ : Type} [Fintype κ] [DecidableEq κ] (X : Matrix κ κ ℂ) :
    WeldedTreeLB.traceNorm X =
      ((Xᴴ * X).charpoly.roots.map (fun c : ℂ => Real.sqrt c.re)).sum := by
  unfold WeldedTreeLB.traceNorm
  exact sum_sqrt_eig _ _

/-- The trace norm is invariant under conjugation by an isometry. -/
lemma tn_iso {S B : Type} [Fintype S] [DecidableEq S] [Fintype B] [DecidableEq B]
    (Γ : Matrix B S ℂ) (hΓ : Γᴴ * Γ = 1) (X : Matrix S S ℂ) :
    WeldedTreeLB.traceNorm (Γ * X * Γᴴ) = WeldedTreeLB.traceNorm X := by
  rw [tn_charpoly, tn_charpoly]
  have e1 : (Γ * X * Γᴴ)ᴴ * (Γ * X * Γᴴ) = Γ * ((Xᴴ * X) * Γᴴ) := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Γᴴ Γ, hΓ, Matrix.one_mul]
  have e2 : (Xᴴ * X) * Γᴴ * Γ = Xᴴ * X := by rw [Matrix.mul_assoc, hΓ, Matrix.mul_one]
  have hc := Matrix.charpoly_mul_comm' Γ ((Xᴴ * X) * Γᴴ)
  rw [e2] at hc
  rw [e1]
  have hr := congrArg (fun p : Polynomial ℂ => (p.roots.map (fun c : ℂ => Real.sqrt c.re)).sum) hc
  rw [Polynomial.roots_mul ((Polynomial.monic_X_pow _).mul (Matrix.charpoly_monic _)).ne_zero,
    Polynomial.roots_mul ((Polynomial.monic_X_pow _).mul (Matrix.charpoly_monic _)).ne_zero,
    Polynomial.roots_X_pow, Polynomial.roots_X_pow] at hr
  simpa [Multiset.map_nsmul, Multiset.sum_nsmul] using hr

/-! ### `½‖ρ_ψ − ρ_φ‖₁ ≤ ‖ψ − φ‖` -/

section Red

variable {R D : Type} [Fintype R] [DecidableEq R] [Fintype D] [DecidableEq D]

/-- `R(u, v) = Tr_D |u⟩⟨v|`. -/
noncomputable def Rm (u v : Hil (R × D)) : Matrix R R ℂ :=
  fun a b => ∑ d, u (a, d) * conj (v (b, d))

lemma reduced_eq_Rm (ψ : Hil (R × D)) : reduced ψ = Rm ψ ψ := rfl

lemma Rm_sub (ψ φ : Hil (R × D)) : Rm ψ ψ - Rm φ φ = Rm ψ (ψ - φ) + Rm (ψ - φ) φ := by
  ext a b
  simp only [Rm, Matrix.sub_apply, Matrix.add_apply, PiLp.sub_apply, map_sub, mul_sub, sub_mul,
    Finset.sum_sub_distrib]
  ring

lemma norm_mulVec_le (W : Matrix R R ℂ) (hW : (1 - Wᴴ * W).PosSemidef) (x : Hil R) :
    ‖ofMat W x‖ ≤ ‖x‖ := by
  have h := hW.dotProduct_mulVec_nonneg x.ofLp
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, sub_nonneg] at h
  have h2 : ‖ofMat W x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    have e1 : (inner ℂ (ofMat W x) (ofMat W x) : ℂ) = star (W *ᵥ x.ofLp) ⬝ᵥ (W *ᵥ x.ofLp) := by
      rw [inner_eq_sum]
      simp only [dotProduct, Pi.star_apply, RCLike.star_def]
      apply Finset.sum_congr rfl
      intro i _
      rw [ofMat_apply]
      rfl
    have e2 : (inner ℂ x x : ℂ) = star x.ofLp ⬝ᵥ x.ofLp := by
      rw [inner_eq_sum]
      simp only [dotProduct, Pi.star_apply, RCLike.star_def]
    rw [e1, e2]
    exact (Complex.le_def.mp h).1
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp h2

lemma tn_Rm_le (u v : Hil (R × D)) : WeldedTreeLB.traceNorm (Rm u v) ≤ ‖u‖ * ‖v‖ := by
  rw [traceNorm_eq_tnc, traceNorm_eq_polW]
  set W := polW (Rm u v) with hWdef
  have hW : (1 - Wᴴ * W).PosSemidef := one_sub_WsW_psd _
  have htr : (Wᴴ * Rm u v).trace = ∑ d, inner ℂ (ofMat W (sliceD v d)) (sliceD u d) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Rm,
      inner_eq_sum, ofMat_apply, sliceD_apply]
    calc ∑ y, ∑ x, star (W x y) * ∑ i, u.ofLp (x, i) * conj (v.ofLp (y, i))
        = ∑ y, ∑ x, ∑ i, star (W x y) * (u.ofLp (x, i) * conj (v.ofLp (y, i))) := by
          simp only [Finset.mul_sum]
      _ = ∑ y, ∑ i, ∑ x, star (W x y) * (u.ofLp (x, i) * conj (v.ofLp (y, i))) :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ i, ∑ y, ∑ x, star (W x y) * (u.ofLp (x, i) * conj (v.ofLp (y, i))) :=
          Finset.sum_comm
      _ = ∑ i, ∑ x, ∑ y, star (W x y) * (u.ofLp (x, i) * conj (v.ofLp (y, i))) :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ i, ∑ x, conj (∑ y, W x y * v.ofLp (y, i)) * u.ofLp (x, i) := by
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro x _
          rw [map_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro y _
          rw [map_mul, RCLike.star_def]
          ring
  rw [htr]
  calc (∑ d, inner ℂ (ofMat W (sliceD v d)) (sliceD u d)).re
      ≤ ‖∑ d, inner ℂ (ofMat W (sliceD v d)) (sliceD u d)‖ := Complex.re_le_norm _
    _ ≤ ∑ d, ‖inner ℂ (ofMat W (sliceD v d)) (sliceD u d)‖ := norm_sum_le _ _
    _ ≤ ∑ d, ‖sliceD u d‖ * ‖sliceD v d‖ := by
        apply Finset.sum_le_sum
        intro d _
        calc ‖inner ℂ (ofMat W (sliceD v d)) (sliceD u d)‖
            ≤ ‖ofMat W (sliceD v d)‖ * ‖sliceD u d‖ := norm_inner_le_norm _ _
          _ ≤ ‖sliceD v d‖ * ‖sliceD u d‖ :=
              mul_le_mul_of_nonneg_right (norm_mulVec_le W hW _) (norm_nonneg _)
          _ = ‖sliceD u d‖ * ‖sliceD v d‖ := mul_comm _ _
    _ ≤ Real.sqrt (∑ d, ‖sliceD u d‖ ^ 2) * Real.sqrt (∑ d, ‖sliceD v d‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = ‖u‖ * ‖v‖ := by
        rw [← norm_sq_sliceD, ← norm_sq_sliceD, Real.sqrt_sq (norm_nonneg _),
          Real.sqrt_sq (norm_nonneg _)]

lemma tn_reduced_sub (ψ φ : Hil (R × D)) (hψ : ‖ψ‖ ≤ 1) (hφ : ‖φ‖ ≤ 1) :
    (1 / 2 : ℝ) * WeldedTreeLB.traceNorm (reduced ψ - reduced φ) ≤ ‖ψ - φ‖ := by
  rw [reduced_eq_Rm, reduced_eq_Rm, Rm_sub, traceNorm_eq_tnc]
  have h := tn_add (Rm ψ (ψ - φ)) (Rm (ψ - φ) φ)
  have h1 := tn_Rm_le ψ (ψ - φ)
  have h2 := tn_Rm_le (ψ - φ) φ
  rw [traceNorm_eq_tnc] at h1 h2
  have hn : 0 ≤ ‖ψ - φ‖ := norm_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hψ hn, mul_le_mul_of_nonneg_left hφ hn]

end Red

end C28

namespace C28

open WeldedTreeLB CQAux39T L27

open scoped Matrix ComplexOrder ComplexConjugate

section Emb

variable {M k : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-- The embedding `G` for an arbitrary oracle-internal register `D`. -/
noncomputable def GD {D : Type} (ψ : Hil ((CPReg M k × W) × D)) :
    Hil ((CPReg M k × (W × Bits k)) × D) :=
  WithLp.toLp 2 fun p => if p.1.1.2.2 = zb then
    ψ (((p.1.1.1, p.1.1.2.1, p.1.2.2), p.1.2.1), p.2) else 0

lemma GD_apply {D : Type} (ψ : Hil ((CPReg M k × W) × D)) (b : Bool) (x : Fin M) (z : Bits k)
    (w : W) (e : Bits k) (d : D) :
    GD ψ (((b, x, z), (w, e)), d) = if z = zb then ψ (((b, x, e), w), d) else 0 := rfl

lemma Gv_eq_GD (ψ : Hil ((CPReg M k × W) × PPerm M)) : Gv ψ = GD ψ := rfl

lemma onReg_conj_GD {D : Type} [Fintype D] [DecidableEq D] (V : Op (CPReg M k × W))
    (φ : Hil ((CPReg M k × W) × D)) :
    onReg (Sw * Uplus V * Sw) (GD φ) = GD (onReg V φ) := by
  ext ⟨⟨⟨b, x, z⟩, ⟨w, e⟩⟩, I⟩
  rw [onReg_apply, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, Sw_apply]
  simp only [swf]
  rw [Uplus_apply, GD_apply, onReg_apply]
  have hs : sliceE ((Sw : Op (CPReg M k × (W × Bits k))) (sliceD (GD φ) I)) z =
      if z = zb then sliceD φ I else 0 := by
    ext ⟨⟨b', x', z'⟩, w'⟩
    rw [sliceE_apply, Sw_apply]
    simp only [swf]
    rw [sliceD_apply, GD_apply]
    split_ifs <;> simp [sliceD_apply]
  rw [hs]
  split_ifs
  · rfl
  · rw [map_zero]; rfl

lemma tens_initS_D {D : Type} [Fintype D] [DecidableEq D] (init : Hil (CPReg M k × W)) (d0 : D) :
    tens (initS init) (ket d0) = GD (tens init (ket d0)) := by
  ext ⟨⟨⟨b, x, z⟩, ⟨w, e⟩⟩, I⟩
  rw [GD_apply]
  simp only [tens, initS]
  split_ifs <;> simp

/-- The left inverse `κ` of the embedding of labels. -/
def kap (r : CPReg M k × (W × Bits k)) : CPReg M k × W := ((r.1.1, r.1.2.1, r.2.2), r.2.1)

/-- The isometry `Γ` with `Γ|b, x, z, w⟩ = |b, x, 0, w, z⟩`. -/
noncomputable def Gam (M k : ℕ) (W : Type) [DecidableEq W] : Matrix (CPReg M k × (W × Bits k)) (CPReg M k × W) ℂ :=
  fun r' r => if r'.1.2.2 = zb ∧ r = kap r' then 1 else 0

lemma Gam_star_Gam : (Gam M k W)ᴴ * Gam M k W = 1 := by
  ext r s
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, Gam]
  obtain ⟨⟨b, x, z⟩, w⟩ := r
  rw [Finset.sum_eq_single (((b, x, zb), (w, z)) : CPReg M k × (W × Bits k))]
  · by_cases h : ((b, x, z), w) = s
    · subst h; simp [kap]
    · rw [if_neg h]
      simp only [kap, true_and]
      split_ifs with h1 h2 <;> simp_all
  · intro r' _ hr'
    obtain ⟨⟨b', x', z'⟩, w', e'⟩ := r'
    simp only [kap]
    split_ifs with h1 h2 <;> simp_all
  · intro h; exact absurd (Finset.mem_univ _) h

lemma Gam_conj_apply (X : Matrix (CPReg M k × W) (CPReg M k × W) ℂ)
    (r1 r2 : CPReg M k × (W × Bits k)) :
    (Gam M k W * X * (Gam M k W)ᴴ) r1 r2 =
      if r1.1.2.2 = zb ∧ r2.1.2.2 = zb then X (kap r1) (kap r2) else 0 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Gam]
  have h1 : ∀ s2, (∑ s1, (if r1.1.2.2 = zb ∧ s1 = kap r1 then (1 : ℂ) else 0) * X s1 s2) =
      if r1.1.2.2 = zb then X (kap r1) s2 else 0 := by
    intro s2
    by_cases hz : r1.1.2.2 = zb
    · simp [hz]
    · simp [hz]
  simp only [h1]
  by_cases hz1 : r1.1.2.2 = zb <;> by_cases hz2 : r2.1.2.2 = zb <;> simp [hz1, hz2]

lemma reduced_GD {D : Type} [Fintype D] (ψ : Hil ((CPReg M k × W) × D)) :
    reduced (GD ψ) = Gam M k W * reduced ψ * (Gam M k W)ᴴ := by
  ext r1 r2
  rw [Gam_conj_apply]
  obtain ⟨⟨b1, x1, z1⟩, w1, e1⟩ := r1
  obtain ⟨⟨b2, x2, z2⟩, w2, e2⟩ := r2
  simp only [reduced, GD_apply, kap]
  by_cases h1 : z1 = zb <;> by_cases h2 : z2 = zb <;> simp [h1, h2]

end Emb

/-! ### The permutation-oracle simulation of the injection oracle -/

section PermSim

variable {M k : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-- The restriction `f_π = π|_{[N]}` of a permutation of `[M]`. -/
def restr (N : ℕ) (π : Equiv.Perm (Fin M)) : InjDom N M ↪ Fin M :=
  ⟨fun u => π u.1, fun u v h => Subtype.ext (π.injective h)⟩

lemma permOracle_apply (enc : Fin M ↪ Bits k) (π : Equiv.Perm (Fin M)) (v : Hil (CPReg M k × Unit))
    (a : CPReg M k) (u : Unit) :
    permOracle enc π v (a, u) =
      v ((a.1, a.2.1, bxor a.2.2 (enc (if a.1 then π.symm a.2.1 else π a.2.1))), u) := by
  rw [permOracle, basisMap_apply_invol]
  intro p
  obtain ⟨⟨b, x, z⟩, u⟩ := p
  simp only [bxor_bxor]

open Classical in
/-- The answer shift of the injection oracle. -/
noncomputable def injz (N : ℕ) (enc : Fin M ↪ Bits k) (f : InjDom N M ↪ Fin M) (a : CPReg M k) :
    Bits k :=
  if a.1 then
    (if h : ∃ u, f u = a.2.1 then bxor a.2.2 (enc (Classical.choose h).1) else a.2.2)
  else
    (if h : a.2.1.val < N then bxor a.2.2 (enc (f ⟨a.2.1, h⟩)) else a.2.2)

lemma injOracle_apply (N : ℕ) (enc : Fin M ↪ Bits k) (f : InjDom N M ↪ Fin M)
    (v : Hil (CPReg M k × Unit)) (a : CPReg M k) (u : Unit) :
    injOracle enc f v (a, u) = v ((a.1, a.2.1, injz N enc f a), u) := by
  rw [injOracle, basisMap_apply_invol]
  · rfl
  · intro p
    obtain ⟨⟨b, x, z⟩, u⟩ := p
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> split_ifs <;>
      simp [bxor_bxor]

lemma perm_key (N : ℕ) (enc : Fin M ↪ Bits k) (π : Equiv.Perm (Fin M)) (b : Bool) (x : Fin M)
    (e : Bits k) :
    bxor e (cval N enc (b, x, bxor zb (enc (if b then π.symm x else π x)))) =
      injz N enc (restr N π) (b, x, e) := by
  unfold cval injz
  rw [zb_bxor]
  cases b
  · simp only [Bool.false_eq_true, if_false]
    by_cases hx : x.val < N
    · rw [if_pos hx, dif_pos hx]; rfl
    · rw [if_neg hx, dif_neg hx, bxor_zb]
  · simp only [if_true]
    have hiff : (∃ y : Fin M, enc y = enc (π.symm x) ∧ y.val < N) ↔ (π.symm x).val < N := by
      constructor
      · rintro ⟨y, hy, hlt⟩; rw [enc.injective hy] at hlt; exact hlt
      · intro h; exact ⟨_, rfl, h⟩
    have hex : (∃ u, restr N π u = x) ↔ (π.symm x).val < N := by
      constructor
      · rintro ⟨u, hu⟩
        have : u.1 = π.symm x := by
          rw [← hu]; show u.1 = π.symm (π u.1); exact (π.symm_apply_apply u.1).symm
        rw [← this]; exact u.2
      · intro h; exact ⟨⟨π.symm x, h⟩, by show π (π.symm x) = x; exact π.apply_symm_apply x⟩
    by_cases hlt : (π.symm x).val < N
    · have h : ∃ u, restr N π u = x := hex.mpr hlt
      rw [dif_pos h, if_pos (hiff.mpr hlt)]
      congr 2
      have hc : π (Classical.choose h).1 = x := Classical.choose_spec h
      exact (Equiv.symm_apply_eq π).mpr hc.symm
    · rw [dif_neg (fun h => hlt (hex.mp h)), if_neg (fun h => hlt (hiff.mp h)), bxor_zb]

lemma onReg_Copy_apply' {D : Type} [Fintype D] [DecidableEq D] (N : ℕ) (enc : Fin M ↪ Bits k)
    (φ : Hil ((CPReg M k × (W × Bits k)) × D)) (r : CPReg M k × (W × Bits k))
    (I : D) : onReg (Copy (W := W) N enc) φ (r, I) = φ (cpf N enc r, I) := by
  rw [onReg_apply, Copy, basisMap_apply_invol _ (cpf_cpf N enc), sliceD_apply]

lemma perm_step (N : ℕ) (enc : Fin M ↪ Bits k) (π : Equiv.Perm (Fin M))
    (ψ : Hil ((CPReg M k × W) × Unit)) :
    liftW (permOracle enc π) (onReg (Copy N enc) (liftW (permOracle enc π) (GD ψ))) =
      GD (liftW (injOracle enc (restr N π)) ψ) := by
  ext ⟨⟨⟨b, x, z⟩, ⟨w, e⟩⟩, u⟩
  simp only [liftW_apply, permOracle_apply, injOracle_apply, sliceW_apply, onReg_Copy_apply', cpf,
    GD_apply, bxor_bxor]
  by_cases hz : z = zb
  · subst hz
    rw [if_pos rfl, if_pos rfl, perm_key]
  · rw [if_neg hz, if_neg hz]

lemma run_perm (N : ℕ) (enc : Fin M ↪ Bits k) (π : Equiv.Perm (Fin M))
    (init : Hil (CPReg M k × W)) (U : ℕ → Op (CPReg M k × W)) (j : ℕ) :
    run (US N enc U) (permOracle enc π) (tens (initS init) (ket ())) (2 * j) =
      GD (run U (injOracle enc (restr N π)) (tens init (ket ())) j) := by
  induction j with
  | zero =>
    show onReg (US N enc U 0) (tens (initS init) (ket ())) = GD (onReg (U 0) (tens init (ket ())))
    have h0 : US N enc U 0 = Sw * Uplus (U 0) * Sw := by simp [US]
    rw [h0, tens_initS_D, onReg_conj_GD]
  | succ j ih =>
    have e1 : 2 * (j + 1) = 2 * j + 1 + 1 := by ring
    rw [e1]
    show onReg (US N enc U (2 * j + 1 + 1)) (liftW (permOracle enc π) (onReg (US N enc U (2 * j + 1))
        (liftW (permOracle enc π) (run (US N enc U) (permOracle enc π)
          (tens (initS init) (ket ())) (2 * j))))) =
      GD (onReg (U (j + 1)) (liftW (injOracle enc (restr N π))
        (run U (injOracle enc (restr N π)) (tens init (ket ())) j)))
    have h1 : US N enc U (2 * j + 1) = Copy N enc := by simp [US]
    have h2 : US N enc U (2 * j + 1 + 1) = Sw * Uplus (U (j + 1)) * Sw := by
      have : (2 * j + 1 + 1) % 2 = 0 := by omega
      have h3 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
      simp [US, this, h3]
    rw [h1, h2, ih, perm_step, onReg_conj_GD]

end PermSim

end C28

namespace C28

open WeldedTreeLB CQAux39T L27

open scoped Matrix ComplexOrder ComplexConjugate

section Avg

variable {M : ℕ}

lemma restr_mul (N : ℕ) (σ π : Equiv.Perm (Fin M)) (u : InjDom N M) :
    restr N (σ * π) u = σ (restr N π u) := rfl

lemma exists_perm_comp (N : ℕ) (f f' : InjDom N M ↪ Fin M) :
    ∃ σ : Equiv.Perm (Fin M), ∀ u, σ (f u) = f' u := by
  classical
  let e : {y // y ∈ Set.range f} ≃ {y // y ∈ Set.range f'} :=
    (Equiv.ofInjective f f.injective).symm.trans (Equiv.ofInjective f' f'.injective)
  refine ⟨e.extendSubtype, fun u => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e (f u) ⟨u, rfl⟩]
  simp only [e, Equiv.trans_apply]
  rw [Equiv.ofInjective_symm_apply]
  rfl

lemma card_fiber_eq (N : ℕ) (f f' : InjDom N M ↪ Fin M) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin M) => restr N π = f).card =
      (Finset.univ.filter fun π : Equiv.Perm (Fin M) => restr N π = f').card := by
  obtain ⟨σ, hσ⟩ := exists_perm_comp N f f'
  apply Finset.card_bij (fun π _ => σ * π)
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    ext u
    rw [restr_mul, hπ, hσ]
  · intro π₁ _ π₂ _ h
    exact mul_left_cancel h
  · intro π' hπ'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ'
    refine ⟨σ⁻¹ * π', ?_, by rw [← mul_assoc, mul_inv_cancel, one_mul]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    ext u : 1
    rw [restr_mul, hπ', Equiv.Perm.inv_def, Equiv.symm_apply_eq, hσ]

lemma perm_avg (N : ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (g : (InjDom N M ↪ Fin M) → V) :
    ((Nat.factorial M : ℂ))⁻¹ • ∑ π : Equiv.Perm (Fin M), g (restr N π) =
      ((Fintype.card (InjDom N M ↪ Fin M) : ℂ))⁻¹ • ∑ f, g f := by
  classical
  set c := fun f : InjDom N M ↪ Fin M =>
    (Finset.univ.filter fun π : Equiv.Perm (Fin M) => restr N π = f).card with hc
  have hsum : ∀ (h : (InjDom N M ↪ Fin M) → V),
      ∑ π : Equiv.Perm (Fin M), h (restr N π) = ∑ f, c f • h f := by
    intro h
    calc ∑ π : Equiv.Perm (Fin M), h (restr N π)
        = ∑ π : Equiv.Perm (Fin M), ∑ f, if restr N π = f then h f else 0 := by
          apply Finset.sum_congr rfl; intro π _
          rw [Finset.sum_ite_eq]; simp
      _ = ∑ f, ∑ π : Equiv.Perm (Fin M), if restr N π = f then h f else 0 := Finset.sum_comm
      _ = ∑ f, c f • h f := by
          apply Finset.sum_congr rfl; intro f _
          rw [← Finset.sum_filter, Finset.sum_const]
  by_cases hE : IsEmpty (InjDom N M ↪ Fin M)
  · have h1 : ∑ π : Equiv.Perm (Fin M), g (restr N π) = 0 := by
      rw [hsum]; exact Finset.sum_of_isEmpty _
    rw [h1, Finset.sum_of_isEmpty, smul_zero, smul_zero]
  · rw [not_isEmpty_iff] at hE
    obtain ⟨f0⟩ := hE
    have hcf : ∀ f, c f = c f0 := fun f => card_fiber_eq N f f0
    have hM : (Nat.factorial M : ℂ) = (Fintype.card (InjDom N M ↪ Fin M) : ℂ) * (c f0 : ℂ) := by
      have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Equiv.Perm (Fin M))))
        (t := (Finset.univ : Finset (InjDom N M ↪ Fin M))) (f := restr N)
        (fun _ _ => Finset.mem_univ _)
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h
      have h2 : ∑ b : InjDom N M ↪ Fin M,
          (Finset.univ.filter fun π : Equiv.Perm (Fin M) => restr N π = b).card =
          Fintype.card (InjDom N M ↪ Fin M) * c f0 := by
        simp only [← hc, hcf, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      rw [h2] at h
      exact_mod_cast h
    have hc0 : (c f0 : ℂ) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hM
      exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)) hM
    rw [hsum]
    simp only [hcf]
    rw [← Finset.smul_sum, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hM]
    have : ((Fintype.card (InjDom N M ↪ Fin M) : ℂ) * (c f0 : ℂ))⁻¹ * ((c f0 : ℕ) : ℂ) =
        ((Fintype.card (InjDom N M ↪ Fin M) : ℂ))⁻¹ := by
      field_simp
    rw [this]

end Avg

section Part42

variable {M k : ℕ} {W : Type} [Fintype W] [DecidableEq W]

lemma permRho_sim (N : ℕ) (enc : Fin M ↪ Bits k) (init : Hil (CPReg M k × W))
    (U : ℕ → Op (CPReg M k × W)) (q : ℕ) :
    permRho enc (initS init) (US N enc U) (2 * q) =
      Gam M k W * injRho N enc init U q * (Gam M k W)ᴴ := by
  unfold permRho injRho
  simp only [run_perm, reduced_GD]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.smul_mul, ← Matrix.mul_smul]
  rw [perm_avg N (fun f : InjDom N M ↪ Fin M =>
    reduced (run U (injOracle enc f) (tens init (ket ())) q))]

lemma cpState_sim (N : ℕ) (enc : Fin M ↪ Bits k) (init : Hil (CPReg M k × W))
    (U : ℕ → Op (CPReg M k × W)) (q : ℕ) :
    reduced (cpState enc (initS init) (US N enc U) (2 * q)) =
      Gam M k W * reduced (ciOState N enc init U q) * (Gam M k W)ᴴ := by
  have h : cpState enc (initS init) (US N enc U) (2 * q) = Gv (ciOState N enc init U q) :=
    run_sim N enc init U q
  rw [h, Gv_eq_GD, reduced_GD]

theorem part42 (eps : ℕ → ℕ → ℝ) (heps : IsSoundnessBound eps) (N : ℕ) (enc : Fin M ↪ Bits k)
    (init : Hil (CPReg M k × W)) (U : ℕ → Op (CPReg M k × W)) (hA : IsAlg init U) (q : ℕ) :
    (1 / 2 : ℝ) * WeldedTreeLB.traceNorm (injRho N enc init U q - reduced (ciOState N enc init U q))
      ≤ eps (2 * q) M := by
  have h := heps M k enc (W × Bits k) (initS init) (US N enc U) (isAlg_sim N enc init U hA) (2 * q)
  rw [permRho_sim, cpState_sim, ← Matrix.sub_mul, ← Matrix.mul_sub, tn_iso _ Gam_star_Gam] at h
  exact h

end Part42

end C28

namespace C28

open WeldedTreeLB CQAux39T L27

open scoped Matrix ComplexOrder ComplexConjugate

section Part43

variable {M k : ℕ}

lemma norm_diagProj_le' {X : Type} [Fintype X] [DecidableEq X] (S : X → Prop) [DecidablePred S]
    (w : Hil X) : ‖diagProj S w‖ ≤ ‖w‖ := by
  have h : ‖diagProj S w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq]
    apply Finset.sum_le_sum
    intro i _
    rw [diagProj_apply]
    split_ifs
    · exact le_refl _
    · simp only [norm_zero]; norm_num
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp h

lemma compress_mul_self (x : Fin M) : compress (β := Fin M) x * compress x = 1 := by
  have hQ : Qx x * Qx x = Qx x := by
    ext1 v; rw [ContinuousLinearMap.mul_apply, Qx_idem]
  rw [compress_eq]
  simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, hQ]
  module

lemma norm_compress (x : Fin M) (s : Hil (PPerm M)) : ‖compress (β := Fin M) x s‖ = ‖s‖ := by
  have h : ‖compress (β := Fin M) x s‖ ^ 2 = ‖s‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    have h1 : ContinuousLinearMap.adjoint (compress (β := Fin M) x) = compress x := compress_adj x
    rw [← ContinuousLinearMap.adjoint_inner_right, h1, ← ContinuousLinearMap.mul_apply,
      compress_mul_self, ContinuousLinearMap.one_apply]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

lemma norm_validProjAt_le (x : Fin M) (s : Hil (PPerm M)) :
    ‖validProjAt (β := Fin M) x s‖ ≤ ‖s‖ := by
  rw [validProjAt, compress_adj, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
    norm_compress]
  calc ‖domProj (β := Fin M) x (compress x s)‖ ≤ ‖compress (β := Fin M) x s‖ :=
        norm_diagProj_le' _ _
    _ = ‖s‖ := norm_compress x s

lemma sub_Rbad_slice (N : ℕ) (v : Hil (Om M k)) (a : CPReg M k) :
    slice (v - Rbad (k := k) N v) a =
      if a.1 = false ∧ a.2.1.val < N then validProjAt a.2.1 (slice v a) else slice v a := by
  ext J
  rw [slice_apply, PiLp.sub_apply, Rbad_vec]
  by_cases ha : a.1 = false
  · rw [R0, ContinuousLinearMap.mul_apply, projA_apply]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, PiLp.sub_apply,
      projPi0bar_apply, slice_dirP_false v a ha, dirP_apply, ha, if_true]
    by_cases hx : a.2.1.val < N
    · simp [hx, slice_apply]
    · simp [hx, slice_apply]
  · rw [bp_R0 N _ false (suppB_dirP v false) (a, J) ha]
    simp [ha, slice_apply]

lemma norm_sub_Rbad_le (N : ℕ) (v : Hil (Om M k)) : ‖v - Rbad (k := k) N v‖ ≤ ‖v‖ := by
  have h : ‖v - Rbad (k := k) N v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_sq_prod, norm_sq_prod]
    apply Finset.sum_le_sum
    intro a _
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [sub_Rbad_slice]
    split_ifs
    · exact norm_validProjAt_le _ _
    · exact le_refl _
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp h

lemma bp_lookup1 (N : ℕ) (enc : Fin M ↪ Bits k) : BPres (lookup1 N enc : Op (Om M k)) := by
  intro v b hv q hq
  obtain ⟨a, J⟩ := q
  rw [lookup1_apply]
  exact hv _ hq

lemma norm_lookup1 (N : ℕ) (enc : Fin M ↪ Bits k) (v : Hil (Om M k)) :
    ‖lookup1 N enc v‖ = ‖v‖ :=
  norm_invol _ (fun p => ((p.1.1, p.1.2.1, shz N enc p.1.2.1 p.2.symm p.1.2.2), p.2))
    (fun p => by
      obtain ⟨⟨b, x, z⟩, K⟩ := p
      exact Prod.ext (Prod.ext rfl (Prod.ext rfl (shz_shz N enc x K.symm z))) rfl)
    (fun v p => by obtain ⟨a, J⟩ := p; exact lookup1_apply N enc v a J) v

lemma ciOdb_eq_sel (N : ℕ) (enc : Fin M ↪ Bits k) :
    ciOdb N enc = selDir (fun b => if b then lookup1 N enc else U0 N enc : Bool → Op (Om M k)) :=
  rfl

lemma norm_ciOdb (N : ℕ) (enc : Fin M ↪ Bits k) (v : Hil (Om M k)) : ‖ciOdb N enc v‖ = ‖v‖ := by
  rw [ciOdb_eq_sel]
  apply norm_selDir
  · intro b; cases b
    · exact bp_U0 N enc
    · exact bp_lookup1 N enc
  · intro b u; cases b
    · exact norm_U0 N enc u
    · exact norm_lookup1 N enc u

lemma ciOdb_false (N : ℕ) (enc : Fin M ↪ Bits k) (w : Hil (Om M k)) (hw : suppB w false) :
    ciOdb N enc w = U0 N enc w := by
  ext p
  rw [ciOdb_eq_sel, selDir_apply]
  cases hp : p.1.1
  · simp only [Bool.false_eq_true, if_false]
    rw [dirP_of_suppB hw]
  · simp only [if_true]
    have h0 : dirP true w = 0 := by
      ext q; rw [dirP_apply]; split_ifs with h
      · rw [hw q (by simp [h])]; rfl
      · rfl
    rw [h0, map_zero, bp_U0 N enc w false hw p (by simp [hp])]
    rfl

lemma ciObar_eq (N : ℕ) (enc : Fin M ↪ Bits k) (v : Hil (Om M k)) :
    ciObar N enc v = ciOdb N enc (v - Rbad (k := k) N v) := by
  have h1 := diffA_vec N enc v
  rw [ContinuousLinearMap.sub_apply] at h1
  have h2 : ciOdb N enc (Rbad (k := k) N v) = U0 N enc (R0 N (dirP false v)) := by
    rw [ciOdb_false N enc _ (by rw [Rbad_vec]; exact bp_R0 N _ false (suppB_dirP v false)),
      Rbad_vec]
  rw [map_sub, h2, ← h1]
  abel

lemma norm_ciObar_le (N : ℕ) (enc : Fin M ↪ Bits k) (v : Hil (Om M k)) :
    ‖ciObar N enc v‖ ≤ ‖v‖ := by
  rw [ciObar_eq, norm_ciOdb]
  exact norm_sub_Rbad_le N v

variable {W : Type} [Fintype W] [DecidableEq W]

lemma norm_liftW_contr (O : Op (Om M k)) (hO : ∀ v, ‖O v‖ ≤ ‖v‖)
    (ψ : Hil ((CPReg M k × W) × PPerm M)) : ‖liftW O ψ‖ ≤ ‖ψ‖ := by
  have h : ‖liftW O ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
    rw [norm_sq_liftW, norm_sq_sliceW]
    apply Finset.sum_le_sum
    intro w _
    exact pow_le_pow_left₀ (norm_nonneg _) (hO _) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp h

lemma norm_ciOState (N : ℕ) (enc : Fin M ↪ Bits k) (init : Hil (CPReg M k × W))
    (U : ℕ → Op (CPReg M k × W)) (hA : IsAlg init U) (t : ℕ) :
    ‖ciOState N enc init U t‖ = 1 := by
  rw [← norm_Gv, ← run_sim N enc init U t]
  exact norm_run_cpO enc (initS init) (US N enc U) (isAlg_sim N enc init U hA) (2 * t)

lemma norm_ciObarState (N : ℕ) (enc : Fin M ↪ Bits k) (init : Hil (CPReg M k × W))
    (U : ℕ → Op (CPReg M k × W)) (hA : IsAlg init U) (t : ℕ) :
    ‖ciObarState N enc init U t‖ ≤ 1 := by
  induction t with
  | zero =>
    show ‖onReg (U 0) (tens init (ket ⊥))‖ ≤ 1
    rw [norm_onReg _ (hA.2 0), norm_tens, norm_ket, hA.1, mul_one]
  | succ t ih =>
    show ‖onReg (U (t + 1)) (liftW (ciObar N enc) (ciObarState N enc init U t))‖ ≤ 1
    rw [norm_onReg _ (hA.2 _)]
    exact (norm_liftW_contr _ (norm_ciObar_le N enc) _).trans ih

lemma hybrid (nu : ℕ → ℕ → ℝ) (hnu : IsReachValidityBound nu) (N : ℕ) (enc : Fin M ↪ Bits k)
    (hNM : N < M) (init : Hil (CPReg M k × W)) (U : ℕ → Op (CPReg M k × W)) (hA : IsAlg init U)
    (t : ℕ) (ht : t ≤ M) :
    ‖ciOState N enc init U t - ciObarState N enc init U t‖ ≤
      ∑ s ∈ Finset.range t, (nu (2 * s) M + 4 * Real.sqrt (2 * N / ((M : ℝ) - s))) := by
  induction t with
  | zero =>
    show ‖onReg (U 0) (tens init (ket ⊥)) - onReg (U 0) (tens init (ket ⊥))‖ ≤ _
    simp
  | succ t ih =>
    have ih' := ih (by omega)
    show ‖onReg (U (t + 1)) (liftW (ciO N enc) (ciOState N enc init U t)) -
        onReg (U (t + 1)) (liftW (ciObar N enc) (ciObarState N enc init U t))‖ ≤ _
    rw [← map_sub, norm_onReg _ (hA.2 _), Finset.sum_range_succ]
    have hsplit : liftW (ciO N enc) (ciOState N enc init U t) -
        liftW (ciObar N enc) (ciObarState N enc init U t) =
        liftW (ciO N enc - ciObar N enc) (ciOState N enc init U t) +
          liftW (ciObar N enc) (ciOState N enc init U t - ciObarState N enc init U t) := by
      rw [liftW_sub_apply, map_sub]; abel
    rw [hsplit]
    have hC := partC nu hnu N M k enc W init U t hNM (by omega) hA
    have hB := norm_liftW_contr _ (norm_ciObar_le N enc)
      (ciOState N enc init U t - ciObarState N enc init U t)
    calc ‖liftW (ciO N enc - ciObar N enc) (ciOState N enc init U t) +
          liftW (ciObar N enc) (ciOState N enc init U t - ciObarState N enc init U t)‖
        ≤ ‖liftW (ciO N enc - ciObar N enc) (ciOState N enc init U t)‖ +
          ‖liftW (ciObar N enc) (ciOState N enc init U t - ciObarState N enc init U t)‖ :=
          norm_add_le _ _
      _ ≤ _ := by linarith

lemma nu_nonneg (nu : ℕ → ℕ → ℝ) (hnu : IsReachValidityBound nu) (enc : Fin M ↪ Bits k)
    (hM : 0 < M) (r : ℕ) : 0 ≤ nu r M := by
  let init0 : Hil (CPReg M k × Unit) := ket ((false, ⟨0, hM⟩, zb), ())
  have hA : IsAlg init0 (fun _ => (1 : Op (CPReg M k × Unit))) :=
    ⟨norm_ket _, fun _ => one_mem _⟩
  have hr : IsReachedCP enc Unit r (run (fun _ => (1 : Op (CPReg M k × Unit))) (cpO enc)
      (tens init0 (ket ⊥)) 0) := ⟨init0, _, 0, hA, Nat.zero_le r, rfl⟩
  exact (norm_nonneg _).trans (hnu.2 M k enc Unit r _ hr)

lemma sum_bound (nu : ℕ → ℕ → ℝ) (hnu : IsReachValidityBound nu) (N : ℕ) (enc : Fin M ↪ Bits k)
    (q : ℕ) (hq : q < M) :
    ∑ s ∈ Finset.range q, (nu (2 * s) M + 4 * Real.sqrt (2 * N / ((M : ℝ) - s))) ≤
      sigmaPerm nu (2 * q) M + 4 * q * Real.sqrt (2 * N / ((M : ℝ) - q)) := by
  have hM : 0 < M := by omega
  have hnn := nu_nonneg nu hnu enc hM
  rw [Finset.sum_add_distrib]
  apply add_le_add
  · calc ∑ s ∈ Finset.range q, nu (2 * s) M ≤ ∑ s ∈ Finset.range q, nu (2 * s + 1) M := by
          apply Finset.sum_le_sum
          intro s _
          exact hnu.1 M (Nat.le_succ _)
      _ = ∑ r ∈ (Finset.range q).image (fun s => 2 * s + 1), nu r M := by
          rw [Finset.sum_image]
          intro a _ b _ h
          simp only at h
          omega
      _ ≤ ∑ r ∈ Finset.Icc 1 (2 * q), nu r M := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro r hr
            simp only [Finset.mem_image, Finset.mem_range] at hr
            obtain ⟨s, hs, rfl⟩ := hr
            simp only [Finset.mem_Icc]
            omega
          · intro r _ _; exact hnn r
      _ ≤ sigmaPerm nu (2 * q) M := by
          unfold sigmaPerm
          have : 0 ≤ ∑ r ∈ Finset.Icc 1 (2 * q), nu r M := Finset.sum_nonneg (fun r _ => hnn r)
          linarith
  · have hterm : ∀ s ∈ Finset.range q, 4 * Real.sqrt (2 * N / ((M : ℝ) - s)) ≤
        4 * Real.sqrt (2 * N / ((M : ℝ) - q)) := by
      intro s hs
      rw [Finset.mem_range] at hs
      have hMq : (0 : ℝ) < (M : ℝ) - q := by
        have : (q : ℝ) < M := by exact_mod_cast hq
        linarith
      have hsq : (M : ℝ) - q ≤ (M : ℝ) - s := by
        have : (s : ℝ) ≤ q := by exact_mod_cast hs.le
        linarith
      have hdiv : 2 * (N : ℝ) / ((M : ℝ) - s) ≤ 2 * N / ((M : ℝ) - q) :=
        div_le_div_of_nonneg_left (by positivity) hMq hsq
      have := Real.sqrt_le_sqrt hdiv
      linarith
    calc ∑ s ∈ Finset.range q, 4 * Real.sqrt (2 * N / ((M : ℝ) - s))
        ≤ ∑ s ∈ Finset.range q, 4 * Real.sqrt (2 * N / ((M : ℝ) - q)) :=
          Finset.sum_le_sum hterm
      _ = 4 * q * Real.sqrt (2 * N / ((M : ℝ) - q)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

theorem part43 (eps nu : ℕ → ℕ → ℝ) (heps : IsSoundnessBound eps)
    (hnu : IsReachValidityBound nu) (N : ℕ) (enc : Fin M ↪ Bits k) (hNM : N < M)
    (init : Hil (CPReg M k × W)) (U : ℕ → Op (CPReg M k × W)) (hA : IsAlg init U) (q : ℕ)
    (hq : q < M) :
    (1 / 2 : ℝ) * WeldedTreeLB.traceNorm
        (injRho N enc init U q - reduced (ciObarState N enc init U q)) ≤
      eps (2 * q) M + sigmaPerm nu (2 * q) M + 4 * q * Real.sqrt (2 * N / ((M : ℝ) - q)) := by
  have h42 := part42 eps heps N enc init U hA q
  have hred := tn_reduced_sub (ciOState N enc init U q) (ciObarState N enc init U q)
    (norm_ciOState N enc init U hA q).le (norm_ciObarState N enc init U hA q)
  have hhyb := hybrid nu hnu N enc hNM init U hA q hq.le
  have hsum := sum_bound nu hnu N enc q hq
  have htri : WeldedTreeLB.traceNorm (injRho N enc init U q - reduced (ciObarState N enc init U q))
      ≤ WeldedTreeLB.traceNorm (injRho N enc init U q - reduced (ciOState N enc init U q)) +
        WeldedTreeLB.traceNorm (reduced (ciOState N enc init U q) -
          reduced (ciObarState N enc init U q)) := by
    rw [traceNorm_eq_tnc, traceNorm_eq_tnc, traceNorm_eq_tnc]
    have e : injRho N enc init U q - reduced (ciObarState N enc init U q) =
        (injRho N enc init U q - reduced (ciOState N enc init U q)) +
          (reduced (ciOState N enc init U q) - reduced (ciObarState N enc init U q)) := by abel
    rw [e]
    exact tn_add _ _
  linarith

end Part43

end C28

theorem solution (eps nu : ℕ → ℕ → ℝ) (heps : IsSoundnessBound eps)
    (hnu : IsReachValidityBound nu) (N M k : ℕ) (enc : Fin M ↪ Bits k) (hNM : N < M)
    (W : Type) [Fintype W] [DecidableEq W] (init : Hil (CPReg M k × W))
    (U : ℕ → Op (CPReg M k × W)) (hA : IsAlg init U) (q : ℕ) (hq : q < M) :
    (1 / 2 : ℝ) * traceNorm (injRho N enc init U q - reduced (ciOState N enc init U q)) ≤
        eps (2 * q) M ∧
    (1 / 2 : ℝ) * traceNorm (injRho N enc init U q - reduced (ciObarState N enc init U q)) ≤
        eps (2 * q) M + sigmaPerm nu (2 * q) M + 4 * q * Real.sqrt (2 * N / ((M : ℝ) - q)) :=
  ⟨C28.part42 eps heps N enc init U hA q, C28.part43 eps nu heps hnu N enc hNM init U hA q hq⟩
