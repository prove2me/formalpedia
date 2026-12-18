-- Prove2me | solution 1 for WeldedTreeLB.lemma_2_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:25:33.621489+00:00
-- url     : https://prove2.me/submissions/ce29b787-f5e4-4c01-8b27-96a1ce0b3688

import Mathlib
import Definitions.hex_99.hex_b4.Def_WeldedTreeLB_Basic
import Definitions.hex_48.hex_7b.Def_WeldedTreeLB_CompPerm
import Definitions.hex_80.hex_74.Def_WeldedTreeLB_Injective

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

open WeldedTreeLB
open scoped ComplexConjugate

namespace L26Aux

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

/-- The value of an extension at `x` (with a default). -/
noncomputable def yv (J : PPerm M) (x : Fin M) : Fin M := (J x).getD x

lemma yv_spec {I J : PPerm M} {x : Fin M} (hI : I x = none) (hJ : J ∈ extensions I x) :
    J x = some (yv J x) := by
  obtain ⟨y, hy, _⟩ := ext_val hI hJ
  rw [yv, hy]; rfl

/-- The shifted query register `τ(a, J)`. -/
def tau (N : ℕ) (enc : Fin M ↪ Bits k) (a : CPReg M k) (J : PPerm M) : CPReg M k :=
  (a.1, a.2.1, shz N enc a.2.1 J a.2.2)

lemma sig_eq (N : ℕ) (enc : Fin M ↪ Bits k) (a : CPReg M k) (J : PPerm M) :
    sig N enc (a, J) = (tau N enc a J, J) := rfl

lemma tau_none (N : ℕ) (enc : Fin M ↪ Bits k) (a : CPReg M k) (J : PPerm M)
    (hJ : J a.2.1 = none) : tau N enc a J = a := by
  obtain ⟨b, x, z⟩ := a
  simp only at hJ
  simp [tau, shz, hJ]

lemma tau_ext (N : ℕ) (enc : Fin M ↪ Bits k) (b : Bool) (x : Fin M) (z : Bits k) {I J : PPerm M}
    (hI : I x = none) (hJ : J ∈ extensions I x) :
    tau N enc (b, x, z) J =
      (b, x, if (yv J x).val < N then bxor z (enc (yv J x)) else z) := by
  simp only [tau, shz, yv_spec hI hJ]

lemma uvec_ext_apply (x : Fin M) (I J : PPerm M) (hI : I x = none) (hJ : J x ≠ none) :
    uvec x I J = -(if J ∈ extensions I x then ((Real.sqrt (mI I))⁻¹ : ℂ) else 0) := by
  have hne : J ≠ I := fun h => hJ (by rw [h]; exact hI)
  rw [uvec_apply, if_neg hne, zero_sub]

/-- Sum over a finset of size at most one. -/
lemma norm_sq_sum_le_one {ι : Type*} (T : Finset ι) (hT : T.card ≤ 1) (f : ι → ℂ) :
    ‖∑ i ∈ T, f i‖ ^ 2 ≤ ∑ i ∈ T, ‖f i‖ ^ 2 := by
  rcases T.eq_empty_or_nonempty with h | ⟨i, hi⟩
  · rw [h]; simp
  · have hTi : T = {i} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hi, fun j hj => Finset.card_le_one.mp hT j hj i hi⟩
    rw [hTi, Finset.sum_singleton, Finset.sum_singleton]

lemma card_T_le (x : Fin M) (J : PPerm M) :
    ((FF x).filter fun I => J ∈ extensions I x).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro I1 h1 I2 h2
  simp only [Finset.mem_filter, mem_FF] at h1 h2
  exact ext_disj h1.1 h2.1 h1.2 h2.2

/-- Step 1: the pointwise bound. -/
lemma step1 (x : Fin M) (J : PPerm M) (d : PPerm M → ℂ) (hd : J x = none → ∀ I, d I = 0) :
    ‖(1 / 2 : ℂ) * ∑ I ∈ FF x, d I * uvec x I J‖ ^ 2 ≤
      (1 / 4) * ∑ I ∈ FF x, (if J ∈ extensions I x then (mI I)⁻¹ * ‖d I‖ ^ 2 else 0) := by
  by_cases hJ : J x = none
  · have : ∑ I ∈ FF x, d I * uvec x I J = 0 :=
      Finset.sum_eq_zero (fun I _ => by rw [hd hJ I, zero_mul])
    rw [this, mul_zero, norm_zero]
    norm_num
    apply Finset.sum_nonneg
    intro I hI
    split_ifs
    · have := mI_pos I x (mem_FF.mp hI); positivity
    · exact le_refl 0
  · have e : ∑ I ∈ FF x, d I * uvec x I J =
        ∑ I ∈ (FF x).filter (fun I => J ∈ extensions I x),
          -(((Real.sqrt (mI I))⁻¹ : ℂ) * d I) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro I hI
      rw [uvec_ext_apply x I J (mem_FF.mp hI) hJ]
      split_ifs <;> ring
    rw [e, norm_mul, mul_pow]
    have h1 := norm_sq_sum_le_one _ (card_T_le x J) (fun I => -(((Real.sqrt (mI I))⁻¹ : ℂ) * d I))
    have h2 : ∑ I ∈ (FF x).filter (fun I => J ∈ extensions I x),
        ‖-(((Real.sqrt (mI I))⁻¹ : ℂ) * d I)‖ ^ 2 =
        ∑ I ∈ FF x, (if J ∈ extensions I x then (mI I)⁻¹ * ‖d I‖ ^ 2 else 0) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro I hI
      split_ifs
      · rw [norm_neg, norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (mI_pos I x (mem_FF.mp hI)).le]
      · rfl
    rw [h2] at h1
    have h3 : ‖(1 / 2 : ℂ)‖ ^ 2 = 1 / 4 := by norm_num
    rw [h3]
    linarith

/-- The XOR shift is a bijection of the answer register. -/
lemma sum_bxor (e : Bits k) (F : Bits k → ℝ) : ∑ z, F (bxor z e) = ∑ z, F z := by
  exact Equiv.sum_comp ⟨fun z => bxor z e, fun z => bxor z e, fun z => bxor_bxor z e,
    fun z => bxor_bxor z e⟩ F

lemma ext_inj {I J1 J2 : PPerm M} {x : Fin M} (hI : I x = none) (h1 : J1 ∈ extensions I x)
    (h2 : J2 ∈ extensions I x) (hy : yv J1 x = yv J2 x) : J1 = J2 := by
  apply PEquiv.ext
  intro u
  by_cases hu : u = x
  · subst hu; rw [yv_spec hI h1, yv_spec hI h2, hy]
  · rw [(ext_mem.mp h1).2 u hu, (ext_mem.mp h2).2 u hu]

lemma card_lowN (N : ℕ) (x : Fin M) (I : PPerm M) (hI : I x = none) :
    ((extensions I x).filter fun J => (yv J x).val < N).card ≤ N := by
  refine le_trans (Finset.card_le_card_of_injOn (fun J => (yv J x).val) (t := Finset.range N)
    ?_ ?_) (by rw [Finset.card_range])
  · intro J hJ
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_filter] at hJ
    simp only [Finset.coe_range, Set.mem_Iio, Finset.mem_range]
    exact hJ.2
  · intro J1 h1 J2 h2 heq
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at h1 h2
    exact ext_inj hI h1.1 h2.1 (Fin.ext heq)

/-- `D = P' − 1`. -/
noncomputable def Dg (N : ℕ) (enc : Fin M ↪ Bits k) : Op (Om M k) := Pp N enc - 1

lemma Dg_apply (N : ℕ) (enc : Fin M ↪ Bits k) (w : Hil (Om M k)) (a : CPReg M k) (J : PPerm M) :
    Dg N enc w (a, J) = w (tau N enc a J, J) - w (a, J) := by
  rw [Dg, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, PiLp.sub_apply, Pp_apply,
    sig_eq]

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

lemma norm_sub_sq_le (p q : ℂ) : ‖p - q‖ ^ 2 ≤ 2 * ‖p‖ ^ 2 + 2 * ‖q‖ ^ 2 := by
  have h := norm_sub_le p q
  have h0 : 0 ≤ ‖p - q‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖p‖ - ‖q‖), norm_nonneg p, norm_nonneg q]

/-- Step 2: summing the shifted differences over the answer register. -/
lemma step2 (N : ℕ) (enc : Fin M ↪ Bits k) (v : Hil (Om M k)) (b : Bool) (x : Fin M)
    (I : PPerm M) (hI : I x = none) :
    ∑ J ∈ extensions I x, ∑ z : Bits k,
        ‖cc v (tau N enc (b, x, z) J) I - cc v (b, x, z) I‖ ^ 2 ≤
      4 * N * ∑ z : Bits k, ‖cc v (b, x, z) I‖ ^ 2 := by
  set S := ∑ z : Bits k, ‖cc v (b, x, z) I‖ ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun z _ => by positivity)
  have hJ : ∀ J ∈ extensions I x, ∑ z : Bits k,
      ‖cc v (tau N enc (b, x, z) J) I - cc v (b, x, z) I‖ ^ 2 ≤
        if (yv J x).val < N then 4 * S else 0 := by
    intro J hJ
    simp only [tau_ext N enc b x _ hI hJ]
    split_ifs with hy
    · calc ∑ z : Bits k, ‖cc v (b, x, bxor z (enc (yv J x))) I - cc v (b, x, z) I‖ ^ 2
          ≤ ∑ z : Bits k, (2 * ‖cc v (b, x, bxor z (enc (yv J x))) I‖ ^ 2 +
              2 * ‖cc v (b, x, z) I‖ ^ 2) :=
            Finset.sum_le_sum (fun z _ => norm_sub_sq_le _ _)
        _ = 2 * ∑ z : Bits k, ‖cc v (b, x, bxor z (enc (yv J x))) I‖ ^ 2 + 2 * S := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = 4 * S := by
            rw [sum_bxor (enc (yv J x)) (fun z => ‖cc v (b, x, z) I‖ ^ 2)]
            ring
    · simp
  calc ∑ J ∈ extensions I x, ∑ z : Bits k,
        ‖cc v (tau N enc (b, x, z) J) I - cc v (b, x, z) I‖ ^ 2
      ≤ ∑ J ∈ extensions I x, (if (yv J x).val < N then 4 * S else 0) := Finset.sum_le_sum hJ
    _ = ((extensions I x).filter fun J => (yv J x).val < N).card * (4 * S) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ N * (4 * S) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast card_lowN N x I hI
    _ = 4 * N * S := by ring

lemma sum_CP (F : CPReg M k → ℝ) : ∑ a, F a = ∑ b : Bool, ∑ x : Fin M, ∑ z : Bits k, F (b, x, z) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  rw [Fintype.sum_prod_type]

lemma norm_sq_Om (w : Hil (Om M k)) : ‖w‖ ^ 2 = ∑ a : CPReg M k, ∑ J : PPerm M, ‖w (a, J)‖ ^ 2 := by
  rw [norm_sq_eq, Fintype.sum_prod_type]

/-- The coefficient bound `(N / m_I) ‖c‖² ≤ (N / (M − t)) ‖c‖²`. -/
lemma coef_bound (N : ℕ) (t : ℕ) (ht : t < M) (v : Hil (Om M k)) (hv : suppLe v t)
    (a : CPReg M k) (I : PPerm M) (hI : I a.2.1 = none) :
    (N : ℝ) * (mI I)⁻¹ * ‖cc v a I‖ ^ 2 ≤ N / ((M : ℝ) - t) * ‖cc v a I‖ ^ 2 := by
  by_cases hs : dbSize I ≤ t
  · have hpos : (0 : ℝ) < (M : ℝ) - t := by
      have : (t : ℝ) < M := by exact_mod_cast ht
      linarith
    have hm : (M : ℝ) - t ≤ mI I := by
      rw [mI]; have : (dbSize I : ℝ) ≤ t := by exact_mod_cast hs
      linarith
    have h1 : (mI I)⁻¹ ≤ ((M : ℝ) - t)⁻¹ := inv_anti₀ hpos hm
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  · rw [cc_zero v t hv a I hI (by omega)]
    simp

theorem est1 (N : ℕ) (enc : Fin M ↪ Bits k) (t : ℕ) (ht : t < M) (v : Hil (Om M k))
    (hv : suppLe v t) :
    ‖Dg N enc (Qg v)‖ ^ 2 ≤ 2 * N / ((M : ℝ) - t) * ‖v‖ ^ 2 := by
  have hpos : (0 : ℝ) < (M : ℝ) - t := by
    have : (t : ℝ) < M := by exact_mod_cast ht
    linarith
  -- pointwise bound
  have hpt : ∀ (a : CPReg M k) (J : PPerm M), ‖Dg N enc (Qg v) (a, J)‖ ^ 2 ≤
      (1 / 4) * ∑ I ∈ FF a.2.1, (if J ∈ extensions I a.2.1 then
        (mI I)⁻¹ * ‖cc v (tau N enc a J) I - cc v a I‖ ^ 2 else 0) := by
    intro a J
    rw [Dg_apply, Qg_apply', Qg_apply']
    have hx : (tau N enc a J).2.1 = a.2.1 := rfl
    rw [hx, ← mul_sub, ← Finset.sum_sub_distrib]
    simp_rw [← sub_mul]
    exact step1 a.2.1 J (fun I => cc v (tau N enc a J) I - cc v a I)
      (fun hJ I => by rw [tau_none N enc a J hJ, sub_self])
  rw [norm_sq_Om]
  calc ∑ a : CPReg M k, ∑ J : PPerm M, ‖Dg N enc (Qg v) (a, J)‖ ^ 2
      ≤ ∑ a : CPReg M k, ∑ J : PPerm M, (1 / 4) * ∑ I ∈ FF a.2.1,
          (if J ∈ extensions I a.2.1 then
            (mI I)⁻¹ * ‖cc v (tau N enc a J) I - cc v a I‖ ^ 2 else 0) :=
        Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun J _ => hpt a J))
    _ = ∑ a : CPReg M k, (1 / 4) * ∑ I ∈ FF a.2.1, (mI I)⁻¹ *
          ∑ J ∈ extensions I a.2.1, ‖cc v (tau N enc a J) I - cc v a I‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro a _
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro I _
        rw [Finset.mul_sum, ← Finset.sum_filter]
        apply Finset.sum_congr
        · ext J; simp
        · intro J _; rfl
    _ = ∑ b : Bool, ∑ x : Fin M, (1 / 4) * ∑ I ∈ FF x, (mI I)⁻¹ *
          ∑ J ∈ extensions I x, ∑ z : Bits k,
            ‖cc v (tau N enc (b, x, z) J) I - cc v (b, x, z) I‖ ^ 2 := by
        rw [sum_CP]
        apply Finset.sum_congr rfl
        intro b _
        apply Finset.sum_congr rfl
        intro x _
        rw [← Finset.mul_sum]
        congr 1
        dsimp only
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro I _
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
    _ ≤ ∑ b : Bool, ∑ x : Fin M, (1 / 4) * ∑ I ∈ FF x, (mI I)⁻¹ *
          (4 * N * ∑ z : Bits k, ‖cc v (b, x, z) I‖ ^ 2) := by
        apply Finset.sum_le_sum; intro b _
        apply Finset.sum_le_sum; intro x _
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Finset.sum_le_sum; intro I hI
        apply mul_le_mul_of_nonneg_left (step2 N enc v b x I (mem_FF.mp hI))
        have := mI_pos I x (mem_FF.mp hI)
        positivity
    _ = ∑ b : Bool, ∑ x : Fin M, ∑ z : Bits k, ∑ I ∈ FF x,
          (N : ℝ) * (mI I)⁻¹ * ‖cc v (b, x, z) I‖ ^ 2 := by
        apply Finset.sum_congr rfl; intro b _
        apply Finset.sum_congr rfl; intro x _
        rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro I _
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro z _
        ring
    _ ≤ ∑ b : Bool, ∑ x : Fin M, ∑ z : Bits k, ∑ I ∈ FF x,
          N / ((M : ℝ) - t) * ‖cc v (b, x, z) I‖ ^ 2 := by
        apply Finset.sum_le_sum; intro b _
        apply Finset.sum_le_sum; intro x _
        apply Finset.sum_le_sum; intro z _
        apply Finset.sum_le_sum; intro I hI
        exact coef_bound N t ht v hv (b, x, z) I (mem_FF.mp hI)
    _ = N / ((M : ℝ) - t) * ∑ a : CPReg M k, ∑ I ∈ FF a.2.1, ‖cc v a I‖ ^ 2 := by
        rw [sum_CP, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro z _
        rw [Finset.mul_sum]
    _ ≤ N / ((M : ℝ) - t) * ∑ a : CPReg M k, 2 * ‖slice v a‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum; intro a _
        have := bessel a.2.1 (slice v a)
        simpa [cc, FF] using this
    _ = 2 * N / ((M : ℝ) - t) * ∑ a : CPReg M k, ∑ J : PPerm M, ‖v (a, J)‖ ^ 2 := by
        rw [← Finset.mul_sum]
        have : ∑ a : CPReg M k, ‖slice v a‖ ^ 2 = ∑ a : CPReg M k, ∑ J : PPerm M, ‖v (a, J)‖ ^ 2 := by
          apply Finset.sum_congr rfl; intro a _
          rw [norm_sq_eq]; rfl
        rw [this]; ring
    _ = 2 * N / ((M : ℝ) - t) * ‖v‖ ^ 2 := by rw [norm_sq_Om v]

lemma cc_formula (w : Hil (Om M k)) (a : CPReg M k) (I : PPerm M) (hI : I a.2.1 = none) :
    cc w a I = w (a, I) - ((Real.sqrt (mI I))⁻¹ : ℂ) * ∑ J ∈ extensions I a.2.1, w (a, J) := by
  rw [cc, inner_eq_sum]
  simp only [uvec_apply, slice_apply, map_sub, sub_mul]
  rw [Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_eq_single I]
    · simp
    · intro K _ hK; simp [hK]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [apply_ite (starRingEnd ℂ), map_zero, ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    apply Finset.sum_congr rfl
    intro J _
    rw [map_inv₀, Complex.conj_ofReal]

lemma norm_Qg_sq (w : Hil (Om M k)) :
    ‖Qg w‖ ^ 2 = ∑ a : CPReg M k, (1 / 2) * ∑ I ∈ FF a.2.1, ‖cc w a I‖ ^ 2 := by
  rw [norm_sq_prod]
  apply Finset.sum_congr rfl
  intro a _
  rw [slice_Qg, norm_Qx_sq, inner_Qx_self, Complex.ofReal_re]
  rfl

lemma sum_ext_le (x : Fin M) (F : PPerm M → ℝ) (hF : ∀ J, 0 ≤ F J) :
    ∑ I ∈ FF x, ∑ J ∈ extensions I x, F J ≤ ∑ J, F J := by
  rw [← Finset.sum_biUnion]
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun J _ _ => hF J)
  · intro I1 h1 I2 h2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro J hJ1 hJ2
    exact hne (ext_disj (mem_FF.mp (Finset.mem_coe.mp h1)) (mem_FF.mp (Finset.mem_coe.mp h2))
      hJ1 hJ2)

lemma est2_pt (N : ℕ) (enc : Fin M ↪ Bits k) (g : Hil (Om M k)) (a : CPReg M k) (I : PPerm M)
    (hI : I a.2.1 = none) :
    ‖cc (Dg N enc g) a I‖ ^ 2 ≤
      N * (mI I)⁻¹ * ∑ J ∈ extensions I a.2.1, ‖g (tau N enc a J, J) - g (a, J)‖ ^ 2 := by
  rw [cc_formula _ a I hI, Dg_apply, tau_none N enc a I hI, sub_self, zero_sub, norm_neg]
  simp only [Dg_apply]
  set e : PPerm M → ℂ := fun J => g (tau N enc a J, J) - g (a, J) with he
  have hzero : ∀ J ∈ extensions I a.2.1, ¬ (yv J a.2.1).val < N → e J = 0 := by
    intro J hJ hy
    obtain ⟨b, x, z⟩ := a
    simp only [he]
    rw [tau_ext N enc b x z hI hJ, if_neg hy, sub_self]
  have hsum : ∑ J ∈ extensions I a.2.1, e J =
      ∑ J ∈ (extensions I a.2.1).filter (fun J => (yv J a.2.1).val < N), e J := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro J hJ
    split_ifs with hy
    · rfl
    · exact hzero J hJ hy
  rw [norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (mI_pos I _ hI).le]
  show (mI I)⁻¹ * ‖∑ J ∈ extensions I a.2.1, e J‖ ^ 2 ≤
    N * (mI I)⁻¹ * ∑ J ∈ extensions I a.2.1, ‖e J‖ ^ 2
  rw [hsum]
  have h1 : ‖∑ J ∈ (extensions I a.2.1).filter (fun J => (yv J a.2.1).val < N), e J‖ ≤
      ∑ J ∈ (extensions I a.2.1).filter (fun J => (yv J a.2.1).val < N), ‖e J‖ := norm_sum_le _ _
  have h2 := sq_sum_le_card_mul_sum_sq (s := (extensions I a.2.1).filter
    (fun J => (yv J a.2.1).val < N)) (f := fun J => ‖e J‖)
  have h3 : (((extensions I a.2.1).filter (fun J => (yv J a.2.1).val < N)).card : ℝ) ≤ N := by
    exact_mod_cast card_lowN N a.2.1 I hI
  have h4 : ∑ J ∈ (extensions I a.2.1).filter (fun J => (yv J a.2.1).val < N), ‖e J‖ ^ 2 ≤
      ∑ J ∈ extensions I a.2.1, ‖e J‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun J _ _ => by positivity)
  have hm : 0 < (mI I)⁻¹ := inv_pos.mpr (mI_pos I _ hI)
  have h5 : ‖∑ J ∈ (extensions I a.2.1).filter (fun J => (yv J a.2.1).val < N), e J‖ ^ 2 ≤
      N * ∑ J ∈ extensions I a.2.1, ‖e J‖ ^ 2 := by
    calc _ ≤ (∑ J ∈ (extensions I a.2.1).filter (fun J => (yv J a.2.1).val < N), ‖e J‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ _ := h2
      _ ≤ N * ∑ J ∈ (extensions I a.2.1).filter (fun J => (yv J a.2.1).val < N), ‖e J‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h3 (Finset.sum_nonneg (fun J _ => by positivity))
      _ ≤ N * ∑ J ∈ extensions I a.2.1, ‖e J‖ ^ 2 :=
          mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
  calc (mI I)⁻¹ * ‖∑ J ∈ (extensions I a.2.1).filter (fun J => (yv J a.2.1).val < N), e J‖ ^ 2
      ≤ (mI I)⁻¹ * (N * ∑ J ∈ extensions I a.2.1, ‖e J‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h5 hm.le
    _ = _ := by ring

lemma est2_z (N : ℕ) (enc : Fin M ↪ Bits k) (g : Hil (Om M k)) (b : Bool) (x : Fin M)
    (I : PPerm M) (hI : I x = none) :
    ∑ z : Bits k, ∑ J ∈ extensions I x, ‖g (tau N enc (b, x, z) J, J) - g ((b, x, z), J)‖ ^ 2 ≤
      4 * ∑ J ∈ extensions I x, ∑ z : Bits k, ‖g ((b, x, z), J)‖ ^ 2 := by
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro J hJ
  simp only [tau_ext N enc b x _ hI hJ]
  split_ifs with hy
  · calc ∑ z : Bits k, ‖g ((b, x, bxor z (enc (yv J x))), J) - g ((b, x, z), J)‖ ^ 2
        ≤ ∑ z : Bits k, (2 * ‖g ((b, x, bxor z (enc (yv J x))), J)‖ ^ 2 +
            2 * ‖g ((b, x, z), J)‖ ^ 2) :=
          Finset.sum_le_sum (fun z _ => norm_sub_sq_le _ _)
      _ = 4 * ∑ z : Bits k, ‖g ((b, x, z), J)‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            sum_bxor (enc (yv J x)) (fun z => ‖g ((b, x, z), J)‖ ^ 2)]
          ring
  · simp only [sub_self, norm_zero]
    norm_num
    exact Finset.sum_nonneg (fun z _ => by positivity)

theorem est2 (N : ℕ) (enc : Fin M ↪ Bits k) (t : ℕ) (ht : t < M) (g : Hil (Om M k))
    (hg : suppLe g (t + 1)) :
    ‖Qg (Dg N enc g)‖ ^ 2 ≤ 2 * N / ((M : ℝ) - t) * ‖g‖ ^ 2 := by
  have hpos : (0 : ℝ) < (M : ℝ) - t := by
    have : (t : ℝ) < M := by exact_mod_cast ht
    linarith
  rw [norm_Qg_sq, sum_CP]
  calc ∑ b : Bool, ∑ x : Fin M, ∑ z : Bits k, (1 / 2) * ∑ I ∈ FF x, ‖cc (Dg N enc g) (b, x, z) I‖ ^ 2
      ≤ ∑ b : Bool, ∑ x : Fin M, ∑ z : Bits k, (1 / 2) * ∑ I ∈ FF x,
          N * (mI I)⁻¹ * ∑ J ∈ extensions I x,
            ‖g (tau N enc (b, x, z) J, J) - g ((b, x, z), J)‖ ^ 2 := by
        apply Finset.sum_le_sum; intro b _
        apply Finset.sum_le_sum; intro x _
        apply Finset.sum_le_sum; intro z _
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Finset.sum_le_sum; intro I hI
        exact est2_pt N enc g (b, x, z) I (mem_FF.mp hI)
    _ = ∑ b : Bool, ∑ x : Fin M, (1 / 2) * ∑ I ∈ FF x, N * (mI I)⁻¹ *
          ∑ z : Bits k, ∑ J ∈ extensions I x,
            ‖g (tau N enc (b, x, z) J, J) - g ((b, x, z), J)‖ ^ 2 := by
        apply Finset.sum_congr rfl; intro b _
        apply Finset.sum_congr rfl; intro x _
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        apply Finset.sum_congr rfl; intro I _
        rw [Finset.mul_sum]
    _ ≤ ∑ b : Bool, ∑ x : Fin M, (1 / 2) * ∑ I ∈ FF x, N * (mI I)⁻¹ *
          (4 * ∑ J ∈ extensions I x, ∑ z : Bits k, ‖g ((b, x, z), J)‖ ^ 2) := by
        apply Finset.sum_le_sum; intro b _
        apply Finset.sum_le_sum; intro x _
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Finset.sum_le_sum; intro I hI
        apply mul_le_mul_of_nonneg_left (est2_z N enc g b x I (mem_FF.mp hI))
        have := mI_pos I x (mem_FF.mp hI)
        positivity
    _ ≤ ∑ b : Bool, ∑ x : Fin M, (1 / 2) * ∑ I ∈ FF x, N / ((M : ℝ) - t) *
          (4 * ∑ J ∈ extensions I x, ∑ z : Bits k, ‖g ((b, x, z), J)‖ ^ 2) := by
        apply Finset.sum_le_sum; intro b _
        apply Finset.sum_le_sum; intro x _
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Finset.sum_le_sum; intro I hI
        have hIx := mem_FF.mp hI
        by_cases hs : dbSize I ≤ t
        · apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hm : (M : ℝ) - t ≤ mI I := by
            rw [mI]; have : (dbSize I : ℝ) ≤ t := by exact_mod_cast hs
            linarith
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (inv_anti₀ hpos hm) (Nat.cast_nonneg _)
        · have hz : ∑ J ∈ extensions I x, ∑ z : Bits k, ‖g ((b, x, z), J)‖ ^ 2 = 0 := by
            apply Finset.sum_eq_zero; intro J hJ
            apply Finset.sum_eq_zero; intro z _
            rw [hg (b, x, z) J (by rw [dbSize_ext I J x hIx hJ]; omega), norm_zero]
            norm_num
          rw [hz]; simp
    _ = 2 * N / ((M : ℝ) - t) * ∑ b : Bool, ∑ x : Fin M, ∑ I ∈ FF x,
          ∑ J ∈ extensions I x, ∑ z : Bits k, ‖g ((b, x, z), J)‖ ^ 2 := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b _
        apply Finset.sum_congr rfl; intro x _
        apply Finset.sum_congr rfl; intro I _
        apply Finset.sum_congr rfl; intro J _
        apply Finset.sum_congr rfl; intro z _
        ring
    _ ≤ 2 * N / ((M : ℝ) - t) * ∑ b : Bool, ∑ x : Fin M, ∑ z : Bits k,
          ∑ J : PPerm M, ‖g ((b, x, z), J)‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum; intro b _
        apply Finset.sum_le_sum; intro x _
        calc ∑ I ∈ FF x, ∑ J ∈ extensions I x, ∑ z : Bits k, ‖g ((b, x, z), J)‖ ^ 2
            = ∑ z : Bits k, ∑ I ∈ FF x, ∑ J ∈ extensions I x, ‖g ((b, x, z), J)‖ ^ 2 := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro z _
              exact Finset.sum_comm
          _ ≤ ∑ z : Bits k, ∑ J : PPerm M, ‖g ((b, x, z), J)‖ ^ 2 :=
              Finset.sum_le_sum (fun z _ =>
                sum_ext_le x (fun J => ‖g ((b, x, z), J)‖ ^ 2) (fun J => by positivity))
    _ = 2 * N / ((M : ℝ) - t) * ‖g‖ ^ 2 := by
        rw [norm_sq_Om g, sum_CP]

end Est

/-! ### Assembly -/

section Asm

variable {M k : ℕ}

/-- `Y = C P' C − P'`. -/
noncomputable def Yop (N : ℕ) (enc : Fin M ↪ Bits k) : Op (Om M k) :=
  (cC : Op (CPReg M k × PPerm M)) * Pp N enc * cC - Pp N enc

lemma Y_apply (N : ℕ) (enc : Fin M ↪ Bits k) (v : Hil (Om M k)) :
    Yop N enc v =
      -(2 : ℂ) • Qg (Dg N enc (v - Qg v)) - (2 : ℂ) • (Dg N enc (Qg v) - Qg (Dg N enc (Qg v))) := by
  have hP : ∀ w, Pp N enc w = w + Dg N enc w := by
    intro w; rw [Dg, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply]; abel
  have hC : ∀ w, (cC : Op (Om M k)) w = w - (2 : ℂ) • Qg w := by
    intro w
    rw [cC_eq, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
      ContinuousLinearMap.smul_apply]
  rw [Yop, ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply, hC v, hP, hC, hP]
  simp only [map_sub, map_smul, map_add, Qg_idem]
  module

lemma suppLe_mono (v : Hil (Om M k)) (s s' : ℕ) (h : s ≤ s') (hv : suppLe v s) : suppLe v s' :=
  fun a J hJ => hv a J (by omega)

lemma suppLe_sub (v w : Hil (Om M k)) (s : ℕ) (hv : suppLe v s) (hw : suppLe w s) :
    suppLe (v - w) s := by
  intro a J hJ
  rw [PiLp.sub_apply, hv a J hJ, hw a J hJ, sub_self]

lemma sq_to_norm (a b c : ℝ) (hc : 0 ≤ c) (hb : 0 ≤ b) (ha : 0 ≤ a) (h : a ^ 2 ≤ c * b ^ 2) :
    a ≤ Real.sqrt c * b := by
  have : (Real.sqrt c * b) ^ 2 = c * b ^ 2 := by rw [mul_pow, Real.sq_sqrt hc]
  rw [← this] at h
  exact (pow_le_pow_iff_left₀ ha (by positivity) (by norm_num)).mp h

theorem Y_bound (N : ℕ) (enc : Fin M ↪ Bits k) (t : ℕ) (ht : t < M) (v : Hil (Om M k))
    (hv : suppLe v t) :
    ‖Yop N enc v‖ ≤ 4 * Real.sqrt (2 * N / ((M : ℝ) - t)) * ‖v‖ := by
  have hpos : (0 : ℝ) < (M : ℝ) - t := by
    have : (t : ℝ) < M := by exact_mod_cast ht
    linarith
  have hc : (0 : ℝ) ≤ 2 * N / ((M : ℝ) - t) := by positivity
  set c := Real.sqrt (2 * N / ((M : ℝ) - t)) with hcdef
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  -- the two pieces
  have hg : suppLe (v - Qg v) (t + 1) :=
    suppLe_sub _ _ _ (suppLe_mono v t (t + 1) (by omega) hv) (supp_Qg v t hv)
  have hgn : ‖v - Qg v‖ ≤ ‖v‖ := norm_one_sub_Qg v
  have h2 : ‖Qg (Dg N enc (v - Qg v))‖ ≤ c * ‖v‖ := by
    have := est2 N enc t ht (v - Qg v) hg
    have h := sq_to_norm _ _ _ hc (norm_nonneg _) (norm_nonneg _) this
    exact h.trans (mul_le_mul_of_nonneg_left hgn hc0)
  have h1 : ‖Dg N enc (Qg v)‖ ≤ c * ‖v‖ := by
    have := est1 N enc t ht v hv
    exact sq_to_norm _ _ _ hc (norm_nonneg _) (norm_nonneg _) this
  have h1' : ‖Dg N enc (Qg v) - Qg (Dg N enc (Qg v))‖ ≤ c * ‖v‖ :=
    (norm_one_sub_Qg _).trans h1
  rw [Y_apply]
  calc ‖-(2 : ℂ) • Qg (Dg N enc (v - Qg v)) - (2 : ℂ) • (Dg N enc (Qg v) - Qg (Dg N enc (Qg v)))‖
      ≤ ‖-(2 : ℂ) • Qg (Dg N enc (v - Qg v))‖ +
          ‖(2 : ℂ) • (Dg N enc (Qg v) - Qg (Dg N enc (Qg v)))‖ := norm_sub_le _ _
    _ = 2 * ‖Qg (Dg N enc (v - Qg v))‖ + 2 * ‖Dg N enc (Qg v) - Qg (Dg N enc (Qg v))‖ := by
        rw [norm_smul, norm_smul, norm_neg]; norm_num
    _ ≤ 2 * (c * ‖v‖) + 2 * (c * ‖v‖) := by linarith
    _ = 4 * c * ‖v‖ := by ring

lemma norm_diagProj_le {X : Type} [Fintype X] [DecidableEq X] (S : X → Prop) [DecidablePred S]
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

/-- The direction projector onto `b = 1`. -/
noncomputable def Pb : Op (Om M k) := diagProj fun p : Om M k => p.1.1 = true

/-- `X = C₁ P₁ C₁† − P₁`. -/
noncomputable def Xop (N : ℕ) (enc : Fin M ↪ Bits k) : Op (Om M k) :=
  (cC1 : Op (CPReg M k × PPerm M)) * lookup1 N enc * dag cC1 - lookup1 N enc

lemma cC1_adj_apply (v : Hil (Om M k)) :
    dag (cC1 : Op (CPReg M k × PPerm M)) v = cF (cC (cF v)) := by
  have h1 : ContinuousLinearMap.adjoint (cF : Op (CPReg M k × PPerm M)) = cF := cF_adj
  have h2 : ContinuousLinearMap.adjoint (cC : Op (CPReg M k × PPerm M)) = cC := cC_adj
  have h : dag (cC1 : Op (CPReg M k × PPerm M)) = cF * cC * cF := by
    rw [dag, ← ContinuousLinearMap.star_eq_adjoint, cC1, star_mul, star_mul]
    simp only [ContinuousLinearMap.star_eq_adjoint]
    rw [h1, h2, mul_assoc]
  rw [h, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]

lemma X_apply (N : ℕ) (enc : Fin M ↪ Bits k) (w : Hil (Om M k)) :
    Xop N enc w = cF (Yop N enc (cF w)) := by
  rw [Xop, Yop, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply, map_sub,
    ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, cC1_adj_apply]
  simp only [cC1, Pp, ContinuousLinearMap.mul_apply, cF_cF]

lemma entry_sub {X : Type} [Fintype X] [DecidableEq X] (A B : Op X) :
    entry (A - B) = entry A - entry B := by
  simp [entry]

lemma diff_apply (N : ℕ) (enc : Fin M ↪ Bits k) (w : Hil (Om M k)) (p : Om M k) :
    (ciO N enc - ciOdb N enc) w p = if p.1.1 then Xop N enc (Pb w) p else 0 := by
  have h1 : ciO N enc w p = ∑ q : Om M k, (if p.1.1 = q.1.1 then entry
      ((fun b => if b then cC1 * lookup1 N enc * dag cC1 else cC0 * lookup0 N enc * dag cC0 :
        Bool → Op (Om M k)) p.1.1) p q else 0) * w q := ofMat_apply _ _ _
  have h2 : ciOdb N enc w p = ∑ q : Om M k, (if p.1.1 = q.1.1 then entry
      ((fun b => if b then lookup1 N enc else cC0 * lookup0 N enc * dag cC0 :
        Bool → Op (Om M k)) p.1.1) p q else 0) * w q := ofMat_apply _ _ _
  rw [ContinuousLinearMap.sub_apply, PiLp.sub_apply, h1, h2, ← Finset.sum_sub_distrib]
  obtain ⟨⟨b, x, z⟩, J⟩ := p
  cases b with
  | false =>
    simp only [Bool.false_eq_true, if_false, sub_self, Finset.sum_const_zero]
  | true =>
    simp only [if_true]
    rw [apply_eq_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [Pb, diagProj_apply, Xop, entry_sub, Matrix.sub_apply]
    by_cases hq : true = q.1.1
    · rw [if_pos hq, if_pos hq, if_pos hq.symm]; ring
    · rw [if_neg hq, if_neg hq, if_neg (fun h => hq h.symm)]; ring

lemma norm_diff_le (N : ℕ) (enc : Fin M ↪ Bits k) (w : Hil (Om M k)) :
    ‖(ciO N enc - ciOdb N enc) w‖ ≤ ‖Xop N enc (Pb w)‖ := by
  have h : ‖(ciO N enc - ciOdb N enc) w‖ ^ 2 ≤ ‖Xop N enc (Pb w)‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq]
    apply Finset.sum_le_sum
    intro p _
    rw [diff_apply]
    split_ifs
    · exact le_refl _
    · simp only [norm_zero]; norm_num
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp h

theorem main (N t : ℕ) (enc : Fin M ↪ Bits k) (ht : t < M) :
    normLe (ciO N enc - ciOdb N enc) t ≤ 4 * Real.sqrt (2 * N / ((M : ℝ) - t)) := by
  unfold normLe
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [ContinuousLinearMap.mul_apply]
  set S : Op (Om M k) := sizeLe t with hS
  have hsupp : suppLe (cF (Pb (S u))) t := by
    intro a J hJ
    rw [cF_apply, Pb, diagProj_apply, hS, sizeLe, diagProj_apply]
    simp only
    rw [dbSize_symm]
    split_ifs with h1 h2
    · omega
    · rfl
    · rfl
  calc ‖(ciO N enc - ciOdb N enc) (S u)‖
      ≤ ‖Xop N enc (Pb (S u))‖ := norm_diff_le N enc _
    _ = ‖Yop N enc (cF (Pb (S u)))‖ := by rw [X_apply, norm_cF]
    _ ≤ 4 * Real.sqrt (2 * N / ((M : ℝ) - t)) * ‖cF (Pb (S u))‖ := Y_bound N enc t ht _ hsupp
    _ ≤ 4 * Real.sqrt (2 * N / ((M : ℝ) - t)) * ‖u‖ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [norm_cF]
        exact (norm_diagProj_le _ _).trans (norm_diagProj_le _ _)

end Asm

end L26Aux


/-- **Lemma 2.6** (Inverse sanitization; arXiv:2609.26712v1, Lemma 2.6, p. 9, eq. (30)). For
`N < M` and `0 ≤ t < M`, `‖ciO − ciO^db‖_{≤t} = ‖(ciO − ciO^db) Π^db_{≤t}‖ ≤ 4√(2N/(M − t))`,
as operators on the query registers `(b, x, z)` and the database. In particular, when `t ≤ M/2`
the bound is at most `8√(N/M)`. -/
theorem solution (N M k t : ℕ) (enc : Fin M ↪ Bits k) (hNM : N < M) (ht : t < M) :
    normLe (ciO N enc - ciOdb N enc) t ≤ 4 * Real.sqrt (2 * N / ((M : ℝ) - t)) ∧
    (2 * t ≤ M → normLe (ciO N enc - ciOdb N enc) t ≤ 8 * Real.sqrt ((N : ℝ) / M)) := by
  have h1 := L26Aux.main (M := M) (k := k) N t enc ht
  refine ⟨h1, fun h2t => h1.trans ?_⟩
  have hM : (0 : ℝ) < M := by
    have : (t : ℝ) < M := by exact_mod_cast ht
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    linarith
  have hMt : (0 : ℝ) < (M : ℝ) - t := by
    have : (t : ℝ) < M := by exact_mod_cast ht
    linarith
  have h2t' : (2 : ℝ) * t ≤ M := by exact_mod_cast h2t
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have key : 2 * (N : ℝ) / ((M : ℝ) - t) ≤ 4 * ((N : ℝ) / M) := by
    rw [div_le_iff₀ hMt]
    have e : 4 * ((N : ℝ) / M) * ((M : ℝ) - t) = (N : ℝ) / M * (4 * ((M : ℝ) - t)) := by ring
    rw [e]
    have h4 : (2 : ℝ) * M ≤ 4 * ((M : ℝ) - t) := by linarith
    calc 2 * (N : ℝ) = (N : ℝ) / M * (2 * M) := by field_simp
      _ ≤ (N : ℝ) / M * (4 * ((M : ℝ) - t)) :=
          mul_le_mul_of_nonneg_left h4 (div_nonneg hN hM.le)
  have hs4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq : Real.sqrt (2 * N / ((M : ℝ) - t)) ≤ 2 * Real.sqrt ((N : ℝ) / M) := by
    calc Real.sqrt (2 * N / ((M : ℝ) - t)) ≤ Real.sqrt (4 * ((N : ℝ) / M)) := Real.sqrt_le_sqrt key
      _ = 2 * Real.sqrt ((N : ℝ) / M) := by rw [Real.sqrt_mul (by norm_num), hs4]
  linarith
