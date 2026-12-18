-- Prove2me | solution 1 for WeldedTreeLB.lemma_2_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:10:52.35059+00:00
-- url     : https://prove2.me/submissions/dbcc368b-0abd-4fa1-9ce7-b2fd5114ee98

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

/-- **Lemma 2.7** (Forward sanitization; arXiv:2609.26712v1, Lemma 2.7, p. 10, eqs. (40), (41)). -/
theorem solution :
    (∀ (N M k : ℕ) (enc : Fin M ↪ Bits k) (W : Type) [Fintype W] [DecidableEq W]
        (ψ : Hil ((CPReg M k × W) × PPerm M)),
        ‖liftW (ciOdb N enc - ciObar N enc) ψ‖ = ‖liftW (Rbad (k := k) N) ψ‖) ∧
    (∀ (nu : ℕ → ℕ → ℝ), IsReachValidityBound nu →
      ∀ (N M k : ℕ) (enc : Fin M ↪ Bits k) (W : Type) [Fintype W] [DecidableEq W]
        (r t : ℕ) (ψ : Hil ((CPReg M k × W) × PPerm M)), N < M → t < M →
        IsReachedCP enc W r ψ → (∀ a : (CPReg M k × W) × PPerm M, t < dbSize a.2 → ψ a = 0) →
        ‖liftW (ciO N enc - ciObar N enc) ψ‖ ≤
          nu r M + 4 * Real.sqrt (2 * N / ((M : ℝ) - t))) ∧
    (∀ (nu : ℕ → ℕ → ℝ), IsReachValidityBound nu →
      ∀ (N M k : ℕ) (enc : Fin M ↪ Bits k) (W : Type) [Fintype W] [DecidableEq W]
        (init : Hil (CPReg M k × W)) (U : ℕ → Op (CPReg M k × W)) (t : ℕ), N < M → t < M →
        IsAlg init U →
        ‖liftW (ciO N enc - ciObar N enc) (ciOState N enc init U t)‖ ≤
          nu (2 * t) M + 4 * Real.sqrt (2 * N / ((M : ℝ) - t))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro N M k enc W _ _ ψ
    exact L27.partA N M k enc W ψ
  · intro nu hnu N M k enc W _ _ r t ψ hNM ht hr hψ
    exact L27.partB nu hnu N M k enc W r t ψ hNM ht hr hψ
  · intro nu hnu N M k enc W _ _ init U t hNM ht hA
    exact L27.partC nu hnu N M k enc W init U t hNM ht hA
