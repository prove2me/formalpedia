-- Prove2me | solution 1 for FiniteFunctionMatrix.det_one_sub_smul_transition
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-12T16:30:25.0681+00:00
-- url     : https://prove2.me/submissions/34f7a6cb-460d-4c54-b297-656525bd1370

import Mathlib

namespace FiniteFunctionMatrix

private def transition {ι R : Type*} [DecidableEq ι] [Semiring R]
    (f : ι → ι) : Matrix ι ι R :=
  fun i j => if f i = j then 1 else 0

end FiniteFunctionMatrix

namespace FiniteFunctionMatrix

open scoped BigOperators Classical
open Equiv Function Matrix

private theorem cyclic_permutation_terms {ι : Type*} (σ τ : Perm ι)
    (hcycle : ∀ x y : ι, ∃ m : ℕ, (σ : ι → ι)^[m] x = y)
    (hcompatible : ∀ i, τ i = i ∨ σ (τ i) = i) :
    τ = 1 ∨ τ = σ⁻¹ := by
  classical
  by_cases h : τ = 1
  · exact Or.inl h
  right
  have hmove : ∃ i, τ i ≠ i := by
    by_contra! hfix
    exact h (Equiv.ext hfix)
  obtain ⟨x, hx⟩ := hmove
  have hstep (i : ι) (hi : τ i ≠ i) : τ (σ i) ≠ σ i := by
    have hinv : τ.symm i ≠ i := by
      intro he
      exact hi (by simpa only [Equiv.apply_symm_apply] using congrArg τ he.symm)
    have hpre : σ i = τ.symm i := by
      rcases hcompatible (τ.symm i) with hfix | hpred
      · exact (hinv (by simpa using hfix.symm)).elim
      · simpa using hpred
    rw [hpre, Equiv.apply_symm_apply]
    exact Ne.symm hinv
  have hall (i : ι) : τ i ≠ i := by
    obtain ⟨m, rfl⟩ := hcycle x i
    induction m with
    | zero => exact hx
    | succ m ih => rw [Function.iterate_succ_apply']; exact hstep _ ih
  apply Equiv.ext
  intro i
  apply σ.injective
  simpa using (hcompatible i).resolve_left (hall i)

/-- A cyclic permutation on a nonempty finite set contributes one determinant factor. -/
private theorem det_one_sub_smul_transition_of_cycle
    {ι R : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [CommRing R]
    (σ : Perm ι) (t : R)
    (hcycle : ∀ x y : ι, ∃ m : ℕ, (σ : ι → ι)^[m] x = y) :
    (1 - t • (transition (σ : ι → ι) : Matrix ι ι R)).det =
      1 - t ^ Fintype.card ι := by
  classical
  rcases subsingleton_or_nontrivial ι with hsingleton | hnontrivial
  · let _ := hsingleton
    let _ : Unique ι := uniqueOfSubsingleton (Classical.choice ‹Nonempty ι›)
    rw [Matrix.det_unique]
    simp [transition, Subsingleton.elim (σ default) default]
  have hmove (i : ι) : σ i ≠ i := by
    intro hi
    obtain ⟨j, hj⟩ := exists_ne i
    obtain ⟨m, hm⟩ := hcycle i j
    exact hj (hm.symm.trans ((show Function.IsFixedPt (σ : ι → ι) i from hi).iterate m))
  have hcycle' : σ.IsCycle := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    refine ⟨i, hmove i, fun j _ => ?_⟩
    obtain ⟨m, hm⟩ := hcycle i j
    exact ⟨m, by simpa [Equiv.Perm.coe_pow] using hm⟩
  have hsupport : σ.support = Finset.univ :=
    Finset.eq_univ_of_forall fun i => Equiv.Perm.mem_support.mpr (hmove i)
  let P : Matrix ι ι R := transition (σ : ι → ι)
  let M : Matrix ι ι R := 1 - t • P
  have hdiag (i : ι) : M i i = 1 := by
    simp [M, P, transition, hmove i]
  have hinv (i : ι) : M (σ⁻¹ i) i = -t := by
    have hi : σ.symm i ≠ i := by
      intro he
      exact hmove i (by simpa only [Equiv.apply_symm_apply] using congrArg σ he.symm)
    change M (σ.symm i) i = -t
    simp [M, P, transition, hi]
  let term (τ : Perm ι) : R := (Equiv.Perm.sign τ : ℤ) * ∏ i, M (τ i) i
  have hd : M.det = ∑ τ, term τ := Matrix.det_apply' M
  have hne : (1 : Perm ι) ≠ σ⁻¹ := by
    intro he
    obtain ⟨i⟩ := ‹Nonempty ι›
    apply hmove i
    have hi : σ⁻¹ i = i := congrArg (fun p : Perm ι => p i) he.symm
    change σ.symm i = i at hi
    simpa only [Equiv.apply_symm_apply] using congrArg σ hi.symm
  have hzero (τ : Perm ι) (hτ : τ ∉ ({1, σ⁻¹} : Finset (Perm ι))) : term τ = 0 := by
    obtain ⟨i, hi, hj⟩ : ∃ i, τ i ≠ i ∧ σ (τ i) ≠ i := by
      by_contra! h
      exact hτ (by simpa using cyclic_permutation_terms σ τ hcycle fun i => or_iff_not_imp_left.mpr (h i))
    have hentry : M (τ i) i = 0 := by
      simp [M, P, transition, hi, hj]
    unfold term
    rw [Finset.prod_eq_zero (f := fun j => M (τ j) j) (Finset.mem_univ i) hentry, mul_zero]
  have hsum : (∑ τ, term τ) = term 1 + term σ⁻¹ := by
    rw [← Finset.sum_pair hne]
    exact (Finset.sum_subset (Finset.subset_univ _) fun τ _ hτ => hzero τ hτ).symm
  have hsign : ((Equiv.Perm.sign σ : ℤ) : R) = -(-1 : R) ^ Fintype.card ι := by
    rw [hcycle'.sign, hsupport, Finset.card_univ]
    norm_cast
  change M.det = _
  rw [hd, hsum]
  simp only [term, Equiv.Perm.one_apply, hdiag, Finset.prod_const, Finset.card_univ,
    one_pow, Equiv.Perm.sign_one, Units.val_one, Int.cast_one, mul_one, hinv,
    Equiv.Perm.sign_inv, hsign]
  rw [neg_mul, ← mul_pow, neg_one_mul, neg_neg, sub_eq_add_neg]


/-- The restriction of a self-map to its periodic points is a permutation. -/
private noncomputable def periodicPermutation {ι : Type*} (f : ι → ι) :
    Perm (Function.periodicPts f) :=
  (Function.bijOn_periodicPts f).equiv f

private theorem mem_periodicPts_of_compatible_perm {ι : Type*} (f : ι → ι)
    {p : ι → Prop} [Finite (Subtype p)] (τ : Perm (Subtype p))
    (hcompatible : ∀ i, τ i = i ∨ f (τ i).val = i.val)
    (x : Subtype p) (hx : τ x ≠ x) :
    x.val ∈ Function.periodicPts f := by
  have hmove (m : ℕ) : τ ((τ : Subtype p → Subtype p)^[m] x) ≠ (τ : Subtype p → Subtype p)^[m] x := by
    induction m with
    | zero => exact hx
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact fun he => ih (τ.injective he)
  have hreturn (m : ℕ) : f^[m] ((τ : Subtype p → Subtype p)^[m] x).val = x.val := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply f, Function.iterate_succ_apply' (τ : Subtype p → Subtype p),
        (hcompatible _).resolve_left (hmove m)]
      exact ih
  obtain ⟨m, hm, hperiodic⟩ := Function.mem_periodicPts.mp (τ.injective.mem_periodicPts x)
  change (τ : Subtype p → Subtype p)^[m] x = x at hperiodic
  have h := hreturn m
  rw [hperiodic] at h
  exact Function.mk_mem_periodicPts hm h

private theorem det_transient_block_eq_one {ι R : Type*}
    [Fintype ι] [DecidableEq ι] [CommRing R] (f : ι → ι) (t : R) :
    let M := (1 - t • transition f : Matrix ι ι R)
    (M.toSquareBlockProp fun i => i ∉ Function.periodicPts f).det = 1 := by
  classical
  let V := {i : ι // i ∉ Function.periodicPts f}
  let M : Matrix ι ι R := 1 - t • transition f
  let Q : Matrix V V R := M.toSquareBlockProp fun i => i ∉ Function.periodicPts f
  change Q.det = 1
  have hentry (i j : V) : Q i j =
      (if i = j then 1 else 0) - t * (if f i.val = j.val then 1 else 0) := by
    by_cases h : i = j
    · subst j
      simp [Q, M, Matrix.toSquareBlockProp, Matrix.toBlock_apply, transition]
    · have h' : i.val ≠ j.val := fun he => h (Subtype.ext he)
      simp [Q, M, Matrix.toSquareBlockProp, Matrix.toBlock_apply, transition, h, h']
  have hdiag (i : V) : Q i i = 1 := by
    have hne : f i.val ≠ i.val := by
      intro he
      apply i.property
      exact Function.mk_mem_periodicPts (n := 1) Nat.zero_lt_one
        (by simpa [Function.IsPeriodicPt, Function.IsFixedPt] using he)
    simp [hentry, hne]
  rw [Matrix.det_apply']
  refine (Finset.sum_eq_single (1 : Perm V) ?_ ?_).trans ?_
  · intro τ _ hτ
    obtain ⟨x, hx⟩ : ∃ x, τ x ≠ x := by
      by_contra! hfix
      exact hτ (Equiv.ext hfix)
    obtain ⟨i, hne, hj⟩ : ∃ i, τ i ≠ i ∧ f (τ i).val ≠ i.val := by
      by_contra! hall
      exact x.property (mem_periodicPts_of_compatible_perm f τ
        (fun i => or_iff_not_imp_left.mpr (hall i)) x hx)
    have hentryzero : Q (τ i) i = 0 := by simp [hentry, hne, hj]
    rw [Finset.prod_eq_zero (f := fun j => Q (τ j) j) (Finset.mem_univ i) hentryzero, mul_zero]
  · simp
  · simp [hdiag]

/-- Removing transient vertices leaves the determinant unchanged. -/
private theorem det_one_sub_smul_transition_eq_periodic
    {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] (f : ι → ι) (t : R) :
    (1 - t • (transition f : Matrix ι ι R)).det =
      (1 - t • (transition (periodicPermutation f : Function.periodicPts f → Function.periodicPts f) :
        Matrix (Function.periodicPts f) (Function.periodicPts f) R)).det := by
  classical
  let M : Matrix ι ι R := 1 - t • transition f
  have hblock (i : ι) (hi : i ∈ Function.periodicPts f)
      (j : ι) (hj : j ∉ Function.periodicPts f) : M i j = 0 := by
    have hne : i ≠ j := fun h => hj (h ▸ hi)
    have hne' : f i ≠ j := fun h => hj (h ▸ (Function.bijOn_periodicPts f).mapsTo hi)
    simp [M, transition, hne, hne']
  change M.det = _
  rw [M.twoBlockTriangular_det' (· ∈ Function.periodicPts f) hblock,
    det_transient_block_eq_one f t, mul_one]
  congr 1
  ext i j
  have h (i : Function.periodicPts f) : (periodicPermutation f i).val = f i.val := rfl
  simp [M, Matrix.toSquareBlockProp, Matrix.toBlock_apply, Matrix.one_apply, transition,
    Subtype.ext_iff, h]


/-- The cycles of a permutation, indexed by the equivalence relation of lying on the same cycle.
This includes singleton cycles at fixed points. -/
private noncomputable def cycleClasses {ι : Type*} [Fintype ι] (σ : Perm ι) :
    Finset (Quotient (Equiv.Perm.SameCycle.setoid σ)) :=
  Finset.univ.image (Quotient.mk (Equiv.Perm.SameCycle.setoid σ))

/-- The determinant factors over all cycles of a finite permutation. -/
private theorem det_one_sub_smul_transition_perm
    {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] (σ : Perm ι) (t : R) :
    (1 - t • (transition (σ : ι → ι) : Matrix ι ι R)).det =
      ∏ c ∈ cycleClasses σ,
        (1 - t ^ Nat.card {i : ι // Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i = c}) := by
  classical
  let C := Quotient (Equiv.Perm.SameCycle.setoid σ)
  let _ : Fintype C := Fintype.ofFinite C
  let _ : LinearOrder C := LinearOrder.lift' (Fintype.equivFin C) (Fintype.equivFin C).injective
  let b : ι → C := Quotient.mk (Equiv.Perm.SameCycle.setoid σ)
  let M : Matrix ι ι R := 1 - t • transition (σ : ι → ι)
  have hb (i : ι) : b (σ i) = b i :=
    Quotient.sound ((Equiv.Perm.sameCycle_apply_left).2 (Equiv.Perm.SameCycle.rfl))
  have htri : M.BlockTriangular b := by
    intro i j hlt
    have hne : i ≠ j := fun h => by subst j; exact (lt_irrefl _ hlt)
    have hne' : σ i ≠ j := fun h => by rw [← h, hb] at hlt; exact (lt_irrefl _ hlt)
    simp [M, transition, hne, hne']
  change M.det = _
  rw [htri.det]
  refine Finset.prod_congr rfl fun c hc => ?_
  let V := {i : ι // b i = c}
  let cperm : Perm V := σ.subtypePerm (fun i => by rw [hb])
  have hcperm (i : V) : (cperm i).val = σ i.val := rfl
  have hcycle (x y : V) : ∃ m : ℕ, (cperm : V → V)^[m] x = y := by
    have hquot : b x.val = b y.val := x.property.trans y.property.symm
    obtain ⟨m, -, hm⟩ := Equiv.Perm.SameCycle.exists_pow_eq' (Quotient.exact hquot)
    refine ⟨m, Subtype.ext ?_⟩
    rw [Equiv.Perm.coe_pow σ m] at hm
    refine Eq.trans ?_ hm
    clear hm
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply' (cperm : V → V), Function.iterate_succ_apply' (σ : ι → ι),
        hcperm, ih]
  let _ : Nonempty V := by
    obtain ⟨i, hi⟩ := Quotient.exists_rep c
    exact ⟨⟨i, hi⟩⟩
  have hmatrix : M.toSquareBlock b c = (1 - t • (transition (cperm : V → V) : Matrix V V R)) := by
    ext i j
    simp [M, Matrix.toSquareBlock_def, Matrix.one_apply, transition, Subtype.ext_iff]
    by_cases h : σ i.val = j.val
    · have h' : cperm i = j := Subtype.ext h
      simp [h, h']
    · have h' : cperm i ≠ j := fun he => h (congrArg Subtype.val he)
      simp [h, h']
  rw [hmatrix, det_one_sub_smul_transition_of_cycle cperm t hcycle, Fintype.card_eq_nat_card]

/-- The determinant of the finite self-map transition matrix factors over its directed cycles. -/
private theorem det_one_sub_smul_transition
    {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] (f : ι → ι) (t : R) :
    let σ := periodicPermutation f
    (1 - t • (transition f : Matrix ι ι R)).det =
      ∏ c ∈ cycleClasses σ,
        (1 - t ^ Nat.card
          {i : Function.periodicPts f // Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i = c}) := by
  dsimp only
  rw [det_one_sub_smul_transition_eq_periodic f t, det_one_sub_smul_transition_perm]

end FiniteFunctionMatrix

open scoped BigOperators Classical

theorem solution {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (f : ι → ι) (t : R) :
    let P : Matrix ι ι R := fun i j => if f i = j then 1 else 0
    let σ := (Function.bijOn_periodicPts f).equiv f
    let cycleOf := Quotient.mk (Equiv.Perm.SameCycle.setoid σ)
    (1 - t • P).det =
      ∏ c ∈ Finset.univ.image cycleOf,
        (1 - t ^ Nat.card {x : Function.periodicPts f // cycleOf x = c}) := by
  exact FiniteFunctionMatrix.det_one_sub_smul_transition f t
