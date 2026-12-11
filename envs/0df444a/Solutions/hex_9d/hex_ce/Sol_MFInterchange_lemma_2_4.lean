-- Prove2me | solution 1 for MFInterchange.lemma_2_4
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T02:25:05.381145+00:00
-- url     : https://prove2.me/submissions/cec58fbc-26cb-454a-829f-03c6921a5e4d

import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy
import Theorems.hex_29.hex_dd.Thm_KWSpectrum_Estimator_eq_2_4_projections

open MFInterchange Matrix Finset
namespace InterchangePort

noncomputable def wordContent {ι α : Type*} [Fintype ι] [DecidableEq α] (w : ι → α) : α →₀ ℕ :=
  ∑ i, Finsupp.single (w i) 1

theorem content_apply {ι α : Type*} [Fintype ι] [DecidableEq α] (w : ι → α) (a : α) :
    wordContent w a = Fintype.card {i // w i = a} := by
  classical
  simp [wordContent, Finsupp.finsetSum_apply, Finsupp.single_apply, Fintype.card_subtype]

theorem same_content_perm {ι α : Type*} [Fintype ι] [DecidableEq α] (w v : ι → α)
    (h : wordContent w = wordContent v) : ∃ π : Equiv.Perm ι, ∀ i, v (π i) = w i := by
  classical
  let E (a : α) : {i // w i = a} ≃ {i // v i = a} :=
    Fintype.equivOfCardEq (by rw [← content_apply,← content_apply,h])
  let π := (Equiv.sigmaFiberEquiv w).symm.trans ((Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv v))
  exact ⟨π, fun i => (E (w i) ⟨i,rfl⟩).property⟩

private abbrev Word (d n : ℕ) := Fin n → Fin d

private noncomputable def table {d n : ℕ} (p : Word d n × Word d n) :=
  wordContent (fun i => (p.2 i,p.1 i))

private theorem orbit_entry {d n : ℕ} (X : Op d n)
    (hper : ∀ (π : Equiv.Perm (Fin n)) (x y : Word d n), X (x ∘ π) (y ∘ π) = X x y)
    {p q : Word d n × Word d n} (he : table p = table q) : X p.1 p.2 = X q.1 q.2 := by
  obtain ⟨π,hπ⟩ := same_content_perm _ _ he
  have hx : q.1 ∘ π = p.1 := funext fun i => congrArg Prod.snd (hπ i)
  have hy : q.2 ∘ π = p.2 := funext fun i => congrArg Prod.fst (hπ i)
  simpa only [hx,hy] using hper π q.1 q.2

/-- The entries of a register-permutation invariant operator are determined
by its pairings against all tensor powers of arbitrary complex matrices. -/
theorem tensor_test_injective {d n : ℕ} (X : Op d n)
    (hper : ∀ (π : Equiv.Perm (Fin n)) (x y : Word d n), X (x ∘ π) (y ∘ π) = X x y)
    (htest : ∀ A : Matrix (Fin d) (Fin d) ℂ, (X * tensorPow n A).trace = 0) : X = 0 := by
  classical
  let f : MvPolynomial (Fin d × Fin d) ℂ :=
    ∑ p : Word d n × Word d n, MvPolynomial.monomial (table p) (X p.1 p.2)
  have hf : f = 0 := by
    apply MvPolynomial.funext
    intro z
    let A : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => z (i,j)
    have hm (p : Word d n × Word d n) :
        MvPolynomial.eval z (MvPolynomial.monomial (table p) (X p.1 p.2)) =
          X p.1 p.2 * ∏ i, A (p.2 i) (p.1 i) := by
      rw [table, wordContent, MvPolynomial.monomial_sum_index]
      have hx (a : Fin d × Fin d) : MvPolynomial.monomial (Finsupp.single a 1) (1:ℂ) = MvPolynomial.X a := rfl
      simp [hx, A]
    simpa only [f, map_sum, hm, Fintype.sum_prod_type, map_zero, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, tensorPow, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_comm z] using (show
      (∑ x : Word d n, ∑ y : Word d n, X x y * ∏ i, A (y i) (x i)) = 0 from htest A)
  ext x y
  let t := table (x,y)
  let s : Finset (Word d n × Word d n) := univ.filter fun q => table q = t
  have hne : s.Nonempty := ⟨(x,y),mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have he := congrArg (MvPolynomial.coeff t) hf
  simp only [f, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    MvPolynomial.coeff_zero] at he
  have he' : (∑ p ∈ s, X p.1 p.2) = 0 := by
    simpa only [s, Finset.sum_filter, eq_comm] using he
  have hk : (∑ p ∈ s, X p.1 p.2) = (s.card : ℂ) * X x y := by
    calc
      _ = ∑ _p ∈ s, X x y := Finset.sum_congr rfl fun p hp =>
        orbit_entry X hper (mem_filter.mp hp).2
      _ = _ := by simp
  rw [hk] at he'
  exact (mul_eq_zero.mp he').resolve_left (by exact_mod_cast hne.card_pos.ne')
/-- Testing Hermitian arguments suffices. On the affine pencil H+zK the
pairing is polynomial in z and is zero on all the real natural numbers. -/
theorem hermitian_tensor_test {d n : ℕ} (X : Op d n)
    (h : ∀ A : Matrix (Fin d) (Fin d) ℂ, A.IsHermitian → (X * tensorPow n A).trace = 0)
    (A : Matrix (Fin d) (Fin d) ℂ) : (X * tensorPow n A).trace = 0 := by
  classical
  let H := (realPart A : Matrix (Fin d) (Fin d) ℂ)
  let K := (imaginaryPart A : Matrix (Fin d) (Fin d) ℂ)
  have hH : H.IsHermitian := (realPart A).property
  have hK : K.IsHermitian := (imaginaryPart A).property
  let f : Polynomial ℂ := ∑ x : Word d n, ∑ y : Word d n, Polynomial.C (X x y) *
    ∏ i : Fin n, (Polynomial.C (H (y i) (x i)) + Polynomial.X * Polynomial.C (K (y i) (x i)))
  have eval (z : ℂ) : f.eval z = (X * tensorPow n (H + z • K)).trace := by
    simp [f, Polynomial.eval_finsetSum, Polynomial.eval_prod, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, tensorPow, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_comm z]
  have roots : Set.range (fun t : ℕ => (t:ℂ)) ⊆ {z | f.IsRoot z} := by
    rintro _ ⟨t,rfl⟩
    change f.eval (t:ℂ) = 0
    rw [eval]
    exact h _ (hH.add (hK.smul (by simp [IsSelfAdjoint])))
  have hf := f.eq_zero_of_infinite_isRoot ((Set.infinite_range_of_injective
    (Nat.cast_injective (R := ℂ))).mono roots)
  have hh := eval Complex.I
  rw [hf, Polynomial.eval_zero, show H + Complex.I • K = A from realPart_add_I_smul_imaginaryPart A] at hh
  exact hh.symm

end InterchangePort

open MFInterchange Matrix Finset
namespace InterchangePort
variable {n d : ℕ}
theorem tensorPow_mul (g h : Matrix (Fin d) (Fin d) ℂ) : tensorPow n g * tensorPow n h = tensorPow n (g*h) := by
  ext x y
  simp only [Matrix.mul_apply,tensorPow,Matrix.of_apply,← Finset.prod_mul_distrib,
    Finset.prod_univ_sum,Fintype.piFinset_univ]

theorem tensorPow_adjoint (g : Matrix (Fin d) (Fin d) ℂ) : (tensorPow n g)ᴴ = tensorPow n gᴴ := by
  ext x y
  simp [tensorPow, Matrix.conjTranspose_apply]

theorem tensorPow_one : tensorPow n (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  ext x y
  by_cases h : x = y
  · simp [h,tensorPow,Matrix.one_apply]
  · obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! hn
      exact h (funext hn)
    simp only [tensorPow,Matrix.of_apply,Matrix.one_apply,if_neg h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

theorem tensorPow_unitary (g : Matrix (Fin d) (Fin d) ℂ) (hg : g ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    tensorPow n g ∈ Matrix.unitaryGroup (Fin n → Fin d) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change tensorPow n g * (tensorPow n g)ᴴ = 1
  rw [tensorPow_adjoint, tensorPow_mul, (show g * gᴴ = 1 from hg.2), tensorPow_one]

theorem perm_left (π : Equiv.Perm (Fin n)) (X : Op d n) (x y : Fin n → Fin d) :
    (P d π * X) x y = X (x ∘ π) y := by
  classical
  have key (w : Fin n → Fin d) : x = w ∘ π.symm ↔ w = x ∘ π := by
    constructor
    · rintro rfl; ext; simp
    · rintro rfl; ext; simp
  simp only [Matrix.mul_apply, P, QAlgorithms.Schur.tensorPermutation, Matrix.of_apply, key,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem perm_unitary (π : Equiv.Perm (Fin n)) : P d π ∈ Matrix.unitaryGroup (Fin n → Fin d) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change P d π * (P d π)ᴴ = 1
  ext x y
  have h (z : Fin n → Fin d) : (z ∘ π) ∘ π.symm = z := by ext; simp
  rw [perm_left, Matrix.conjTranspose_apply]
  by_cases he : x = y <;> simp [P, QAlgorithms.Schur.tensorPermutation, h, Matrix.one_apply, he, eq_comm]

end InterchangePort


open MFInterchange Matrix Finset
namespace InterchangePort

theorem comm_joint_actions {d n : ℕ} {X : Op d n} (h : X ∈ commJoint d n) :
    (∀ π : Equiv.Perm (Fin n), Commute X (P d π)) ∧
    (∀ U : Matrix.specialUnitaryGroup (Fin d) ℂ, Commute X (Q n U)) := by
  change ∀ g ∈ _, g * X = X * g at h
  have hp1 : P d (1 : Equiv.Perm (Fin n)) = 1 := by ext; rfl
  have hq1 : Q n (1 : Matrix.specialUnitaryGroup (Fin d) ℂ) = 1 := tensorPow_one
  constructor
  · intro π
    have he := h _ ⟨(1,π),rfl⟩
    change X * _ = _ * X
    simpa [hq1] using he.symm
  · intro U
    have he := h _ ⟨(U,1),rfl⟩
    change X * _ = _ * X
    simpa [hp1] using he.symm

private theorem tensorPow_scale {d n : ℕ} (z : ℂ) (U : Matrix (Fin d) (Fin d) ℂ) :
    tensorPow n (z • U) = z ^ n • tensorPow n U := by
  ext x y
  simp [tensorPow,Finset.prod_mul_distrib]

theorem comm_tensor_unitary {d n : ℕ} (hd : 0 < d) {X : Op d n}
    (h : ∀ V : Matrix.specialUnitaryGroup (Fin d) ℂ, Commute X (Q n V))
    (U : Matrix.unitaryGroup (Fin d) ℂ) : Commute X (tensorPow n U.val) := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (U.val.det) hd
  have hn : ‖z‖ ^ d = 1 := by
    rw [← norm_pow, hz]
    exact CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary U.property)
  have hn1 : ‖z‖ = 1 := (pow_left_inj₀ (norm_nonneg _) zero_le_one hd.ne').mp (by simpa using hn)
  have hz0 : z ≠ 0 := fun he => by simp [he] at hn1
  have hu : z⁻¹ • U.val ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    apply Matrix.mem_unitaryGroup_iff.mpr
    change (z⁻¹ • U.val) * (z⁻¹ • U.val)ᴴ = 1
    rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      (show U.val * U.valᴴ = 1 from U.property.2)]
    have he : star (z⁻¹) * z⁻¹ = 1 := by
      change (starRingEnd ℂ) (z⁻¹) * z⁻¹ = 1
      rw [Complex.conj_mul',norm_inv,hn1]
      norm_num
    rw [he,one_smul]
  have hdet : (z⁻¹ • U.val).det = 1 := by
    rw [Matrix.det_smul, Fintype.card_fin, inv_pow, ← hz, inv_mul_cancel₀ (pow_ne_zero _ hz0)]
  let V : Matrix.specialUnitaryGroup (Fin d) ℂ := ⟨_,⟨hu,hdet⟩⟩
  have hh := (h V).smul_right (z^n)
  change Commute X (z ^ n • tensorPow n (z⁻¹ • U.val)) at hh
  rwa [← tensorPow_scale, smul_smul,mul_inv_cancel₀ hz0,one_smul] at hh

private theorem tensor_diag {d n : ℕ} (v : Fin d → ℂ) :
    tensorPow n (Matrix.diagonal v) = Matrix.diagonal (fun w : Fin n → Fin d => ∏ i, v (w i)) := by
  classical
  ext x y
  by_cases e : x=y
  · subst y; simp [tensorPow]
  · have he : ∃ i, x i ≠ y i := by simpa [funext_iff] using e
    obtain ⟨i,hi⟩ := he
    rw [Matrix.diagonal_apply_ne _ e]
    apply Finset.prod_eq_zero (mem_univ i)
    exact Matrix.diagonal_apply_ne _ hi

theorem zero_of_joint_diagonal {d n : ℕ} (hd : 0 < d) (X : Op d n)
    (hX : X ∈ commJoint d n) (hz : ∀ x, X x x = 0) : X = 0 := by
  classical
  obtain ⟨hP,hU⟩ := comm_joint_actions hX
  apply tensor_test_injective X
  · intro π x y
    have he := congrFun₂ (hP π).eq x (y ∘ π)
    have key : (y ∘ π) ∘ π.symm = y := by ext; simp
    rw [perm_left] at he
    simpa only [Matrix.mul_apply, P, QAlgorithms.Schur.tensorPermutation, Matrix.of_apply,key,
      mul_ite, mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true] using he.symm
  apply hermitian_tensor_test X
  intro A hA
  let U := hA.eigenvectorUnitary
  have hc := (comm_tensor_unitary hd hU U).eq
  rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply, ← tensorPow_mul, ← tensorPow_mul]
  change (X * (tensorPow n U.val * _ * tensorPow n (U.val)ᴴ)).trace = 0
  rw [← tensorPow_adjoint]
  change (X * (tensorPow n U.val * _ * (tensorPow n U.val)ᴴ)).trace = 0
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hc, Matrix.mul_assoc (tensorPow n U.val) X,
    Matrix.trace_mul_cycle, (show (tensorPow n U.val)ᴴ * tensorPow n U.val = 1 from
      (tensorPow_unitary U.val U.property).1), Matrix.one_mul, tensor_diag]
  simp [Matrix.trace,Matrix.diag,Matrix.mul_diagonal,hz]
end InterchangePort


open MFInterchange Matrix Finset
namespace InterchangePort

/-- PaperLib's Tau Ceti bounded-row constructor, specialized to the pinned
mission interface. Row indexing and trailing-zero conventions are unchanged. -/
private def diagramOfCounts {d : ℕ} (f : Fin d → ℕ) (hf : Antitone f) :=
  YoungDiagram.ofRowLens (List.ofFn f) hf.sortedGE_ofFn

private theorem rows_of_counts {d : ℕ} (f : Fin d → ℕ) (hf : Antitone f) (i : Fin d) :
    (diagramOfCounts f hf).rowLen i = f i := by
  have h : (i : ℕ) < (List.ofFn f).length := by simp
  simpa [diagramOfCounts] using
    YoungDiagram.rowLen_ofRowLens (w := List.ofFn f) (hw := hf.sortedGE_ofFn) ⟨i, h⟩

private theorem height_of_counts {d : ℕ} (f : Fin d → ℕ) (hf : Antitone f) :
    (diagramOfCounts f hf).colLen 0 ≤ d := by
  by_contra! he
  have hm : (d, 0) ∈ diagramOfCounts f hf := YoungDiagram.mem_iff_lt_colLen.mpr he
  obtain ⟨hi,_⟩ := YoungDiagram.mem_ofRowLens.mp hm
  simp at hi

private noncomputable def countSort {d n : ℕ} (w : Fin n → Fin d) : Equiv.Perm (Fin d) :=
  Tuple.sort (fun a => OrderDual.toDual (wordContent w a))

private theorem count_antitone {d n : ℕ} (w : Fin n → Fin d) :
    Antitone (fun a => wordContent w (countSort w a)) :=
  Tuple.monotone_sort (fun a => OrderDual.toDual (wordContent w a))

noncomputable def wordShape {d n : ℕ} (w : Fin n → Fin d) : Omega d n := by
  classical
  let f := fun a => wordContent w (countSort w a)
  let D := diagramOfCounts f (count_antitone w)
  have hh := height_of_counts f (count_antitone w)
  refine ⟨D, ?_, hh⟩
  have fibers : D.card = ∑ i ∈ range d, D.rowLen i := by
    simp_rw [YoungDiagram.rowLen_eq_card]
    apply Finset.card_eq_sum_card_fiberwise
    exact fun c hc => mem_range.mpr ((YoungDiagram.mem_iff_lt_colLen.mp hc).trans_le
      ((D.colLen_anti 0 c.2 c.2.zero_le).trans hh))
  rw [fibers, ← Fin.sum_univ_eq_sum_range D.rowLen]
  change (∑ i : Fin d, (diagramOfCounts f _).rowLen i) = n
  simp_rw [rows_of_counts]
  rw [show ∑ i, f i = ∑ a, wordContent w a from Equiv.sum_comp (countSort w) _]
  simp_rw [content_apply]
  rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv w), Fintype.card_fin]

private theorem shape_rows {d n : ℕ} (w : Fin n → Fin d) (i : Fin d) :
    rows (wordShape w) i = wordContent w (countSort w i) := rows_of_counts _ (count_antitone w) i

private theorem diag_relabel {d n : ℕ} (hd : 0 < d) {X : Op d n} (hX : X ∈ commJoint d n)
    (σ : Equiv.Perm (Fin d)) (w : Fin n → Fin d) :
    X (σ ∘ w) (σ ∘ w) = X w w := by
  classical
  let e : Equiv.Perm (Fin n → Fin d) := (Equiv.refl (Fin n)).arrowCongr σ
  have hu : σ.permMatrix ℂ ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    apply Matrix.mem_unitaryGroup_iff.mpr
    change σ.permMatrix ℂ * (σ.permMatrix ℂ)ᴴ = 1
    rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
  have hc := (comm_tensor_unitary hd (comm_joint_actions hX).2 ⟨_,hu⟩).eq
  have hp : tensorPow n (σ.permMatrix ℂ) = e.permMatrix ℂ := by
    ext x y
    simp [tensorPow,Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, Fintype.prod_boole,
      e, Equiv.arrowCongr, funext_iff, Function.comp_def]
  change X * tensorPow n (σ.permMatrix ℂ) = _ at hc
  rw [hp, PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul] at hc
  have he := congrFun₂ hc w (e w)
  change X w (e.symm (e w)) = X (e w) (e w) at he
  rw [e.symm_apply_apply] at he
  exact he.symm

theorem shape_diagonal {d n : ℕ} (hd : 0 < d) {X : Op d n} (hX : X ∈ commJoint d n)
    {x y : Fin n → Fin d} (he : wordShape x = wordShape y) : X x x = X y y := by
  classical
  let σ := (countSort x).symm.trans (countSort y)
  have hcounts : wordContent (σ ∘ x) = wordContent y := by
    ext a
    obtain ⟨i,rfl⟩ := (countSort y).surjective a
    have h := congrArg (fun lam => rows lam i) he
    rw [shape_rows, shape_rows] at h
    rw [← h, content_apply,content_apply]
    apply Fintype.card_congr
    apply Equiv.subtypeEquivRight
    intro j
    change countSort y ((countSort x).symm (x j)) = countSort y i ↔ x j = countSort x i
    rw [Equiv.apply_eq_iff_eq, Equiv.symm_apply_eq]
  obtain ⟨π,hπ⟩ := same_content_perm _ _ hcounts
  have hw : y ∘ π = σ ∘ x := funext hπ
  have hP := (comm_joint_actions hX).1
  have eq := congrFun₂ (hP π).eq y (y ∘ π)
  have key : (y ∘ π) ∘ π.symm = y := by ext; simp
  rw [perm_left] at eq
  have hy : X (y ∘ π) (y ∘ π) = X y y := by
    simpa only [Matrix.mul_apply, P, QAlgorithms.Schur.tensorPermutation, Matrix.of_apply, key,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] using eq.symm
  rwa [hw, diag_relabel hd hX] at hy

end InterchangePort


open MFInterchange Matrix Finset
namespace InterchangePort

private theorem finrank_commJoint_le {d n : ℕ} (hd : 0 < d) :
    Module.finrank ℂ (commJoint d n) ≤ Fintype.card (Omega d n) := by
  classical
  let rep (lam : Omega d n) : Fin n → Fin d :=
    if h : ∃ w, wordShape w = lam then h.choose else fun _ => ⟨0,hd⟩
  let diagMap : commJoint d n →ₗ[ℂ] (Omega d n → ℂ) :=
    { toFun := fun X lam => X.val (rep lam) (rep lam)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective diagMap := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro X h
    apply Subtype.ext
    apply zero_of_joint_diagonal hd X.val X.property
    intro w
    have he : ∃ y, wordShape y = wordShape w := ⟨w,rfl⟩
    have hr : wordShape (rep (wordShape w)) = wordShape w := by
      simp only [rep,dif_pos he]
      exact he.choose_spec
    rw [← shape_diagonal hd X.property hr]
    exact congrFun h (wordShape w)
  simpa only [Module.finrank_fintype_fun_eq_card] using LinearMap.finrank_le_finrank_of_injective hinj

theorem commJoint_eq_span {d n : ℕ} (hd : 2 ≤ d) :
    commJoint d n = Submodule.span ℂ (Set.range (Pi (d := d) (n := n))) := by
  classical
  have hp (i : Omega d n) := KWSpectrum.Estimator.eq_2_4_projections i
  have hi : LinearIndependent ℂ (Pi (d := d) (n := n)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c h i
    have hc := congrArg ((Pi i) * ·) h
    rw [Finset.mul_sum, Matrix.mul_zero] at hc
    simp_rw [Matrix.mul_smul] at hc
    rw [Finset.sum_eq_single i] at hc
    · rw [show Pi i * Pi i = Pi i from (hp i).2.2.1] at hc
      exact (smul_eq_zero.mp hc).resolve_right (hp i).1
    · intro j _ hj
      rw [show Pi i * Pi j = 0 from (hp i).2.2.2.1 j hj, smul_zero]
    · simp
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change ∀ g ∈ _, g * Pi i = Pi i * g
    rintro _ ⟨⟨U,π⟩,rfl⟩
    exact (((hp i).2.2.2.2.2.1 U.val).mul_right ((hp i).2.2.2.2.2.2.1 π)).eq.symm
  · rw [finrank_span_eq_card hi]
    exact finrank_commJoint_le (by omega)

end InterchangePort

open MFInterchange
theorem solution (d n : ℕ) (hd : 2 ≤ d) (hn : 2 ≤ n) :
    commJoint d n = Submodule.span ℂ (Set.range (Pi (d := d) (n := n))) := InterchangePort.commJoint_eq_span hd
