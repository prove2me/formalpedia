-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Gap48.P17.real_clifford_type_mirrors
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T07:44:24.702488+00:00
-- url     : https://prove2.me/submissions/0c79093d-f7ea-43f5-a714-e2f8bda712a9

import Definitions.hex_e8.hex_f6.Def_QAlgorithms_Papers_Independent_Gap48_P17

open QAlgorithms.Papers.Independent.Gap48.P17
open CliffordAlgebra
open scoped BigOperators Matrix Matrix.Norms.Elementwise TensorProduct

set_option maxRecDepth 1024

noncomputable section

private abbrev signatureForm (p q : ℕ) := cliffordQ (signatureMatrix p q)

private def definite (n : ℕ) (c : ℝ) : QuadraticForm ℝ (Fin n → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ fun _ => c

private abbrev splitForm (p q : ℕ) := (definite p (-1)).prod (definite q 1)

private theorem signatureForm_apply (p q : ℕ) (x : Fin (p + q) → ℝ) :
    signatureForm p q x = ∑ i, x i * ((if i.val < p then -1 else 1) * x i) := by
  have h : -signatureMatrix p q = Matrix.diagonal (fun i => if i.val < p then -1 else 1) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [signatureMatrix, Matrix.neg_apply, Matrix.diagonal_apply_eq]
      split_ifs <;> norm_num
    · simp [signatureMatrix, Matrix.diagonal_apply_ne _ hij]
  simp only [signatureForm, cliffordQ, h, Matrix.toQuadraticForm',
    LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply', dotProduct,
    Matrix.mulVec_diagonal]

private def splitSignature (p q : ℕ) : (signatureForm p q).IsometryEquiv (splitForm p q) where
  toLinearEquiv := (LinearEquiv.funCongrLeft ℝ ℝ finSumFinEquiv).trans
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ)
  map_app' x := by
    change (definite p (-1)).prod (definite q 1)
      (fun i => x (Fin.castAdd q i), fun i => x (Fin.natAdd p i)) = _
    rw [signatureForm_apply, Fin.sum_univ_add, QuadraticMap.prod_apply]
    simp only [definite, QuadraticMap.weightedSumSquares_apply, smul_eq_mul,
      Fin.val_castAdd, Fin.val_natAdd, Fin.isLt, ↓reduceIte, Nat.not_lt_of_ge (Nat.le_add_right _ _)]
    congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

private def line (c : ℝ) : QuadraticForm ℝ ℝ := c • QuadraticMap.sq

private def splitLast (n : ℕ) (c : ℝ) :
    (definite (n + 1) c).IsometryEquiv ((definite n c).prod (line c)) where
  toLinearEquiv := (LinearEquiv.funCongrLeft ℝ ℝ finSumFinEquiv).trans
    ((LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).trans
      ((LinearEquiv.refl ℝ (Fin n → ℝ)).prodCongr (LinearEquiv.funUnique (Fin 1) ℝ ℝ)))
  map_app' x := by
    change (definite n c).prod (line c)
      (fun i => x (Fin.castAdd 1 i), x (Fin.natAdd n 0)) = _
    simp [definite, line, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_add,
      QuadraticMap.prod_apply]

private abbrev plane := CliffordAlgebraQuaternion.Q (-1 : ℝ) 1

private def splitHyperbolic (p q : ℕ) :
    (signatureForm (p + 1) (q + 1)).IsometryEquiv ((signatureForm p q).prod plane) :=
  (splitSignature _ _).trans <| ((splitLast p (-1)).prod (splitLast q 1)).trans <|
    (QuadraticMap.IsometryEquiv.prodProdProdComm ..).trans <|
      (splitSignature p q).symm.prod (.refl plane)

private def splitNegative (p q : ℕ) :
    (signatureForm (p + 1) q).IsometryEquiv (EquivEven.Q' (signatureForm p q)) :=
  (splitSignature _ _).trans <| ((splitLast p (-1)).prod (.refl (definite q 1))).trans <|
    regroup.trans <| (splitSignature p q).symm.prod negLine
where
  regroup : ((definite p (-1)).prod (line (-1)) |>.prod (definite q 1)).IsometryEquiv
      ((splitForm p q).prod (line (-1))) := {
    toLinearEquiv := ((LinearEquiv.prodAssoc ℝ _ _ _).trans
      ((LinearEquiv.refl ℝ _).prodCongr (LinearEquiv.prodComm ℝ _ _))).trans
      (LinearEquiv.prodAssoc ℝ _ _ _).symm
    map_app' x := by
      change definite p (-1) x.1.1 + definite q 1 x.2 + line (-1) x.1.2 = _
      simp only [QuadraticMap.prod_apply]
      abel }
  negLine : (line (-1)).IsometryEquiv (-QuadraticMap.sq (R := ℝ)) := {
    toLinearEquiv := LinearEquiv.refl _ _
    map_app' x := by simp [line] }

private def negSignature (p q : ℕ) :
    (-(signatureForm p q)).IsometryEquiv (signatureForm q p) :=
  negSplit.trans (splitSignature q p).symm
where
  negSplit : (-(signatureForm p q)).IsometryEquiv (splitForm q p) := {
    toLinearEquiv := (splitSignature p q).toLinearEquiv.trans (LinearEquiv.prodComm ℝ _ _)
    map_app' x := by
      let z := (splitSignature p q) x
      change definite q (-1) z.2 + definite p 1 z.1 = -(signatureForm p q x)
      rw [← (splitSignature p q).map_app x]
      change definite q (-1) z.2 + definite p 1 z.1 = -(definite p (-1) z.1 + definite q 1 z.2)
      simp [definite, QuadraticMap.weightedSumSquares_apply, ← Finset.sum_neg_distrib, add_comm] }

private def evenIsometryEquiv {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module ℝ X] [Module ℝ Y] {Q : QuadraticForm ℝ X} {P : QuadraticForm ℝ Y}
    (e : Q.IsometryEquiv P) : CliffordAlgebra.even Q ≃ₐ[ℝ] CliffordAlgebra.even P := by
  let E := CliffordAlgebra.equivOfIsometry e
  refine ((CliffordAlgebra.even Q).equivMapOfInjective E.toAlgHom E.injective).trans
    (Subalgebra.equivOfEq _ _ ?_)
  apply Subalgebra.toSubmodule_injective
  change (CliffordAlgebra.even Q).toSubmodule.map (CliffordAlgebra.map e.toIsometry).toLinearMap =
    (CliffordAlgebra.even P).toSubmodule
  simp only [CliffordAlgebra.even_toSubmodule, CliffordAlgebra.evenOdd,
    Submodule.map_iSup, Submodule.map_pow, CliffordAlgebra.ι_range_map_map]
  have h : e.toIsometry.range = ⊤ := LinearMap.range_eq_top.mpr e.surjective
  rw [h, Submodule.map_top]

private def evenToFull (p q : ℕ) : RealEvenCl (p + 1) q ≃ₐ[ℝ] RealCl p q :=
  (evenIsometryEquiv (splitNegative p q)).trans (CliffordAlgebra.equivEven _).symm

private def evenSwap (p q : ℕ) : RealEvenCl p q ≃ₐ[ℝ] RealEvenCl q p :=
  (CliffordAlgebra.evenEquivEvenNeg (signatureForm p q)).trans (evenIsometryEquiv (negSignature p q))

private theorem table_reflection (s : ℤ) :
    realTypeTable (7 - s) = ((realTypeTable s).2, (realTypeTable s).1) := by
  have hr : 0 ≤ s % 8 := Int.emod_nonneg _ (by decide)
  have hr' : s % 8 < 8 := Int.emod_lt_of_pos _ (by decide)
  have h : (7 - s) % 8 = 7 - s % 8 := by omega
  interval_cases hs : s % 8 <;> norm_num [realTypeTable, h, hs]

private theorem plane_apply (r : ℝ × ℝ) : plane r = -(r.1 * r.1) + r.2 * r.2 := by
  simp [CliffordAlgebraQuaternion.Q_apply]

private theorem plane_square (a b : ℝ) :
    ι plane (a,b) * ι plane (a,b) = algebraMap ℝ _ (-(a*a) + b*b) := by
  rw [ι_sq_scalar, plane_apply]

private theorem plane_anticomm (a b : ℝ) :
    ι plane (a,0) * ι plane (0,b) = -(ι plane (0,b) * ι plane (a,0)) := by
  apply ι_mul_ι_comm_of_isOrtho
  simp [QuadraticMap.IsOrtho]

private def planeVolume : CliffordAlgebra plane := ι plane (1,0) * ι plane (0,1)

private theorem planeVolume_sq : planeVolume * planeVolume = 1 := by
  have h₀ : ι plane (1, 0) * ι plane (1, 0) = -1 := by simp
  have h₁ : ι plane (0, 1) * ι plane (0, 1) = 1 := by simp
  calc
    _ = ι plane (1,0) * (ι plane (0,1) * ι plane (1,0)) * ι plane (0,1) := by
      simp [planeVolume, mul_assoc]
    _ = -(ι plane (1,0) * ι plane (1,0) * (ι plane (0,1) * ι plane (0,1))) := by
      rw [show ι plane (0,1) * ι plane (1,0) = -(ι plane (1,0) * ι plane (0,1)) by
        rw [plane_anticomm 1 1, neg_neg]]
      simp only [neg_mul, mul_neg, mul_assoc]
    _ = 1 := by simp [h₀, h₁]

private theorem planeVolume_anticomm (r : ℝ × ℝ) :
    planeVolume * ι plane r = -(ι plane r * planeVolume) := by
  have h₀ : ι plane (1, 0) * ι plane (1, 0) = -1 := by simp
  have h₁ : ι plane (0, 1) * ι plane (0, 1) = 1 := by simp
  have h : ι plane (0,1) * ι plane (1,0) = -(ι plane (1,0) * ι plane (0,1)) := by
    rw [plane_anticomm 1 1, neg_neg]
  have ha : planeVolume * ι plane (1,0) = -(ι plane (1,0) * planeVolume) := by
    simp only [planeVolume, mul_assoc, h, mul_neg, ← mul_assoc (ι plane (1,0)), h₀]
  have hb : planeVolume * ι plane (0,1) = -(ι plane (0,1) * planeVolume) := by
    simp only [planeVolume, mul_assoc (ι plane (1,0)), h₁, ← mul_assoc (ι plane (0,1)), h,
      neg_mul, neg_neg]
  have hr : r = r.1 • ((1,0) : ℝ × ℝ) + r.2 • ((0,1) : ℝ × ℝ) := by ext <;> simp
  rw [← show r.1 • ((1,0) : ℝ × ℝ) + r.2 • ((0,1) : ℝ × ℝ) = r from hr.symm]
  simp only [map_add, map_smul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, ha, hb,
    smul_neg, neg_add]

section

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V)

private abbrev hLeft := CliffordAlgebra.map (QuadraticMap.Isometry.inl Q plane)
private abbrev hRight := CliffordAlgebra.map (QuadraticMap.Isometry.inr Q plane)

private theorem left_anticomm_right (x : V) (r : ℝ × ℝ) :
    hLeft Q (ι Q x) * hRight Q (ι plane r) = -(hRight Q (ι plane r) * hLeft Q (ι Q x)) := by
  simpa only [neg_mul] using CliffordAlgebra.map_mul_map_eq_neg_of_isOrtho_of_mem_evenOdd_one
    (QuadraticMap.Isometry.inl Q plane) (QuadraticMap.Isometry.inr Q plane)
    (QuadraticMap.IsOrtho.inl_inr) _ _ (ι_mem_evenOdd_one Q x) (ι_mem_evenOdd_one plane r)

private theorem volume_commutes_left (x : V) :
    Commute (hRight Q planeVolume) (hLeft Q (ι Q x)) := by
  symm
  dsimp [Commute, SemiconjBy, planeVolume]
  rw [map_mul, ← mul_assoc, left_anticomm_right, neg_mul, mul_assoc, left_anticomm_right,
    mul_neg, neg_neg, ← mul_assoc]

private def hyperbolicForward : CliffordAlgebra (Q.prod plane) →ₐ[ℝ]
    CliffordAlgebra Q ⊗[ℝ] CliffordAlgebra plane := by
  let l := (TensorProduct.mk ℝ (CliffordAlgebra Q) (CliffordAlgebra plane)).flip planeVolume
  let r := (TensorProduct.mk ℝ (CliffordAlgebra Q) (CliffordAlgebra plane)) 1
  refine lift _ ⟨(l.comp (ι Q)).coprod (r.comp (ι plane)), fun z => ?_⟩
  change (ι Q z.1 ⊗ₜ[ℝ] planeVolume + 1 ⊗ₜ[ℝ] ι plane z.2) *
      (ι Q z.1 ⊗ₜ[ℝ] planeVolume + 1 ⊗ₜ[ℝ] ι plane z.2) = algebraMap ℝ _ (Q z.1 + plane z.2)
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
    planeVolume_sq, ι_sq_scalar, planeVolume_anticomm, TensorProduct.tmul_neg, map_add]
  rw [← Algebra.TensorProduct.algebraMap_apply, ← Algebra.TensorProduct.includeRight_apply,
    AlgHom.commutes]
  abel

private theorem hyperbolicForward_ι (x : V) (r : ℝ × ℝ) :
    hyperbolicForward Q (ι (Q.prod plane) (x,r)) =
      ι Q x ⊗ₜ[ℝ] planeVolume + 1 ⊗ₜ[ℝ] ι plane r :=
  lift_ι_apply _ _ _

private theorem hyperbolicForward_right (b : CliffordAlgebra plane) :
    hyperbolicForward Q (hRight Q b) = 1 ⊗ₜ[ℝ] b := by
  change (hyperbolicForward Q).comp (hRight Q) b = Algebra.TensorProduct.includeRight b
  congr 1
  apply CliffordAlgebra.hom_ext
  apply LinearMap.ext
  intro x
  change hyperbolicForward Q (hRight Q (ι plane x)) = _
  rw [map_apply_ι]
  simp [hyperbolicForward_ι]

private def twistedLeft : CliffordAlgebra Q →ₐ[ℝ] CliffordAlgebra (Q.prod plane) := by
  let D := hRight Q planeVolume
  let f := (LinearMap.mulRight ℝ D).comp ((hLeft Q).toLinearMap.comp (ι Q))
  refine lift Q ⟨f, fun x => ?_⟩
  change (hLeft Q (ι Q x) * D) * (hLeft Q (ι Q x) * D) = _
  have hD : Commute D (hLeft Q (ι Q x)) := volume_commutes_left Q x
  rw [hD.mul_mul_mul_comm, comp_ι_sq_scalar,
    show D * D = 1 by rw [← map_mul, planeVolume_sq, map_one], mul_one]

private theorem twistedLeft_ι (x : V) :
    twistedLeft Q (ι Q x) = hLeft Q (ι Q x) * hRight Q planeVolume := lift_ι_apply _ _ _

private theorem twistedLeft_commutes_right (a : CliffordAlgebra Q) (b : CliffordAlgebra plane) :
    Commute (twistedLeft Q a) (hRight Q b) := by
  induction a using CliffordAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commutes _ _
  | add a₁ a₂ h₁ h₂ => rw [map_add]; exact h₁.add_left h₂
  | mul a₁ a₂ h₁ h₂ => rw [map_mul]; exact h₁.mul_left h₂
  | ι x =>
    induction b using CliffordAlgebra.induction with
    | algebraMap r => rw [AlgHom.commutes]; exact (Algebra.commutes _ _).symm
    | add b₁ b₂ h₁ h₂ => rw [map_add]; exact h₁.add_right h₂
    | mul b₁ b₂ h₁ h₂ => rw [map_mul]; exact h₁.mul_right h₂
    | ι r =>
      rw [twistedLeft_ι, commute_iff_eq, mul_assoc, ← map_mul, planeVolume_anticomm,
        map_neg, map_mul, mul_neg, ← mul_assoc, left_anticomm_right, neg_mul, neg_neg, mul_assoc]

private def hyperbolicBackward : CliffordAlgebra Q ⊗[ℝ] CliffordAlgebra plane →ₐ[ℝ]
    CliffordAlgebra (Q.prod plane) :=
  Algebra.TensorProduct.lift (twistedLeft Q) (hRight Q) (twistedLeft_commutes_right Q)

private theorem hyperbolicBackward_tmul (a : CliffordAlgebra Q) (b : CliffordAlgebra plane) :
    hyperbolicBackward Q (a ⊗ₜ[ℝ] b) = twistedLeft Q a * hRight Q b :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

private def hyperbolicTensor : CliffordAlgebra (Q.prod plane) ≃ₐ[ℝ]
    CliffordAlgebra Q ⊗[ℝ] CliffordAlgebra plane := by
  refine AlgEquiv.ofAlgHom (hyperbolicForward Q) (hyperbolicBackward Q) ?_ ?_
  · apply Algebra.TensorProduct.ext
    · apply CliffordAlgebra.hom_ext
      apply LinearMap.ext
      intro x
      change hyperbolicForward Q (hyperbolicBackward Q (ι Q x ⊗ₜ[ℝ] 1)) = _
      rw [hyperbolicBackward_tmul, map_one, mul_one, twistedLeft_ι, map_mul,
        hyperbolicForward_right, map_apply_ι, hyperbolicForward_ι]
      simp [Algebra.TensorProduct.tmul_mul_tmul, planeVolume_sq]
    · apply CliffordAlgebra.hom_ext
      apply LinearMap.ext
      intro x
      change hyperbolicForward Q (hyperbolicBackward Q (1 ⊗ₜ[ℝ] ι plane x)) = _
      rw [hyperbolicBackward_tmul, map_one, one_mul, hyperbolicForward_right]
      rfl
  · apply CliffordAlgebra.hom_ext
    apply LinearMap.ext
    rintro ⟨x,r⟩
    change hyperbolicBackward Q (hyperbolicForward Q (ι (Q.prod plane) (x,r))) = ι _ (x,r)
    rw [hyperbolicForward_ι, map_add, hyperbolicBackward_tmul, hyperbolicBackward_tmul,
      twistedLeft_ι, map_one, one_mul, mul_assoc, ← map_mul, planeVolume_sq, map_one, mul_one,
      map_apply_ι, map_apply_ι, ← map_add]
    simp

end

private def planeMatrixRep : CliffordAlgebra plane →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ := by
  let f : ℝ × ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    { toFun := fun r => !![0, r.2 - r.1; r.2 + r.1, 0]
      map_add' := by intro a b; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
      map_smul' := by intro c r; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring }
  refine CliffordAlgebra.lift _ ⟨f, fun r => ?_⟩
  change !![0, r.2 - r.1; r.2 + r.1, 0] * !![0, r.2 - r.1; r.2 + r.1, 0] = _
  rw [Matrix.mul_fin_two, plane_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_matrix_apply] <;> ring

private theorem planeMatrixRep_ι (r : ℝ × ℝ) :
    planeMatrixRep (ι plane r) = !![0, r.2 - r.1; r.2 + r.1, 0] :=
  CliffordAlgebra.lift_ι_apply _ _ _

private theorem planeMatrixRep_surjective : Function.Surjective planeMatrixRep := by
  intro A
  let x := ι plane (-1/2,1/2)
  let y := ι plane (1/2,1/2)
  have hx : planeMatrixRep x = !![0, 1; 0, 0] := by
    simp [x, planeMatrixRep_ι]
    norm_num
  have hy : planeMatrixRep y = !![0, 0; 1, 0] := by
    simp [y, planeMatrixRep_ι]
    norm_num
  refine ⟨A 0 0 • (x*y) + A 0 1 • x + A 1 0 • y + A 1 1 • (y*x), ?_⟩
  simp only [map_add, map_smul, map_mul, hx, hy, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private def planeMatrix : CliffordAlgebra plane ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ := by
  have hdim : Module.finrank ℝ (CliffordAlgebra plane) = 4 := by
    rw [(CliffordAlgebraQuaternion.equiv (c₁ := (-1 : ℝ)) (c₂ := 1)).toLinearEquiv.finrank_eq]
    simpa using Module.finrank_eq_card_basis (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 1)
  letI : Module.Finite ℝ (CliffordAlgebra plane) := Module.finite_of_finrank_pos (by omega)
  refine .ofBijective planeMatrixRep ⟨?_, planeMatrixRep_surjective⟩
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := planeMatrixRep.toLinearMap) ?_).2
  · exact planeMatrixRep_surjective
  simp [hdim, Module.finrank_matrix]

private def hyperbolicMatrix {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : QuadraticForm ℝ V) : CliffordAlgebra (Q.prod plane) ≃ₐ[ℝ]
      Matrix (Fin 2) (Fin 2) (CliffordAlgebra Q) :=
  (hyperbolicTensor Q).trans <| (Algebra.TensorProduct.congr (AlgEquiv.refl : CliffordAlgebra Q ≃ₐ[ℝ] CliffordAlgebra Q) planeMatrix).trans
    (matrixEquivTensor _ _ _).symm

section Corner

variable {A : Type*} [Ring A]

variable {D : Type*} [DivisionRing D] {n : ℕ}

private def cornerEnd {P : Module.End D (Fin n → D)} (hP : IsIdempotentElem P) :
    hP.Corner ≃+* Module.End D (LinearMap.range P) := by
  let U := LinearMap.range P
  let proj : (Fin n → D) →ₗ[D] U := P.rangeRestrict
  let incl : U →ₗ[D] (Fin n → D) := U.subtype
  have hi : ∀ v : U, proj (incl v) = v := by
    intro v
    exact Subtype.ext ((LinearMap.IsIdempotentElem.mem_range_iff hP).mp v.2)
  have hfixL (f : hP.Corner) : P * f.val = f.val :=
    ((Subsemigroup.mem_corner_iff hP).mp f.2).1
  have hfixR (f : hP.Corner) : f.val * P = f.val :=
    ((Subsemigroup.mem_corner_iff hP).mp f.2).2
  have himage (f : hP.Corner) (v : Fin n → D) : f.val v ∈ U := by
    refine (LinearMap.IsIdempotentElem.mem_range_iff hP).2 ?_
    exact LinearMap.congr_fun (hfixL f) v
  let restrict (f : hP.Corner) : Module.End D U :=
    (f.val.comp incl).codRestrict U fun v => himage f (incl v)
  let extend (g : Module.End D U) : Module.End D (Fin n → D) := incl.comp (g.comp proj)
  have hext (g : Module.End D U) : P * extend g * P = extend g := by
    apply LinearMap.ext
    intro v
    change P (incl (g (proj (P v)))) = incl (g (proj v))
    have hp : proj (P v) = proj v := by
      apply Subtype.ext
      exact LinearMap.congr_fun hP.eq v
    rw [hp]
    exact (LinearMap.IsIdempotentElem.mem_range_iff hP).mp (g (proj v)).2
  refine
    { toFun := restrict
      invFun := fun g => ⟨extend g, extend g, hext g⟩
      left_inv := ?_
      right_inv := ?_
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  · intro f
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    exact LinearMap.congr_fun (hfixR f) v
  · intro g
    apply LinearMap.ext
    intro v
    change g (proj (incl v)) = g v
    rw [hi]

-- The image and kernel of the first matrix-unit projection have equal dimension.
private theorem half_rank (n : ℕ)
    (f : Matrix (Fin 2) (Fin 2) A →+* Module.End D (Fin n → D)) :
    2 * Module.finrank D (LinearMap.range (f (Matrix.single 0 0 1))) = n := by
  let E : Matrix (Fin 2) (Fin 2) A := Matrix.single 0 0 1
  let F : Matrix (Fin 2) (Fin 2) A := Matrix.single 1 1 1
  let X : Matrix (Fin 2) (Fin 2) A := Matrix.single 0 1 1
  let Y : Matrix (Fin 2) (Fin 2) A := Matrix.single 1 0 1
  let P := f E
  let T := f F
  have hEF : E + F = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E, F]
  have hE : E * E = E := by simp [E, Matrix.single_mul_single_same]
  have hX : X * Y = E := by simp [X, Y, E, Matrix.single_mul_single_same]
  have hY : Y * X = F := by simp [X, Y, F, Matrix.single_mul_single_same]
  have hEY : F * Y = Y := by simp [F, Y, Matrix.single_mul_single_same]
  have hEX : E * X = X := by simp [E, X, Matrix.single_mul_single_same]
  have hP : IsIdempotentElem P := by rw [isIdempotentElem_iff, ← map_mul, hE]
  have hPT : T = 1 - P := by
    have h : P + T = 1 := by rw [← map_add, hEF, map_one]
    exact eq_sub_of_add_eq (add_comm P T ▸ h)
  let toT : LinearMap.range P →ₗ[D] LinearMap.range T :=
    ((f Y).comp P.range.subtype).codRestrict _ (fun v =>
      ⟨f Y v, LinearMap.congr_fun (by rw [← map_mul, hEY] : T * f Y = f Y) v⟩)
  let toP : LinearMap.range T →ₗ[D] LinearMap.range P :=
    ((f X).comp T.range.subtype).codRestrict _ (fun v =>
      ⟨f X v, LinearMap.congr_fun (by rw [← map_mul, hEX] : P * f X = f X) v⟩)
  have hT : IsIdempotentElem T := by rw [hPT]; exact hP.one_sub
  let e : LinearMap.range P ≃ₗ[D] LinearMap.range T :=
    LinearEquiv.ofLinearMap toT toP
      (LinearMap.ext fun v => Subtype.ext <|
        (LinearMap.congr_fun (by rw [← map_mul, hY] : f Y * f X = T) v).trans
          ((LinearMap.IsIdempotentElem.mem_range_iff hT).mp v.2))
      (LinearMap.ext fun v => Subtype.ext <|
        (LinearMap.congr_fun (by rw [← map_mul, hX] : f X * f Y = P) v).trans
          ((LinearMap.IsIdempotentElem.mem_range_iff hP).mp v.2))
  have hdim := LinearMap.finrank_range_add_finrank_ker P
  have hker : LinearMap.ker P = LinearMap.range T := by
    rw [hPT]
    exact LinearMap.IsIdempotentElem.ker_eq_range hP
  rw [hker, ← e.finrank_eq] at hdim
  simpa [P, two_mul, Module.finrank_pi] using hdim

end Corner

section Models

variable {A D : Type*} [Ring A] [Algebra ℝ A] [DivisionRing D] [Algebra ℝ D]

private abbrev Mat (k : ℕ) (B : Type*) := Matrix (Fin k) (Fin k) B

private def matrixProduct (k : ℕ) (B C : Type*) [Ring B] [Ring C]
    [Algebra ℝ B] [Algebra ℝ C] : Mat k (B × C) ≃ₐ[ℝ] Mat k B × Mat k C where
  toFun M := (fun i j => (M i j).1, fun i j => (M i j).2)
  invFun M := fun i j => (M.1 i j, M.2 i j)
  left_inv M := rfl
  right_inv M := rfl
  map_add' M N := rfl
  map_mul' M N := by
    apply Prod.ext
    · rw [Prod.fst_mul]
      apply Matrix.ext
      intro i j
      change ((M * N) i j).1 = ((Matrix.of (fun i j => (M i j).1) * Matrix.of (fun i j => (N i j).1)) i j)
      simp only [Matrix.mul_apply, Prod.fst_sum, Prod.fst_mul, Matrix.of_apply]
    · rw [Prod.snd_mul]
      apply Matrix.ext
      intro i j
      change ((M * N) i j).2 = ((Matrix.of (fun i j => (M i j).2) * Matrix.of (fun i j => (N i j).2)) i j)
      simp only [Matrix.mul_apply, Prod.snd_sum, Prod.snd_mul, Matrix.of_apply]
  commutes' r := by
    apply Prod.ext <;> apply Matrix.ext <;> intro i j <;> by_cases h : i = j <;>
      simp [Matrix.algebraMap_matrix_apply, h]

private def matrixMatrix (k : ℕ) (B : Type*) [Ring B] [Algebra ℝ B] :
    Mat 2 (Mat k B) ≃ₐ[ℝ] Mat (2*k) B :=
  (Matrix.compAlgEquiv (Fin 2) (Fin k) B ℝ).trans (Matrix.reindexAlgEquiv ℝ _ finProdFinEquiv)

private def matEnd (n : ℕ) (D : Type*) [Ring D] [Algebra ℝ D] :
    Mat n D ≃ₐ[ℝ] Module.End Dᵐᵒᵖ (Fin n → Dᵐᵒᵖ) :=
  (AlgEquiv.opOp ℝ _).trans <| AlgEquiv.op ((AlgEquiv.mopMatrix (α := D)).symm) |>.trans
    (AlgEquiv.op (matrixAlgEquivEndVecMulOpposite ℝ (A := Dᵐᵒᵖ))) |>.trans
    (AlgEquiv.opOp ℝ _).symm

private theorem retract_model {n : ℕ} {B : Type*} [Ring B] [Algebra ℝ B]
    (g : B →ₐ[ℝ] Mat n D) (e : Mat 2 A ≃ₐ[ℝ] B) :
    ∃ (k : ℕ), 2*k = n ∧ ∃ (q : A →ₐ[ℝ] Mat k D),
      (∀ a, q a = 0 ↔ g (e (Matrix.single 0 0 a)) = 0) ∧
      (Function.Surjective g → Function.Surjective q) := by
  let h := (matEnd n D).toAlgHom.comp g
  let f := (h.comp e.toAlgHom).toRingHom
  let E : Mat 2 A := Matrix.single 0 0 1
  let P := f E
  have hP : IsIdempotentElem P := by
    rw [isIdempotentElem_iff, ← map_mul, show E * E = E by simp [E, Matrix.single_mul_single_same]]
  let k := Module.finrank Dᵐᵒᵖ (LinearMap.range P)
  let U := LinearMap.range P
  let restrict := cornerEnd hP
  let toMat := ((Module.finBasis Dᵐᵒᵖ U).equivFun.conjAlgEquiv ℝ).trans (matEnd k D).symm
  let toCorner (a : A) : hP.Corner :=
    ⟨f (Matrix.single 0 0 a), f (Matrix.single 0 0 a), by
      change f E * f (Matrix.single 0 0 a) * f E = f (Matrix.single 0 0 a)
      rw [← map_mul, ← map_mul]
      simp [E, Matrix.single_mul_single_same]⟩
  let c : A →+* hP.Corner :=
    { toFun := toCorner
      map_one' := Subtype.ext rfl
      map_zero' := Subtype.ext (by change f (Matrix.single 0 0 (0 : A)) = 0; simp)
      map_mul' := fun a b => Subtype.ext (by
        change f (Matrix.single 0 0 (a*b)) = f (Matrix.single 0 0 a) * f (Matrix.single 0 0 b)
        rw [← map_mul, Matrix.single_mul_single_same])
      map_add' := fun a b => Subtype.ext (by
        change f (Matrix.single 0 0 (a+b)) = f (Matrix.single 0 0 a) + f (Matrix.single 0 0 b)
        rw [Matrix.single_add, map_add]) }
  let q : A →ₐ[ℝ] Mat k D :=
    { toRingHom := toMat.toRingHom.comp (restrict.toRingHom.comp c)
      commutes' := by
        intro r
        change toMat (restrict (toCorner (algebraMap ℝ A r))) = _
        rw [← toMat.commutes]
        congr 1
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        have hsc : Matrix.single 0 0 (algebraMap ℝ A r) = algebraMap ℝ (Mat 2 A) r * E := by
          ext i j
          fin_cases i <;> fin_cases j <;> simp [E, Matrix.mul_apply,
            Matrix.algebraMap_matrix_apply]
        change f (Matrix.single 0 0 (algebraMap ℝ A r)) v.val = r • v.val
        rw [hsc, map_mul, Module.End.mul_apply]
        have hf : f (algebraMap ℝ (Mat 2 A) r) = algebraMap ℝ _ r :=
          AlgHom.commutes (h.comp e.toAlgHom) r
        rw [hf, Module.algebraMap_end_eq_smul_id, LinearMap.smul_apply, LinearMap.id_apply,
          show f E v.val = v.val from (LinearMap.IsIdempotentElem.mem_range_iff hP).mp v.2] }
  refine ⟨k, half_rank n f, q, ?_, ?_⟩
  · intro a
    change toMat (restrict (toCorner a)) = 0 ↔ g (e (Matrix.single 0 0 a)) = 0
    rw [← map_zero toMat, toMat.injective.eq_iff, ← map_zero restrict, restrict.injective.eq_iff]
    erw [Subtype.ext_iff]
    change matEnd n D (g (e (Matrix.single 0 0 a))) = 0 ↔ _
    rw [← map_zero (matEnd n D), (matEnd n D).injective.eq_iff]
  intro hg y
  let cornerY := restrict.symm (toMat.symm y)
  obtain ⟨b, hb⟩ : ∃ b, f b = cornerY.val :=
    (matEnd n D).surjective.comp (hg.comp e.surjective) cornerY.val
  refine ⟨b 0 0, ?_⟩
  have he : E * b * E = Matrix.single 0 0 (b 0 0) := by
    simp only [E, Matrix.single_mul_mul_single, one_mul, mul_one]
  have hcy : toCorner (b 0 0) = cornerY := by
    apply Subtype.ext
    change f (Matrix.single 0 0 (b 0 0)) = cornerY.val
    rw [← he, map_mul, map_mul, hb]
    obtain ⟨h₁,h₂⟩ := (Subsemigroup.mem_corner_iff hP).mp cornerY.2
    exact congrArg (· * P) h₁ |>.trans h₂
  change toMat (restrict (toCorner (b 0 0))) = y
  rw [hcy]
  simp [cornerY]

end Models

private theorem matrix_type_equiv {A B : Type*} [Ring A] [Ring B] [Algebra ℝ A] [Algebra ℝ B]
    (e : A ≃ₐ[ℝ] B) (t : RealAlgebraType) : HasRealAlgebraType A t ↔ HasRealAlgebraType B t := by
  cases t <;> constructor <;> rintro ⟨k, hk, ⟨f⟩⟩ <;>
    first | exact ⟨k, hk, ⟨e.symm.trans f⟩⟩ | exact ⟨k, hk, ⟨e.trans f⟩⟩

private theorem model_stable {A D : Type*} [Ring A] [Algebra ℝ A] [DivisionRing D]
    [Algebra ℝ D] :
    (∃ n, 0 < n ∧ Nonempty (Mat 2 A ≃ₐ[ℝ] Mat n D)) ↔
      (∃ n, 0 < n ∧ Nonempty (A ≃ₐ[ℝ] Mat n D)) := by
  constructor
  · rintro ⟨n, hn, ⟨e⟩⟩
    obtain ⟨k, hk, q, hzero, hsurj⟩ := retract_model (AlgHom.id ℝ (Mat n D)) e
    refine ⟨k, by omega, ⟨AlgEquiv.ofBijective q ⟨?_, hsurj (fun a => ⟨a, rfl⟩)⟩⟩⟩
    apply (injective_iff_map_eq_zero q).2
    intro a ha
    have he : e (Matrix.single 0 0 a) = 0 := (hzero a).1 ha
    have hs : Matrix.single (0 : Fin 2) (0 : Fin 2) a = 0 := e.injective (he.trans e.map_zero.symm)
    simpa using congrArg (fun (M : Mat 2 A) => M 0 0) hs
  · rintro ⟨n, hn, ⟨e⟩⟩
    exact ⟨2*n, by omega, ⟨e.mapMatrix.trans (matrixMatrix n D)⟩⟩

private theorem split_model_stable {A D : Type*} [Ring A] [Algebra ℝ A] [DivisionRing D]
    [Algebra ℝ D] :
    (∃ n, 0 < n ∧ Nonempty (Mat 2 A ≃ₐ[ℝ] (Mat n D × Mat n D))) ↔
      (∃ n, 0 < n ∧ Nonempty (A ≃ₐ[ℝ] (Mat n D × Mat n D))) := by
  constructor
  · rintro ⟨n, hn, ⟨e⟩⟩
    obtain ⟨k, hk, q₁, hz₁, hs₁⟩ := retract_model (AlgHom.fst ℝ (Mat n D) (Mat n D)) e
    obtain ⟨l, hl, q₂, hz₂, hs₂⟩ := retract_model (AlgHom.snd ℝ (Mat n D) (Mat n D)) e
    have hkl : l = k := by omega
    subst l
    let q := q₁.prod q₂
    refine ⟨k, by omega, ⟨AlgEquiv.ofBijective q ⟨?_, ?_⟩⟩⟩
    · apply (injective_iff_map_eq_zero q).2
      intro a ha
      have he : e (Matrix.single 0 0 a) = 0 := Prod.ext ((hz₁ a).1 (congrArg Prod.fst ha))
        ((hz₂ a).1 (congrArg Prod.snd ha))
      have hs : Matrix.single (0 : Fin 2) (0 : Fin 2) a = 0 := e.injective (he.trans e.map_zero.symm)
      simpa using congrArg (fun (M : Mat 2 A) => M 0 0) hs
    · rintro ⟨x, y⟩
      obtain ⟨a, ha⟩ := hs₁ (fun m => ⟨(m, 0), rfl⟩) x
      obtain ⟨b, hb⟩ := hs₂ (fun m => ⟨(0, m), rfl⟩) y
      let E : Mat 2 A := Matrix.single 0 0 1
      let d := e.symm (1, 0) 0 0
      have hd : e (Matrix.single 0 0 d) = e E * (1, 0) * e E := by
        have hd' : E * e.symm (1,0) * E = Matrix.single 0 0 d := by
          simp only [E, d, Matrix.single_mul_mul_single, one_mul, mul_one]
        rw [← hd', map_mul, map_mul, AlgEquiv.apply_symm_apply]
      have h₁ : q₁ (1-d) = 0 := (hz₁ _).2 <| by
        have hsub : Matrix.single (0 : Fin 2) (0 : Fin 2) (1 - d) =
            E - Matrix.single 0 0 d :=
          map_sub (Matrix.singleLinearMap ℝ (0 : Fin 2) (0 : Fin 2)) 1 d
        rw [hsub, map_sub, hd]
        change (e E).1 - ((e E).1 * 1 * (e E).1) = 0
        simp only [mul_one, sub_eq_zero]
        have hEe : e E * e E = e E := by
          rw [← map_mul, show E * E = E by simp [E, Matrix.single_mul_single_same]]
        exact (congrArg Prod.fst hEe).symm
      have h₂ : q₂ d = 0 := (hz₂ _).2 <| by
        rw [hd]
        change (e E).2 * 0 * (e E).2 = 0
        simp
      refine ⟨d*a + (1-d)*b, Prod.ext ?_ ?_⟩
      · have hd₁ : q₁ d = 1 := by
          rw [map_sub, map_one, sub_eq_zero] at h₁
          exact h₁.symm
        change q₁ (d*a + (1-d)*b) = x
        simp only [map_add, map_mul, hd₁, ha, h₁, zero_mul, add_zero, one_mul]
      · change q₂ (d*a + (1-d)*b) = y
        simp only [map_add, map_mul, map_sub, map_one, h₂, hb, zero_mul, zero_add, sub_zero, one_mul]
  · rintro ⟨n, hn, ⟨e⟩⟩
    exact ⟨2*n, by omega, ⟨e.mapMatrix.trans <| (matrixProduct 2 _ _).trans <|
      AlgEquiv.prodCongr (matrixMatrix n D) (matrixMatrix n D)⟩⟩

private theorem matrix_type_stable {A : Type*} [Ring A] [Algebra ℝ A] (t : RealAlgebraType) :
    HasRealAlgebraType (Mat 2 A) t ↔ HasRealAlgebraType A t := by
  cases t <;> first | exact model_stable | exact split_model_stable

private theorem full_add_plane (p q : ℕ) (t : RealAlgebraType) :
    HasRealAlgebraType (RealCl (p + 1) (q + 1)) t ↔ HasRealAlgebraType (RealCl p q) t :=
  (matrix_type_equiv
    ((CliffordAlgebra.equivOfIsometry (splitHyperbolic p q)).trans (hyperbolicMatrix _)) t).trans
    (matrix_type_stable t)

private theorem even_add_plane (p q : ℕ) (h : 0 < p + q) (t : RealAlgebraType) :
    HasRealAlgebraType (RealEvenCl (p + 1) (q + 1)) t ↔ HasRealAlgebraType (RealEvenCl p q) t := by
  cases p with
  | succ p =>
    exact (matrix_type_equiv (evenToFull (p+1) (q+1)) t).trans <|
      (full_add_plane p q t).trans (matrix_type_equiv (evenToFull p q) t).symm
  | zero =>
    have hq : 0 < q := by omega
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
    exact (matrix_type_equiv (evenSwap 1 (q+2)) t).trans <|
      (matrix_type_equiv (evenToFull (q+1) 1) t).trans <|
      (full_add_plane q 0 t).trans <|
      (matrix_type_equiv (evenToFull q 0) t).symm.trans <|
      (matrix_type_equiv (evenSwap 0 (q+1)) t).symm

private theorem add_planes (p q d : ℕ) (h : 0 < p + q)
    (t : RealAlgebraType × RealAlgebraType) :
    HasRealGradedType (p + d) (q + d) t ↔ HasRealGradedType p q t := by
  induction d with
  | zero => simp
  | succ d ih =>
    exact (and_congr (even_add_plane (p+d) (q+d) (by omega) t.1)
      (full_add_plane (p+d) (q+d) t.2)).trans ih

attribute [local instance 100] LieRing.ofAssociativeRing

theorem solution :
    (∀ p q k : ℕ, 0 < p + q → p ≤ 8 * k → q ≤ 8 * k →
      0 < (8 * k - q) + (8 * k - p) →
      ∀ t, HasRealGradedType p q t ↔ HasRealGradedType (8 * k - q) (8 * k - p) t) ∧
    (∀ s : ℤ, realTypeTable (7 - s) = ((realTypeTable s).2, (realTypeTable s).1)) := by
  refine ⟨?_, table_reflection⟩
  intro p q k h hp hq h' t
  by_cases hsum : p + q ≤ 8 * k
  · have h₁ : p + (8*k - (p+q)) = 8*k - q := by omega
    have h₂ : q + (8*k - (p+q)) = 8*k - p := by omega
    simpa only [h₁, h₂] using (add_planes p q (8*k - (p+q)) h t).symm
  · have h₁ : (8*k - q) + ((p+q) - 8*k) = p := by omega
    have h₂ : (8*k - p) + ((p+q) - 8*k) = q := by omega
    simpa only [h₁, h₂] using add_planes (8*k - q) (8*k - p) ((p+q) - 8*k) h' t
