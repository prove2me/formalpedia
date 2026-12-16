-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P51.productSSAEquality
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-16T22:20:00.903488+00:00
-- url     : https://prove2.me/submissions/4f2b4128-8f68-42ef-9745-e5f5903c8310

import Definitions.hex_ff.hex_41.Def_QAlgorithms_Papers_Independent_Intakethird100_P51
import Theorems.hex_99.hex_fe.Thm_QAlgorithms_Papers_Independent_Intakethird100_P51_strongSubadditivity
import Theorems.hex_90.hex_a3.Thm_QAlgorithms_Papers_Independent_Next46_P23_entropy_properties
noncomputable section
open Matrix QAlgorithms
open scoped Matrix ComplexOrder ComplexConjugate Matrix.Norms.L2Operator MatrixOrder Kronecker
open QAlgorithms.Papers.Independent.Intakethird100.P51
open QAlgorithms.Papers.Independent.Information100.P63 (Mat)
open QAlgorithms.Papers.Independent.Information100.P56 (entropy holevo IsLaw)
open QAlgorithms.Papers.Independent.Information100.P27 (average shannon)
open QAlgorithms.Papers.Independent.Dependency50.P21 (relativeEntropy marginalAB channelAdjoint IsSupported)
open QAlgorithms.Papers.Independent.Dependency50.P35 (marginalAC)
open QAlgorithms.Papers.Independent.Gap48.P19 (shannonNats)
open QAlgorithms.Papers.Independent.Gap48.P33 (measurementInformation)
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false

private def renameReg {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) : Mat A →⋆ₐ[ℂ] Mat B where
  __ := (Matrix.reindexAlgEquiv ℂ ℂ e).toAlgHom
  map_star' _X := rfl

variable {A B K W : Type} [Fintype A] [Fintype B] [Fintype K] [Fintype W]
    [DecidableEq A] [DecidableEq B] [DecidableEq K] [DecidableEq W]
private def red (e : W ≃ A × K) (X : Mat W) : Mat A :=
  fun i j => ∑ k, X (e.symm (i,k)) (e.symm (j,k))

private lemma red_pd [Nonempty K] (e : W ≃ A × K) {X : Mat W} (h : X.PosDef) :
    (red e X).PosDef := by
  have eq : red e X = ∑ k : K, X.submatrix (fun i => e.symm (i,k))
      (fun i => e.symm (i,k)) := by
    ext i j; simp [red, Matrix.sum_apply]
  rw [eq]
  exact posDef_sum Finset.univ_nonempty fun k _ =>
    h.submatrix fun i j hij => congrArg Prod.fst (e.symm.injective hij)

private lemma red_trace (e : W ≃ A × K) (X : Mat W) : (red e X).trace = X.trace := by
  rw [Matrix.trace, Matrix.trace, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  rfl

private lemma red_fd [Nonempty K] (e : W ≃ A × K) {X : Mat W} (h : FaithfulDensity X) :
    FaithfulDensity (red e X) := ⟨red_pd e h.1,(red_trace _ _).trans h.2⟩

private lemma reg_fd (e : W ≃ A) {X : Mat A} (h : FaithfulDensity X) :
    FaithfulDensity (X.submatrix e e) :=
  ⟨h.1.submatrix e.injective, (e.sum_comp (fun i => X i i)).trans h.2⟩

private lemma reg_ent (e : W ≃ A) {X : Mat A} (hx : X.IsHermitian) :
    entropy (X.submatrix e e) = entropy X := by
  have hc : Continuous (renameReg e.symm) :=
    (renameReg e.symm).toAlgHom.toLinearMap.continuous_of_finiteDimensional
  have eq := StarAlgHomClass.map_cfc (renameReg e.symm) (fun x : ℝ => x * Real.log x) X
    (Set.Finite.continuousOn X.finite_real_spectrum _) hc hx (hx.submatrix e)
  have tr (Y : Mat A) : (renameReg e.symm Y).trace = Y.trace := e.sum_comp (fun i => Y i i)
  change entropy (renameReg e.symm X) = _
  let f := fun x : ℝ => x * Real.log x
  have e' : renameReg e.symm (cfc f X) = cfc f (renameReg e.symm X) := eq
  exact congrArg (fun Y : Mat W => -Y.trace.re) e'.symm |>.trans
    (congrArg (fun z : ℂ => -z.re) (tr (cfc f X)))
private lemma prod_fd {X : Mat A} {Y : Mat B} (h : FaithfulDensity X) (k : FaithfulDensity Y) :
    FaithfulDensity (X ⊗ₖ Y) :=
  ⟨h.1.kronecker k.1, by rw [trace_kronecker,h.2,k.2,one_mul]⟩

private lemma ent_prod [Nonempty A] [Nonempty B] {X : Mat A} {Y : Mat B}
    (h : FaithfulDensity X) (k : FaithfulDensity Y) :
    entropy (X ⊗ₖ Y) = entropy X + entropy Y := by
  have l : traceLeft (X ⊗ₖ Y) = Y := by
    ext i j
    change ∑ a, X a a * Y i j = _
    rw [← Finset.sum_mul, show ∑ a, X a a = 1 from h.2, one_mul]
  have r : traceRight (X ⊗ₖ Y) = X := by
    ext i j
    change ∑ b, X i j * Y b b = _
    rw [← Finset.mul_sum, show ∑ b, Y b b = 1 from k.2, mul_one]
  have d := prod_fd h k
  have m := ((QAlgorithms.Papers.Independent.Next46.P23.entropy_properties (I := A)).2.2.2.2
    A B (X ⊗ₖ Y) ⟨d.1.posSemidef,d.2⟩).2
  rw [l,r] at m
  exact m.mpr rfl

private lemma gapL [Nonempty A] [Nonempty B] [Nonempty K]
    {X : Mat A} {Y : Mat (B × K)} (h : FaithfulDensity X) (k : FaithfulDensity Y) :
    ssaGap (X ⊗ₖ Y) = 0 := by
  have l : traceLeft (X ⊗ₖ Y) = Y := by
    ext i j
    change ∑ a, X a a * Y i j = _
    rw [← Finset.sum_mul, show ∑ a, X a a = 1 from h.2, one_mul]
  have r : marginalAB (X ⊗ₖ Y) = X ⊗ₖ traceRight Y := by
    ext ⟨a,b⟩ ⟨i,j⟩
    simp [marginalAB, traceRight, Finset.mul_sum]
  have p : FaithfulDensity (traceRight Y) := red_fd (Equiv.refl _) k
  rw [ssaGap, l, r, ent_prod h p, ent_prod h k]; ring

private lemma gapR [Nonempty A] [Nonempty B] [Nonempty K]
    {X : Mat (A × B)} {Y : Mat K} (h : FaithfulDensity X) (k : FaithfulDensity Y) :
    ssaGap (liftAB X * liftBC (Matrix.kronecker (1 : Mat B) Y)) = 0 := by
  let e := (Equiv.prodAssoc A B K).symm
  let Z := (X ⊗ₖ Y).submatrix e e
  have eq : liftAB X * liftBC (Matrix.kronecker (1 : Mat B) Y) = Z := by
    ext ⟨a,b,c⟩ ⟨i,j,k⟩
    simp [Z,e,Matrix.mul_apply,liftAB,liftBC,Matrix.kronecker,Matrix.one_apply,
      Fintype.sum_prod_type, ite_mul]
  have ab : marginalAB Z = X := by
    ext i j
    change ∑ c, X i j * Y c c = _
    rw [← Finset.mul_sum, show ∑ c, Y c c = 1 from k.2, mul_one]
  have bc : traceLeft Z = traceLeft X ⊗ₖ Y := by
    ext ⟨b,c⟩ ⟨j,t⟩
    simp [Z, e, traceLeft, Finset.sum_mul]
  have m : traceRight (traceLeft X ⊗ₖ Y) = traceLeft X := by
    ext i j
    change ∑ c, traceLeft X i j * Y c c = _
    rw [← Finset.mul_sum, show ∑ c, Y c c = 1 from k.2, mul_one]
  have p : FaithfulDensity (traceLeft X) := red_fd (Equiv.prodComm _ _) h
  rw [eq, ssaGap, ab, bc, m, ent_prod p k, show entropy Z = _ from reg_ent e (prod_fd h k).1.1,
    ent_prod h k]; ring

theorem solution {A B C D : Type}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D] :
    (∀ rho : Mat (A × (B × C)), FaithfulDensity rho →
      (rho = Matrix.kronecker (traceRight (marginalAB rho)) (traceLeft rho) ∨
       rho = liftAB (marginalAB rho) * liftBC (Matrix.kronecker (1 : Mat B)
         (traceLeft (traceLeft rho)))) → ssaGap rho = 0 ∧ SSAlogCondition rho) ∧
    (∀ X : Mat (A × B), ∀ Y : Mat (D × C), FaithfulDensity X → FaithfulDensity Y →
      ssaGap (splitProduct X Y) = 0 ∧ SSAlogCondition (splitProduct X Y)) := by
  constructor
  · intro rho h hp
    suffices g : ssaGap rho = 0 from ⟨g,(strongSubadditivity rho h).2.mp g⟩
    have u : FaithfulDensity (marginalAB rho) := red_fd (Equiv.prodAssoc A B C).symm h
    have v : FaithfulDensity (traceLeft rho) := red_fd (Equiv.prodComm _ _) h
    rcases hp with e|e
    · rw [e]
      exact gapL (red_fd (Equiv.refl _) u) v
    rw [e]
    exact gapR u (red_fd (Equiv.prodComm B C) v)
  intro X Y h k
  let e : A × (B × D) × C ≃ (A × B) × (D × C) :=
    ⟨fun p => ((p.1,p.2.1.1), p.2.1.2,p.2.2),
      fun p => (p.1.1,(p.1.2,p.2.1),p.2.2),fun _ => rfl,fun _ => rfl⟩
  let f := (Equiv.prodAssoc A B D).symm
  let g := Equiv.prodAssoc B D C
  have d : FaithfulDensity (splitProduct X Y) := reg_fd e (prod_fd h k)
  suffices z : ssaGap (splitProduct X Y) = 0 from ⟨z,(strongSubadditivity _ d).2.mp z⟩
  have p : FaithfulDensity (traceLeft X) := red_fd (Equiv.prodComm _ _) h
  have q : FaithfulDensity (traceRight Y) := red_fd (Equiv.refl _) k
  have ab : marginalAB (splitProduct X Y) = (X ⊗ₖ traceRight Y).submatrix f f := by
    ext i j
    simp [marginalAB, splitProduct, f, traceRight, Finset.mul_sum]
  have bc : traceLeft (splitProduct X Y) = (traceLeft X ⊗ₖ Y).submatrix g g := by
    ext i j
    simp [traceLeft, splitProduct, g, Finset.sum_mul]
  have m : traceRight (traceLeft (splitProduct X Y)) = traceLeft X ⊗ₖ traceRight Y := by
    ext i j
    simp [traceLeft, traceRight, splitProduct, Finset.mul_sum, Finset.sum_mul]
  have z : entropy (splitProduct X Y) = entropy (X ⊗ₖ Y) := reg_ent e (prod_fd h k).1.1
  rw [ssaGap, m, ab, bc, z, reg_ent f (prod_fd h q).1.1, reg_ent g (prod_fd p k).1.1,
    ent_prod h q, ent_prod p k, ent_prod h k, ent_prod p q]
  ring

end
