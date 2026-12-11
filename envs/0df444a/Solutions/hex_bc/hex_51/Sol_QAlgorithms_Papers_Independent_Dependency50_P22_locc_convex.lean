-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Dependency50.P22.locc_convex
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T14:56:54.724404+00:00
-- url     : https://prove2.me/submissions/910970bc-931c-4602-9d89-56c7dc53760b

import Definitions.hex_89.hex_77.Def_QAlgorithms_Papers_Independent_Dependency50_P22
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

noncomputable section

open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Filter
open QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P22
open QAlgorithms.Papers.Independent.Information100.P27 (Config)

set_option maxHeartbeats 1000000

private abbrev Mat (I : Type*) := Matrix I I ℂ

private def traceRe {I : Type*} [Fintype I] : Mat I →L[ℝ] ℝ :=
  Complex.reCLM.comp (Matrix.traceLinearMap I ℝ ℂ).toContinuousLinearMap

private lemma traceRe_apply {I : Type*} [Fintype I] (X : Mat I) :
    traceRe X = X.trace.re := rfl

private lemma opNorm_le_traceRe {I : Type*} [Fintype I] [DecidableEq I]
    {X : Mat I} (h : X.PosSemidef) : ‖X‖ ≤ traceRe X := by
  cases isEmpty_or_nonempty I with
  | inl hI =>
    have : X = 0 := Subsingleton.elim _ _
    simp [this, traceRe_apply]
  | inr hI =>
    obtain ⟨v, hv, eq⟩ := (IsometricContinuousFunctionalCalculus.isGreatest_norm_spectrum (𝕜 := ℝ) X h.isHermitian).1
    rw [h.isHermitian.spectrum_real_eq_range_eigenvalues] at hv
    obtain ⟨i, rfl⟩ := hv
    rw [← eq]
    change ‖h.isHermitian.eigenvalues i‖ ≤ traceRe X
    rw [Real.norm_of_nonneg (h.eigenvalues_nonneg i), traceRe_apply]
    have ht : X.trace.re = ∑ j, h.isHermitian.eigenvalues j := by
      have ht := congrArg Complex.re h.isHermitian.trace_eq_sum_eigenvalues
      simp only [Complex.re_sum] at ht
      exact ht
    rw [ht]
    exact Finset.single_le_sum (fun j _ => h.eigenvalues_nonneg j) (Finset.mem_univ i)

private lemma traceRe_le_card_mul_norm {I : Type*} [Fintype I] [DecidableEq I]
    {X : Mat I} (h : X.PosSemidef) : traceRe X ≤ (Fintype.card I : ℝ) * ‖X‖ := by
  rw [traceRe_apply, h.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
  calc
    _ ≤ ∑ _ : I, ‖X‖ := Finset.sum_le_sum fun i _ => by
      have hm : h.isHermitian.eigenvalues i ∈ spectrum ℝ X :=
        h.isHermitian.spectrum_real_eq_range_eigenvalues.symm ▸ Set.mem_range_self i
      have := IsometricContinuousFunctionalCalculus.norm_spectrum_le X hm (ha := h.isHermitian)
      simpa [Real.norm_of_nonneg (h.eigenvalues_nonneg i)] using this
    _ = _ := by simp

private lemma traceNorm_comparison {I : Type*} [Fintype I] [DecidableEq I] (X : Mat I) :
    ‖X‖ ≤ traceNorm X ∧ traceNorm X ≤ (Fintype.card I : ℝ) * ‖X‖ := by
  have h : 0 ≤ Xᴴ * X := star_mul_self_nonneg X
  have hs : traceNorm X = traceRe (CFC.sqrt (Xᴴ * X)) := by
    rw [CFC.sqrt_eq_real_sqrt _ h, cfcₙ_eq_cfc]
    rfl
  have hn : ‖CFC.sqrt (Xᴴ * X)‖ = ‖X‖ := by
    rw [CFC.norm_sqrt _ h, show ‖Xᴴ * X‖ = ‖X‖ * ‖X‖ from CStarRing.norm_star_mul_self,
      Real.sqrt_mul_self (norm_nonneg _)]
  have hp := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Xᴴ * X))
  rw [hs, ← hn]
  exact ⟨opNorm_le_traceRe hp, traceRe_le_card_mul_norm hp⟩

private lemma cp_id {I : Type*} [Fintype I] :
    Entanglement.IsCompletelyPositive (LinearMap.id : Mat I →ₗ[ℂ] Mat I) :=
  fun _ _ h => h

private lemma cp_smul {I : Type*} [Fintype I] {E : Mat I →ₗ[ℂ] Mat I}
    (hE : Entanglement.IsCompletelyPositive E) {a : ℝ} (ha : 0 ≤ a) :
    Entanglement.IsCompletelyPositive ((a : ℂ) • E) := by
  intro r X hX
  have hc : (0 : ℂ) ≤ (a : ℂ) := Complex.nonneg_iff.mpr ⟨ha, rfl⟩
  exact (hE r X hX).smul hc

private lemma cp_add {I : Type*} [Fintype I] {E F : Mat I →ₗ[ℂ] Mat I}
    (hE : Entanglement.IsCompletelyPositive E) (hF : Entanglement.IsCompletelyPositive F) :
    Entanglement.IsCompletelyPositive (E + F) := by
  intro r X hX
  exact (hE r X hX).add (hF r X hX)

private lemma cp_comp {I : Type*} [Fintype I] {E F : Mat I →ₗ[ℂ] Mat I}
    (hE : Entanglement.IsCompletelyPositive E) (hF : Entanglement.IsCompletelyPositive F) :
    Entanglement.IsCompletelyPositive (E.comp F) := by
  intro r X hX
  exact hE r _ (hF r X hX)

private lemma cp_positive {I : Type*} [Fintype I] {E : Mat I →ₗ[ℂ] Mat I}
    (hE : Entanglement.IsCompletelyPositive E) {X : Mat I} (hX : X.PosSemidef) :
    (E X).PosSemidef := by
  exact (hE 1 (X.submatrix Prod.snd Prod.snd) (hX.submatrix _)).submatrix
    (fun i => ((0 : Fin 1), i))

private def mix {I O : Type*} (a b : ℝ) (J K : O → Superop I I) : O → Superop I I :=
  fun o X => (a : ℂ) • J o X + (b : ℂ) • K o X

private lemma instrument_mix {I O : Type*} [Fintype I] {J K : O → Superop I I}
    (hJ : IsInstrument J) (hK : IsInstrument K) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : IsInstrument (mix a b J K) := by
  refine ⟨?_, fun X => ((hJ.2.1 X).const_smul (a : ℂ)).add ((hK.2.1 X).const_smul (b : ℂ)), ?_⟩
  · intro o
    obtain ⟨E, hE, e⟩ := hJ.1 o
    obtain ⟨F, hF, f⟩ := hK.1 o
    exact ⟨_, cp_add (cp_smul hE ha) (cp_smul hF hb), fun X => by simp [mix, e X, f X]⟩
  · intro X
    have hs : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    rw [show (fun o => mix a b J K o X) = fun o => (a : ℂ) • J o X + (b : ℂ) • K o X from rfl,
      Summable.tsum_add ((hJ.2.1 X).const_smul (a : ℂ)) ((hK.2.1 X).const_smul (b : ℂ)),
      (hJ.2.1 X).tsum_const_smul, (hK.2.1 X).tsum_const_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      hJ.2.2 X, hK.2.2 X, ← add_smul, hs, one_smul]

-- The two-level refinement has summable outputs even on a nonpositive input.
private lemma instrument_refine {I : Type*} [Fintype I] [DecidableEq I]
    {J : ℕ → Superop I I} (hJ : IsInstrument J)
    {B : ℕ → ℕ → Superop I I} (hB : ∀ i, IsInstrument (B i)) :
    IsInstrument (fun (t : ℕ) X => B t.unpair.1 t.unpair.2 (J t.unpair.1 X)) := by
  classical
  choose E hE e using hJ.1
  have hF : ∀ i j, ∃ F : Mat I →ₗ[ℂ] Mat I,
      Entanglement.IsCompletelyPositive F ∧ ∀ X, B i j X = F X := fun i => (hB i).1
  choose F hF f using hF
  let G (ij : ℕ × ℕ) := (F ij.1 ij.2).comp (E ij.1)
  have hg (ij : ℕ × ℕ) (X : Mat I) : G ij X = B ij.1 ij.2 (J ij.1 X) := by
    simp [G, e, f]
  have hs (X : Mat I) : Summable (fun ij => G ij X) := by
    have hspan : X ∈ Submodule.span ℂ {A : Mat I | 0 ≤ A} := by
      rw [CStarAlgebra.span_nonneg]; trivial
    induction hspan using Submodule.span_induction with
    | zero => simp
    | add X Y _ _ hx hy => simpa only [map_add] using hx.add hy
    | smul c X _ hx => simpa only [map_smul] using hx.const_smul c
    | mem X hX =>
      have hp (ij : ℕ × ℕ) : (G ij X).PosSemidef :=
        cp_positive (cp_comp (hF ij.1 ij.2) (hE ij.1)) (Matrix.nonneg_iff_posSemidef.mp hX)
      have htr (ij : ℕ × ℕ) : 0 ≤ traceRe (G ij X) := (norm_nonneg _).trans (opNorm_le_traceRe (hp ij))
      refine Summable.of_norm_bounded ((summable_prod_of_nonneg htr).2 ⟨?_, ?_⟩)
        (fun ij => opNorm_le_traceRe (hp ij))
      · intro i
        simp only [hg]
        exact ((traceRe (I := I)).summable ((hB i).2.1 (J i X)))
      · have ht (i : ℕ) : (∑' j, traceRe (G (i, j) X)) = traceRe (J i X) := by
          simp only [hg]
          rw [← (traceRe (I := I)).map_tsum ((hB i).2.1 (J i X))]
          simp only [traceRe_apply, (hB i).2.2]
        simp only [ht]
        exact (traceRe (I := I)).summable (hJ.2.1 X)
  refine ⟨fun t => ⟨G t.unpair, cp_comp (hF _ _) (hE _), fun X => (hg _ X).symm⟩, ?_, ?_⟩
  · intro X
    have h := Nat.pairEquiv.symm.summable_iff.mpr (hs X)
    change Summable (fun t : ℕ => G t.unpair X) at h
    simpa only [hg] using h
  · intro X
    change (∑' (t : ℕ), B t.unpair.1 t.unpair.2 (J t.unpair.1 X)).trace = X.trace
    simp_rw [← hg]
    rw [show (∑' (t : ℕ), G t.unpair X) = ∑' ij, G ij X from
        Nat.pairEquiv.symm.tsum_eq (fun ij => G ij X), (hs X).tsum_prod' (fun i => (hs X).prod_factor i)]
    let tr := (Matrix.traceLinearMap I ℂ ℂ).toContinuousLinearMap
    change tr (∑' i, ∑' j, G (i, j) X) = X.trace
    rw [tr.map_tsum ((hs X).prod)]
    have ht (i : ℕ) : tr (∑' j, G (i, j) X) = tr (J i X) := by
      simp only [hg]
      exact (hB i).2.2 (J i X)
    rw [show (fun i => tr (∑' j, G (i, j) X)) = fun i => tr (J i X) from funext ht,
      ← tr.map_tsum (hJ.2.1 X)]
    exact hJ.2.2 X

private lemma raw_instrument {N : ℕ} {d : Fin N → ℕ} {r : ℕ}
    {K : ℕ → Superop (Config d) (Config d)} (h : RawRounds d r K) : IsInstrument K := by
  induction h with
  | first _ h => exact h.1
  | next _ h ih =>
    obtain ⟨B, hB, e⟩ := h
    have := instrument_refine ih (fun i => (hB i).1)
    convert this using 1
    exact funext fun i => funext fun X => e i X

private lemma lifted_positive {I R : Type*} [Fintype I] [Fintype R]
    {E : Mat I →ₗ[ℂ] Mat I} (hE : Entanglement.IsCompletelyPositive E)
    {X : Mat (R × I)} (hX : X.PosSemidef) : (idTensorSuperop (R := R) E X).PosSemidef := by
  let e := Fintype.equivFin R
  let p := Equiv.prodCongr e (Equiv.refl I)
  apply (Matrix.posSemidef_submatrix_equiv p.symm).mp
  exact hE _ (X.submatrix p.symm p.symm) (hX.submatrix _)

private lemma lifted_output_bound {I R O : Type*} [Fintype I] [Fintype R]
    [DecidableEq I] [DecidableEq R] {J : O → Superop I I} (hJ : IsInstrument J)
    {X : Mat (R × I)} (hX : IsDensityMatrix X) :
    Summable (fun o => ‖idTensorSuperop (J o) X‖) ∧
    (∑' o, ‖idTensorSuperop (J o) X‖) ≤ 1 := by
  let Y (o : O) := idTensorSuperop (J o) X
  have hp (o : O) : (Y o).PosSemidef := by
    obtain ⟨E, hE, e⟩ := hJ.1 o
    have he : J o = E := funext e
    simpa only [Y, he] using lifted_positive hE hX.1
  let diagBlock (r : R) := Matrix.of fun i j => X (r, i) (r, j)
  let tr := (Matrix.traceLinearMap I ℂ ℂ).toContinuousLinearMap
  have ht (o : O) : (Y o).trace = ∑ r : R, tr (J o (diagBlock r)) := by
    simp only [Y, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]
    rfl
  have hre (o : O) : traceRe (Y o) = ∑ r : R, traceRe (J o (diagBlock r)) := by
    change (Y o).trace.re = ∑ r : R, (tr (J o (diagBlock r))).re
    rw [ht, Complex.re_sum]
  have hsr (r : R) : Summable fun o => traceRe (J o (diagBlock r)) :=
    (traceRe (I := I)).summable (hJ.2.1 (diagBlock r))
  have hsum : Summable (fun o => traceRe (Y o)) := by
    simpa only [hre] using summable_sum (s := Finset.univ) (fun r _ => hsr r)
  have htotal : (∑' o, traceRe (Y o)) = 1 := by
    simp_rw [hre]
    rw [Summable.tsum_finsetSum (fun r _ => hsr r)]
    have ht' (r : R) : (∑' o, traceRe (J o (diagBlock r))) = (diagBlock r).trace.re := by
      rw [← (traceRe (I := I)).map_tsum (hJ.2.1 (diagBlock r)), traceRe_apply, hJ.2.2]
    simp_rw [ht', ← Complex.re_sum]
    have htd : (∑ r, (diagBlock r).trace) = X.trace := by
      simp only [diagBlock, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Matrix.of_apply]
    rw [htd, hX.2, Complex.one_re]
  have hle (o : O) := opNorm_le_traceRe (hp o)
  have hs := hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  exact ⟨hs, (hs.tsum_le_tsum hle hsum).trans_eq htotal⟩

private def distanceTerm {I O : Type*} [Fintype I] [DecidableEq I]
    (J K : O → Superop I I) (X : Mat (I × I)) (o : O) : ℝ :=
  traceNorm (idTensorSuperop (fun Y => J o Y - K o Y) X)

private lemma distanceTerm_nonneg {I O : Type*} [Fintype I] [DecidableEq I]
    (J K : O → Superop I I) (X : Mat (I × I)) (o : O) : 0 ≤ distanceTerm J K X o := by
  unfold distanceTerm
  exact (norm_nonneg (idTensorSuperop (fun Y => J o Y - K o Y) X)).trans
    (traceNorm_comparison _).1

private lemma distanceTerm_summable {I O : Type*} [Fintype I] [DecidableEq I]
    {J K : O → Superop I I} (hJ : IsInstrument J) (hK : IsInstrument K)
    {X : Mat (I × I)} (hX : IsDensityMatrix X) :
    Summable (distanceTerm J K X) ∧ (∑' o, distanceTerm J K X o) ≤ 2 * Fintype.card (I × I) := by
  have hj := lifted_output_bound hJ hX
  have hk := lifted_output_bound hK hX
  let D := (Fintype.card (I × I) : ℝ)
  have hd : 0 ≤ D := Nat.cast_nonneg _
  have hle (o : O) : distanceTerm J K X o ≤
      D * (‖idTensorSuperop (J o) X‖ + ‖idTensorSuperop (K o) X‖) :=
    (traceNorm_comparison _).2.trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hd)
  have hs := (hj.1.add hk.1).mul_left D
  have ht := hs.of_nonneg_of_le (fun o => distanceTerm_nonneg J K X o) hle
  refine ⟨ht, (ht.tsum_le_tsum hle hs).trans ?_⟩
  rw [tsum_mul_left, hj.1.tsum_add hk.1]
  have := mul_le_mul_of_nonneg_left (add_le_add hj.2 hk.2) hd
  simpa [D, mul_comm, one_add_one_eq_two] using this

private lemma distance_bdd {I O : Type*} [Fintype I] [DecidableEq I]
    {J K : O → Superop I I} (hJ : IsInstrument J) (hK : IsInstrument K) :
    BddAbove {v : ℝ | ∃ X : Mat (I × I), IsDensityMatrix X ∧ v = ∑' o, distanceTerm J K X o} :=
  ⟨2 * Fintype.card (I × I), fun _ ⟨_, hX, h⟩ => h.symm ▸ (distanceTerm_summable hJ hK hX).2⟩

private lemma density_exists (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I] :
    ∃ X : Mat I, IsDensityMatrix X := by
  let i := Classical.choice (inferInstance : Nonempty I)
  let X : Mat I := Matrix.diagonal (fun j => if j = i then 1 else 0)
  refine ⟨X, Matrix.PosSemidef.diagonal (fun j => ?_), ?_⟩
  · split <;> simp
  · simp [X, Matrix.trace_diagonal]

private lemma distance_nonneg {I O : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {J K : O → Superop I I} (hJ : IsInstrument J) (hK : IsInstrument K) :
    0 ≤ instrumentDistance J K := by
  obtain ⟨X, hX⟩ := density_exists (I × I)
  refine le_trans (tsum_nonneg fun o => ?_) (le_csSup (distance_bdd hJ hK) ⟨X, hX, rfl⟩)
  exact distanceTerm_nonneg J K X o

private lemma distance_mix_le {I O : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {J K J' K' : O → Superop I I} (hJ : IsInstrument J) (hK : IsInstrument K)
    (hJ' : IsInstrument J') (hK' : IsInstrument K') {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    instrumentDistance (mix a b J K) (mix a b J' K') ≤
      Fintype.card (I × I) * (a * instrumentDistance J J' + b * instrumentDistance K K') := by
  obtain ⟨X, hX⟩ := density_exists (I × I)
  refine csSup_le ⟨_, X, hX, rfl⟩ ?_
  rintro _ ⟨Y, hY, rfl⟩
  let D : ℝ := Fintype.card (I × I)
  let f := distanceTerm J J' Y
  let g := distanceTerm K K' Y
  let F := distanceTerm (mix a b J K) (mix a b J' K') Y
  have hle (o : O) : F o ≤ D * (a * f o + b * g o) := by
    let U := idTensorSuperop (R := I) (fun X => J o X - J' o X) Y
    let V := idTensorSuperop (R := I) (fun X => K o X - K' o X) Y
    have he : F o = traceNorm ((a : ℂ) • U + (b : ℂ) • V) := by
      unfold F distanceTerm
      apply congrArg traceNorm
      apply Matrix.ext
      intro p q
      simp only [idTensorSuperop, mix, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul, U, V]
      ring
    rw [he]
    change traceNorm ((a : ℂ) • U + (b : ℂ) • V) ≤ D * (a * traceNorm U + b * traceNorm V)
    refine (traceNorm_comparison ((a : ℂ) • U + (b : ℂ) • V)).2.trans
      (mul_le_mul_of_nonneg_left ?_ (show 0 ≤ D from Nat.cast_nonneg _))
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb]
    exact add_le_add (mul_le_mul_of_nonneg_left (traceNorm_comparison U).1 ha)
      (mul_le_mul_of_nonneg_left (traceNorm_comparison V).1 hb)
  have hf : Summable f := (distanceTerm_summable hJ hJ' hY).1
  have hg : Summable g := (distanceTerm_summable hK hK' hY).1
  have hs := ((hf.mul_left a).add (hg.mul_left b)).mul_left D
  have hF := hs.of_nonneg_of_le
    (distanceTerm_nonneg (mix a b J K) (mix a b J' K') Y) hle
  refine (hF.tsum_le_tsum hle hs).trans ?_
  rw [tsum_mul_left, (hf.mul_left a).tsum_add (hg.mul_left b), tsum_mul_left, tsum_mul_left]
  exact mul_le_mul_of_nonneg_left
    (add_le_add
      (mul_le_mul_of_nonneg_left (le_csSup (distance_bdd hJ hJ') ⟨Y, hY, rfl⟩) ha)
      (mul_le_mul_of_nonneg_left (le_csSup (distance_bdd hK hK') ⟨Y, hY, rfl⟩) hb))
    (Nat.cast_nonneg _)

private def coinWeight (a b : ℝ) (i : ℕ) : ℝ := if i = 0 then a else if i = 1 then b else 0

private lemma coin_outside {a b : ℝ} {i : ℕ} (h0 : i ≠ 0) (h1 : i ≠ 1) :
    coinWeight a b i = 0 := by simp [coinWeight, h0, h1]

private lemma tsum_coin {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    {f : ℕ → M} (h : ∀ i, i ≠ 0 → i ≠ 1 → f i = 0) : ∑' i, f i = f 0 + f 1 := by
  rw [tsum_eq_sum (s := {0, 1})]
  · simp
  · intro i hi
    exact h i (fun eq => hi (by simp [eq])) (fun eq => hi (by simp [eq]))

private lemma coin_instrument {I : Type*} [Fintype I] {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsInstrument (fun i (X : Mat I) => (coinWeight a b i : ℂ) • X) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hw : 0 ≤ coinWeight a b i := by
      by_cases h0 : i = 0
      · simpa [coinWeight, h0] using ha
      by_cases h1 : i = 1
      · simpa [coinWeight, h0, h1] using hb
      simp [coinWeight, h0, h1]
    exact ⟨_, cp_smul cp_id hw, fun _ => rfl⟩
  · intro X
    apply summable_of_ne_finset_zero (s := {0, 1})
    intro i hi
    change (coinWeight a b i : ℂ) • X = 0
    have h0 : i ≠ 0 := fun e => hi (by simp [e])
    have h1 : i ≠ 1 := fun e => hi (by simp [e])
    simp [coin_outside (a := a) (b := b) h0 h1]
  · intro X
    rw [tsum_coin (fun i h0 h1 => by simp [coin_outside (a := a) (b := b) h0 h1])]
    dsimp only
    rw [show coinWeight a b 0 = a by simp [coinWeight], show coinWeight a b 1 = b by simp [coinWeight],
      ← add_smul, show (a : ℂ) + (b : ℂ) = 1 by exact_mod_cast hab, one_smul]

private lemma coin_oneWay {N : ℕ} (d : Fin N → ℕ) (k : Fin N) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsOneWay d (fun i (X : Mat (Config d)) => (coinWeight a b i : ℂ) • X) := by
  let L (o : ℕ) (j : Fin N) (X : Mat (Fin (d j))) :=
    (if j = k then (coinWeight a b o : ℂ) else 1) • X
  refine ⟨coin_instrument ha hb hab, k, L, ?_, ?_, ?_⟩
  · simpa only [L, if_true, eq_self] using coin_instrument (I := Fin (d k)) ha hb hab
  · intro o j hj
    exact ⟨1, fun _ => 1, by simp [IsKrausFamily], fun X => by simp [L, hj, krausApply]⟩
  · intro o
    funext X
    ext y z
    let c (j : Fin N) := if j = k then (coinWeight a b o : ℂ) else 1
    have hp (u v : Config d) : (∏ j, L o j (Matrix.single (u j) (v j) 1) (y j) (z j)) =
        if u = y ∧ v = z then (coinWeight a b o : ℂ) else 0 := by
      have he : (∀ j, u j = y j ∧ v j = z j) ↔ u = y ∧ v = z := by
        simp only [forall_and, funext_iff]
      simp only [L, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      change (∏ j, if u j = y j ∧ v j = z j then c j else 0) = _
      simp [Fintype.prod_ite_zero, he, c]
    simp only [productMap, hp, Matrix.smul_apply, smul_eq_mul]
    simp [mul_ite, mul_zero, ite_and, mul_comm (coinWeight a b o : ℂ)]

-- Inserting the coin outcome at the root of a history is a bijective relabeling.
-- The index r counts extensions after the first round of the selected protocol.
private def tagged : ℕ → ℕ × ℕ ≃ ℕ
  | 0 => Nat.pairEquiv
  | r + 1 =>
    { toFun := fun p => Nat.pair (tagged r (p.1, p.2.unpair.1)) p.2.unpair.2
      invFun := fun t =>
        let p := (tagged r).symm t.unpair.1
        (p.1, Nat.pair p.2 t.unpair.2)
      left_inv := by intro p; simp
      right_inv := by intro t; simp }

private def stitched {I : Type*} (r : ℕ) (a b : ℝ) (J : ℕ → ℕ → Superop I I) :
    ℕ → Superop I I := fun t X =>
  let p := (tagged r).symm t
  (coinWeight a b p.1 : ℂ) • J p.1 p.2 X

private lemma oneWay_map_smul {N : ℕ} {d : Fin N → ℕ}
    {J : ℕ → Superop (Config d) (Config d)} (h : IsOneWay d J)
    (i : ℕ) (c : ℂ) (X : Mat (Config d)) : J i (c • X) = c • J i X := by
  obtain ⟨E, _, eq⟩ := h.1.1 i
  rw [eq, eq, map_smul]

private lemma stitched_link {N : ℕ} {d : Fin N → ℕ}
    (r : ℕ) (a b : ℝ) {J K : ℕ → ℕ → Superop (Config d) (Config d)}
    (h : ∀ i, ExtendsHistory d (J i) (K i)) :
    ExtendsHistory d (stitched r a b J) (stitched (r + 1) a b K) := by
  choose B hB eq using h
  refine ⟨fun t => B ((tagged r).symm t).1 ((tagged r).symm t).2, fun t => hB _ _, ?_⟩
  intro t X
  change (coinWeight a b ((tagged r).symm t.unpair.1).1 : ℂ) •
      K ((tagged r).symm t.unpair.1).1
        (Nat.pair ((tagged r).symm t.unpair.1).2 t.unpair.2) X = _
  rw [eq]
  simp only [Nat.unpair_pair, stitched, oneWay_map_smul (hB _ _)]

private lemma stitched_base {N : ℕ} {d : Fin N → ℕ} (k : Fin N)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    {J : ℕ → ℕ → Superop (Config d) (Config d)} (hJ : ∀ i, IsOneWay d (J i)) :
    RawRounds d 2 (stitched 0 a b J) := by
  apply RawRounds.next (RawRounds.first _ (coin_oneWay d k ha hb hab))
  refine ⟨J, hJ, ?_⟩
  intro t X
  change (coinWeight a b t.unpair.1 : ℂ) • J t.unpair.1 t.unpair.2 X = _
  exact (oneWay_map_smul (hJ _) _ _ _).symm

private lemma raw_positive_depth {N : ℕ} {d : Fin N → ℕ} {r : ℕ}
    {J : ℕ → Superop (Config d) (Config d)} (h : RawRounds d r J) : 0 < r := by
  cases h <;> omega

private lemma stitched_raw {N : ℕ} {d : Fin N → ℕ} (k : Fin N)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (r : ℕ)
    {J : ℕ → ℕ → Superop (Config d) (Config d)} (hJ : ∀ i, RawRounds d (r + 1) (J i)) :
    RawRounds d (r + 2) (stitched r a b J) := by
  induction r generalizing J with
  | zero =>
    apply stitched_base k ha hb hab
    intro i
    have h := hJ i
    cases h with
    | first _ h => exact h
    | next h _ => exact (Nat.lt_irrefl 0 (raw_positive_depth h)).elim
  | succ r ih =>
    have hp (i : ℕ) : ∃ H, RawRounds d (r + 1) H ∧ ExtendsHistory d H (J i) := by
      have h := hJ i
      cases h with
      | next h e => exact ⟨_, h, e⟩
    choose H hH hlink using hp
    exact RawRounds.next (ih hH) (stitched_link r a b hlink)

private def selectBranch {α : Type*} (x y : α) (i : ℕ) : α := if i = 0 then x else y

private lemma stitched_readout {I O : Type*} [Fintype I] [DecidableEq I] [DecidableEq O]
    (r : ℕ) (a b : ℝ) {J K : ℕ → Superop I I} {A B : O → Superop I I}
    (hJ : IsInstrument J) (hK : IsInstrument K)
    (hA : CoarseGrains J A) (hB : CoarseGrains K B) :
    CoarseGrains (stitched r a b (selectBranch J K)) (mix a b A B) := by
  obtain ⟨f, hf⟩ := hA
  obtain ⟨g, hg⟩ := hB
  let read (t : ℕ) := let p := (tagged r).symm t; selectBranch f g p.1 p.2
  refine ⟨read, ?_⟩
  intro o X
  let H (t : ℕ) := if read t = o then stitched r a b (selectBranch J K) t X else 0
  let u (j : ℕ) := if f j = o then J j X else 0
  let v (j : ℕ) := if g j = o then K j X else 0
  have hu : Summable u := by
    have h : {j | f j = o}.indicator (fun j => J j X) = u := by
      funext j
      by_cases hj : f j = o <;> simp [u, Set.indicator, hj]
    rw [← h]
    exact (hJ.2.1 X).indicator _
  have hv : Summable v := by
    have h : {j | g j = o}.indicator (fun j => K j X) = v := by
      funext j
      by_cases hj : g j = o <;> simp [v, Set.indicator, hj]
    rw [← h]
    exact (hK.2.1 X).indicator _
  let T (p : ℕ × ℕ) := H (tagged r p)
  have he (i j : ℕ) : T (i, j) = (coinWeight a b i : ℂ) • selectBranch u v i j := by
    simp only [T, H, read, stitched, Equiv.symm_apply_apply]
    by_cases hi : i = 0 <;> simp [selectBranch, hi, u, v, smul_ite]
  have h0 (i : ℕ) (hi0 : i ≠ 0) (hi1 : i ≠ 1) (j : ℕ) : T (i, j) = 0 := by
    simp [he, coin_outside (a := a) (b := b) hi0 hi1]
  have hs (i : ℕ) : Summable (fun j => T (i, j)) := by
    simp_rw [he]
    by_cases hi : i = 0
    · simpa only [selectBranch, hi, if_true] using hu.const_smul (coinWeight a b i : ℂ)
    · simpa only [selectBranch, hi, if_false] using hv.const_smul (coinWeight a b i : ℂ)
  have hT : Summable T := by
    apply summable_norm_iff.mp
    refine (summable_prod_of_nonneg (fun p => norm_nonneg (T p))).2 ⟨fun i => (hs i).norm, ?_⟩
    apply summable_of_ne_finset_zero (s := {0, 1})
    intro i hi
    have hi0 : i ≠ 0 := fun e => hi (by simp [e])
    have hi1 : i ≠ 1 := fun e => hi (by simp [e])
    simp [h0 i hi0 hi1]
  change mix a b A B o X = ∑' t, H t
  rw [← (tagged r).tsum_eq H]
  change _ = ∑' p, T p
  rw [hT.tsum_prod' hs, tsum_coin (fun i hi0 hi1 => by simp [h0 i hi0 hi1])]
  simp only [he, selectBranch, coinWeight, Nat.zero_ne_one, Nat.one_ne_zero, if_true, if_false,
    (hu.tsum_const_smul _), (hv.tsum_const_smul _)]
  rw [← hf o X, ← hg o X]
  rfl

private lemma depth_along_history {N : ℕ} {d : Fin N → ℕ}
    {J : ℕ → ℕ → Superop (Config d) (Config d)} {r : ℕ}
    (h0 : RawRounds d (r + 1) (J 0)) (h : ∀ n, ExtendsHistory d (J n) (J (n + 1)))
    (n : ℕ) : RawRounds d (r + n + 1) (J n) := by
  induction n with
  | zero => exact h0
  | succ n ih => exact RawRounds.next ih (h n)

theorem solution {N : ℕ} (hN : 0 < N) (d : Fin N → ℕ)
    (hd : ∀ k, 0 < d k) (O : Type*) [Countable O] [DecidableEq O] :
    Convex ℝ {J : O → Superop (Config d) (Config d) | InLOCC d J} := by
  intro J hJ K hK a b ha hb hab
  change InLOCC d (mix a b J K)
  change InLOCC d J at hJ
  change InLOCC d K at hK
  obtain ⟨hJ, P, hP, linkP, A, hA, limA⟩ := hJ
  obtain ⟨hK, Q, hQ, linkQ, B, hB, limB⟩ := hK
  obtain ⟨r, hr, rawP⟩ := hP 0
  obtain ⟨s, hs, rawQ⟩ := hQ 0
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  let C (n : ℕ) := stitched (r + s + n) a b (selectBranch (P (n + s)) (Q (n + r)))
  have hCP (n : ℕ) : RawRounds d (r + s + n + 1) (P (n + s)) := by
    simpa only [Nat.add_left_comm, Nat.add_comm, Nat.add_assoc] using depth_along_history rawP linkP (n + s)
  have hCQ (n : ℕ) : RawRounds d (r + s + n + 1) (Q (n + r)) := by
    simpa only [Nat.add_left_comm, Nat.add_comm, Nat.add_assoc] using depth_along_history rawQ linkQ (n + r)
  have hC (n : ℕ) : RawRounds d (r + s + n + 2) (C n) := by
    apply stitched_raw ⟨0, hN⟩ ha hb hab
    intro i
    by_cases hi : i = 0
    · simpa [selectBranch, hi] using hCP n
    · simpa [selectBranch, hi] using hCQ n
  refine ⟨instrument_mix hJ hK ha hb hab, C, fun n => ⟨_, by omega, hC n⟩, ?_,
    fun n => mix a b (A (n + s)) (B (n + r)), ?_, ?_⟩
  · intro n
    dsimp only [C]
    apply stitched_link
    intro i
    by_cases hi : i = 0
    · simpa only [selectBranch, hi, if_true, Nat.add_right_comm n 1 s] using linkP (n + s)
    · simpa only [selectBranch, hi, if_false, Nat.add_right_comm n 1 r] using linkQ (n + r)
  · intro n
    exact ⟨instrument_mix (hA _).1 (hB _).1 ha hb hab,
      stitched_readout _ _ _ (raw_instrument (hCP n)) (raw_instrument (hCQ n)) (hA _).2 (hB _).2⟩
  · let : Nonempty (Config d) := ⟨fun k => ⟨0, hd k⟩⟩
    have la := limA.comp (tendsto_add_atTop_nat s)
    have lb := limB.comp (tendsto_add_atTop_nat r)
    have ht : Tendsto (fun n => (Fintype.card (Config d × Config d) : ℝ) *
        (a * instrumentDistance (A (n + s)) J + b * instrumentDistance (B (n + r)) K))
        atTop (nhds 0) := by
      simpa only [mul_zero, add_zero, Function.comp_apply] using ((la.const_mul a).add (lb.const_mul b)).const_mul
        (Fintype.card (Config d × Config d) : ℝ)
    exact tendsto_const_nhds.squeeze ht
      (fun n => distance_nonneg (instrument_mix (hA _).1 (hB _).1 ha hb hab)
        (instrument_mix hJ hK ha hb hab))
      (fun n => distance_mix_le (hA _).1 (hB _).1 hJ hK ha hb)
