-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DegMoveProof.degMove_of
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T09:07:28.261802+00:00
-- url     : https://prove2.me/submissions/9a4ade7b-fc01-4ca2-851d-fc34df1e7c82

import Definitions.hex_d8.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeUnderTranslation
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegMoveProof

theorem aux_ultra {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) :
    IsUltrametricDist (w.adicCompletion E) := by
  first
    | infer_instance
    | exact IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => Valued.toNormedField.norm_add_le_max_norm _ _ x y
    | exact IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => IsUltrametricDist.norm_add_le_max x y

section
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n k : ℕ}

theorem aux_szsq {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) : sz X ^ 2 ≤ ⨆ p : Fin n × Fin n, ‖X p.1 p.2‖ ^ 2 := by
  have h0 : 0 ≤ ⨆ p : Fin n × Fin n, ‖X p.1 p.2‖ ^ 2 := Real.iSup_nonneg fun _ => sq_nonneg _
  have h1 : sz X ≤ Real.sqrt (⨆ p : Fin n × Fin n, ‖X p.1 p.2‖ ^ 2) := by
    unfold PositivityTheory.Rg.BcB.D1.sz
    refine Real.iSup_le (fun p => ?_) (Real.sqrt_nonneg _)
    refine Real.le_sqrt_of_sq_le ?_
    exact le_ciSup (f := fun q : Fin n × Fin n => ‖X q.1 q.2‖ ^ 2) (Set.finite_range _).bddAbove p
  have h2 : 0 ≤ sz X := Real.iSup_nonneg fun _ => norm_nonneg _
  have := pow_le_pow_left₀ h2 h1 2
  rwa [Real.sq_sqrt h0] at this

theorem aux_szrows {K ι ι' κ : Type} [NormedField K] [Finite ι] [Finite κ] (X : Matrix ι κ K) (s : ι' → ι) :
    sz (X.submatrix s id) ≤ sz X := by
  have h2 : 0 ≤ sz X := Real.iSup_nonneg fun _ => norm_nonneg _
  refine Real.iSup_le (fun p => ?_) h2
  exact le_ciSup (f := fun q : ι × κ => ‖X q.1 q.2‖) (Set.finite_range _).bddAbove (s p.1, p.2)

theorem aux_sz0 {K ι κ : Type} [NormedField K] (X : Matrix ι κ K) : 0 ≤ sz X :=
  Real.iSup_nonneg fun _ => norm_nonneg _

theorem aux_nf0 {K ι κ : Type} [NormedField K] [Fintype κ] [DecidableEq κ] (X : Matrix ι κ K) : 0 ≤ nF X :=
  Real.iSup_nonneg fun _ => norm_nonneg _

theorem aux_one (w : HeightOneSpectrum (𝓞 E)) (hF : MulF) :
    nF (1 : Matrix (Fin k) (Fin k) (w.adicCompletion E)) = 1 := by
  haveI := aux_ultra w
  have := (hF (w.adicCompletion E) (Fin k) (Fin k) (Fin k) 1).2.2 1
  rw [this, Matrix.det_one, norm_one]

theorem aux_nlfin (hF : MulF) (x : GA E n) (w : HeightOneSpectrum (𝓞 E)) (A : Matrix (Fin n) (Fin k) (Ad E))
    (s : Fin k → Fin n) (hY : x.val.submatrix s id * A = 1) (hk : k ≤ n) :
    -Real.log (nF (A.map (cW w))) ≤ n * Real.posLog (sz (x.val.map (cW w))) := by
  haveI := aux_ultra w
  set g := (x.val.map (cW w)).submatrix s id with hg
  have e : g * A.map (cW w) = 1 := by
    have h := congrArg (fun M => M.map (cW w)) hY
    simp only [Matrix.map_mul] at h
    rw [Matrix.map_one _ (map_zero _) (map_one _)] at h
    exact h
  have h1 := (hF (w.adicCompletion E) (Fin n) (Fin k) (Fin k) (A.map (cW w))).1 g
  rw [e, aux_one w hF, Fintype.card_fin] at h1
  set N := nF (A.map (cW w)) with hN
  set S := sz (x.val.map (cW w)) with hS
  have gS : sz g ≤ S := aux_szrows _ s
  have h2 : (1:ℝ) ≤ S ^ k * N :=
    h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (aux_sz0 _) gS k) (aux_nf0 _))
  have N0 : N ≠ 0 := by
    intro h; rw [h, mul_zero] at h2; linarith
  have Sk : S ^ k ≠ 0 := by
    intro h; rw [h, zero_mul] at h2; linarith
  have h3 := Real.log_nonneg h2
  rw [Real.log_mul Sk N0, Real.log_pow] at h3
  have h4 : Real.log S ≤ Real.posLog S := le_max_right _ _
  have h5 : (k:ℝ) * Real.log S ≤ n * Real.posLog S :=
    (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) Real.posLog_nonneg)
  linarith

theorem aux_nlinf (hI : MulI) (x : GA E n) (v : InfinitePlace E) (A : Matrix (Fin n) (Fin k) (Ad E))
    (s : Fin k → Fin n) (hY : x.val.submatrix s id * A = 1) (hk : k ≤ n) :
    -Real.log (nI (A.map (cV v))) ≤
      n * (Real.posLog ((n : ℝ) * n) + Real.posLog (⨆ p : Fin n × Fin n, ‖cV v (x.val p.1 p.2)‖ ^ 2)) := by
  set g := (x.val.map (cV v)).submatrix s id with hg
  have e : g * A.map (cV v) = 1 := by
    have h := congrArg (fun M => M.map (cV v)) hY
    simp only [Matrix.map_mul] at h
    rw [Matrix.map_one _ (map_zero _) (map_one _)] at h
    exact h
  have h1 := (hI (Fin n) (Fin k) (Fin k) (A.map (cV v))).1 g
  have one : nI (1 : Matrix (Fin k) (Fin k) ℂ) = 1 := by
    have := (hI (Fin k) (Fin k) (Fin k) 1).2.2 1
    rw [this, Matrix.det_one, norm_one, one_pow]
  rw [e, one, Fintype.card_fin, Fintype.card_fin] at h1
  set N := nI (A.map (cV v)) with hN
  set T := ⨆ p : Fin n × Fin n, ‖cV v (x.val p.1 p.2)‖ ^ 2 with hT
  have T0 : 0 ≤ T := Real.iSup_nonneg fun _ => sq_nonneg _
  have gT : sz g ^ 2 ≤ T :=
    (pow_le_pow_left₀ (aux_sz0 _) (aux_szrows (x.val.map (cV v)) s) 2).trans (aux_szsq (x.val.map (cV v)))
  have hkn' : (k:ℝ) ≤ n := by exact_mod_cast hk
  have base : (n:ℝ) * k * sz g ^ 2 ≤ ((n:ℝ) * n) * T :=
    mul_le_mul (mul_le_mul_of_nonneg_left hkn' (Nat.cast_nonneg _)) gT (sq_nonneg _) (by positivity)
  have b0 : 0 ≤ (n:ℝ) * k * sz g ^ 2 := by positivity
  have N0' : 0 ≤ N := by
    by_contra h
    have : ((n:ℝ) * k * sz g ^ 2) ^ k * N ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (pow_nonneg b0 _) (le_of_lt (not_le.mp h))
    linarith
  have h2 : (1:ℝ) ≤ (((n:ℝ) * n) * T) ^ k * N :=
    h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ b0 base k) N0')
  set S := ((n:ℝ) * n) * T with hS
  have N0 : N ≠ 0 := by
    intro h; rw [h, mul_zero] at h2; linarith
  have Sk : S ^ k ≠ 0 := by
    intro h; rw [h, zero_mul] at h2; linarith
  have h3 := Real.log_nonneg h2
  rw [Real.log_mul Sk N0, Real.log_pow] at h3
  have h4 : Real.log S ≤ Real.posLog ((n:ℝ) * n) + Real.posLog T :=
    (le_max_right _ _ : Real.log S ≤ Real.posLog S).trans Real.posLog_mul
  have h5 : (k:ℝ) * Real.log S ≤ n * (Real.posLog ((n:ℝ) * n) + Real.posLog T) :=
    (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hkn' (add_nonneg Real.posLog_nonneg Real.posLog_nonneg))
  linarith

theorem aux_nfle (hF : MulF) (w : HeightOneSpectrum (𝓞 E)) (g : Matrix (Fin n) (Fin n) (Ad E))
    (hg : ∀ i j, ‖cW w (g i j)‖ ≤ 1) (B : Matrix (Fin n) (Fin k) (Ad E)) :
    nF ((g * B).map (cW w)) ≤ nF (B.map (cW w)) := by
  haveI := aux_ultra w
  rw [Matrix.map_mul]
  refine ((hF (w.adicCompletion E) (Fin n) (Fin n) (Fin k) (B.map (cW w))).1 (g.map (cW w))).trans ?_
  have h1 : sz (g.map (cW w)) ≤ 1 := Real.iSup_le (fun p => hg p.1 p.2) zero_le_one
  calc sz (g.map (cW w)) ^ Fintype.card (Fin k) * nF (B.map (cW w)) ≤ 1 * nF (B.map (cW w)) :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ (aux_sz0 _) h1) (aux_nf0 _)
    _ = _ := one_mul _
end

section
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n k : ℕ}

theorem aux_fin_step (hF : MulF) (hkn : k ≤ n) (h : Matrix (Fin n) (Fin n) (Ad E)) (A : Matrix (Fin n) (Fin k) (Ad E))
    (w : HeightOneSpectrum (𝓞 E)) (h0 : nF ((h * A).map (cW w)) ≠ 0) (h1 : nF (A.map (cW w)) ≠ 0) :
    Real.log (nF ((h * A).map (cW w))) ≤
      n * Real.posLog (⨆ p : Fin n × Fin n, ‖cW w (h p.1 p.2)‖) + Real.log (nF (A.map (cW w))) := by
  haveI := aux_ultra w
  have a := (hF (w.adicCompletion E) (Fin n) (Fin n) (Fin k) (A.map (cW w))).1 (h.map (cW w))
  rw [← Matrix.map_mul, Fintype.card_fin] at a
  set S := sz (h.map (cW w)) with hS
  have eS : (⨆ p : Fin n × Fin n, ‖cW w (h p.1 p.2)‖) = S := rfl
  rw [eS]
  have Sk : S ^ k ≠ 0 := by
    intro z
    rw [z, zero_mul] at a
    exact h0 (le_antisymm a (aux_nf0 _))
  have l := Real.log_le_log (lt_of_le_of_ne (aux_nf0 _) h0.symm) a
  rw [Real.log_mul Sk h1, Real.log_pow] at l
  have h4 : Real.log S ≤ Real.posLog S := le_max_right _ _
  have h5 : (k:ℝ) * Real.log S ≤ n * Real.posLog S :=
    (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hkn) Real.posLog_nonneg)
  linarith

open scoped ComplexOrder in
theorem aux_inf_step (hI : MulI) (hkn : k ≤ n) (h : Matrix (Fin n) (Fin n) (Ad E)) (A : Matrix (Fin n) (Fin k) (Ad E))
    (v : InfinitePlace E) (h0 : nI ((h * A).map (cV v)) ≠ 0) (h1 : nI (A.map (cV v)) ≠ 0) :
    Real.log (nI ((h * A).map (cV v))) ≤
      n * (Real.posLog ((n : ℝ) * n) + Real.posLog (⨆ p : Fin n × Fin n, ‖cV v (h p.1 p.2)‖ ^ 2)) +
        Real.log (nI (A.map (cV v))) := by
  have a := (hI (Fin n) (Fin n) (Fin k) (A.map (cV v))).1 (h.map (cV v))
  rw [← Matrix.map_mul, Fintype.card_fin, Fintype.card_fin] at a
  have nonneg : ∀ {m : ℕ} (X : Matrix (Fin m) (Fin k) ℂ), 0 ≤ nI X := by
    intro m X
    have := (Matrix.posSemidef_conjTranspose_mul_self X).det_nonneg
    exact (Complex.nonneg_iff.mp this).1
  set T := ⨆ p : Fin n × Fin n, ‖cV v (h p.1 p.2)‖ ^ 2 with hT
  have T0 : 0 ≤ T := Real.iSup_nonneg fun _ => sq_nonneg _
  have gT : sz (h.map (cV v)) ^ 2 ≤ T := aux_szsq (h.map (cV v))
  have b0 : 0 ≤ (n:ℝ) * n * sz (h.map (cV v)) ^ 2 := by positivity
  have a' : nI ((h * A).map (cV v)) ≤ (((n:ℝ) * n) * T) ^ k * nI (A.map (cV v)) :=
    a.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ b0 (mul_le_mul_of_nonneg_left gT (by positivity)) k) (nonneg _))
  set S := ((n:ℝ) * n) * T with hS
  have Sk : S ^ k ≠ 0 := by
    intro z
    rw [z, zero_mul] at a'
    exact h0 (le_antisymm a' (nonneg _))
  have l := Real.log_le_log (lt_of_le_of_ne (nonneg _) h0.symm) a'
  rw [Real.log_mul Sk h1, Real.log_pow] at l
  have h4 : Real.log S ≤ Real.posLog ((n:ℝ) * n) + Real.posLog T :=
    (le_max_right _ _ : Real.log S ≤ Real.posLog S).trans Real.posLog_mul
  have h5 : (k:ℝ) * Real.log S ≤ n * (Real.posLog ((n:ℝ) * n) + Real.posLog T) :=
    (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hkn) (add_nonneg Real.posLog_nonneg Real.posLog_nonneg))
  linarith
end

theorem aux_tr {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ} (W : Submodule E (Fin n → E)) (i : Fin n) (j : Fin (Module.finrank E W)) :
    PositivityTheory.Rg.BcB.basisMat W i j = (Module.finBasis E W j : Fin n → E) i := by
  unfold PositivityTheory.Rg.BcB.basisMat
  rfl

section
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n k : ℕ}
theorem aux_core (hF : MulF) (hI : MulI) (hSz : SzFin) (hFS : FinSupp) (hkn : k ≤ n) (h : GA E n)
    (A : Matrix (Fin n) (Fin k) (Ad E)) (Y : Matrix (Fin k) (Fin n) (Ad E)) (hY : Y * A = 1) :
    ∑ v, Real.log (nI ((h.val * A).map (cV v))) + ∑ᶠ w, Real.log (nF ((h.val * A).map (cW w))) ≤
      (∑ v, Real.log (nI (A.map (cV v))) + ∑ᶠ w, Real.log (nF (A.map (cW w)))) +
        n * ((Fintype.card (InfinitePlace E) : ℝ) * Real.posLog ((n : ℝ) * n)) + n * logSizeM h.val := by
  have hY' : (Y * (h⁻¹ : GA E n).val) * (h.val * A) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (h⁻¹ : GA E n).val, Units.inv_mul, Matrix.one_mul, hY]
  obtain ⟨i1, f1, s1⟩ := hFS E (Fin n) (Fin k) A Y hY
  obtain ⟨i2, f2, s2⟩ := hFS E (Fin n) (Fin k) (h.val * A) _ hY'
  have hv := fun v => aux_inf_step hI hkn h.val A v (i2 v) (i1 v)
  have hw := fun w => aux_fin_step hF hkn h.val A w (f2 w) (f1 w)
  have supp : ∀ M : Matrix (Fin n) (Fin k) (Ad E), {w | nF (M.map (cW w)) ≠ 1}.Finite →
      (Function.support fun w => Real.log (nF (M.map (cW w)))).Finite := by
    intro M hM
    refine hM.subset fun w hw' => ?_
    intro e
    exact hw' (by show Real.log (nF (M.map (cW w))) = 0; rw [e, Real.log_one])
  have sA := supp A s1
  have shA := supp _ s2
  have sP : (Function.support fun w => Real.posLog (⨆ p : Fin n × Fin n, ‖cW w (h.val p.1 p.2)‖)).Finite := by
    refine (hSz E (Fin n) (Fin n) h.val).subset fun w hw' => ?_
    by_contra c
    apply hw'
    have c1 : sz (h.val.map (cW w)) ≤ 1 := not_lt.mp c
    show Real.posLog (sz (h.val.map (cW w))) = 0
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (aux_sz0 _)]
    exact c1
  have snP : (Function.support fun w => (n:ℝ) * Real.posLog (⨆ p : Fin n × Fin n, ‖cW w (h.val p.1 p.2)‖)).Finite :=
    sP.subset fun w hw' => right_ne_zero_of_mul hw'
  have sR : (Function.support fun w => (n:ℝ) * Real.posLog (⨆ p : Fin n × Fin n, ‖cW w (h.val p.1 p.2)‖) +
      Real.log (nF (A.map (cW w)))).Finite := (snP.union sA).subset (Function.support_add _ _)
  have s2' : (∑ᶠ w, Real.log (nF ((h.val * A).map (cW w))))
      ≤ ∑ᶠ w, ((n:ℝ) * Real.posLog (⨆ p : Fin n × Fin n, ‖cW w (h.val p.1 p.2)‖) + Real.log (nF (A.map (cW w)))) := by
    classical
    set T := shA.toFinset ∪ sR.toFinset with hT
    rw [finsum_eq_sum_of_support_subset _ (s := T) (by
        intro w hw'; rw [hT, Finset.coe_union]; left; simpa using hw'),
      finsum_eq_sum_of_support_subset _ (s := T) (by
        intro w hw'; rw [hT, Finset.coe_union]; right; simpa using hw')]
    exact Finset.sum_le_sum fun w _ => hw w
  rw [finsum_add_distrib snP sA, ← mul_finsum] at s2'
  have s1' := Finset.sum_le_sum (s := Finset.univ) (fun v (_ : v ∈ Finset.univ) => hv v)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at s1'
  unfold PositivityTheory.Rg.BcB.logSizeM
  linarith
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegMoveProof
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n k : ℕ}
theorem _root_.solution : MulF → MulI → SzFin → FinSupp → DegBasisG → DegMove  := by
  intro hF hI hSz hFS hB E _ _ _ n
  set c : ℝ := (Fintype.card (InfinitePlace E) : ℝ) * Real.posLog ((n : ℝ) * n) with hc
  have c0 : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  refine ⟨(n:ℝ) * c + n, fun x g W => ?_⟩
  obtain ⟨k, P, hkn, li', sp⟩ : ∃ k : ℕ, ∃ P : Matrix (Fin n) (Fin k) E, k ≤ n ∧
      LinearIndependent E (fun j i => P i j : Fin k → Fin n → E) ∧
      (Submodule.span E (Set.range (fun j i => P i j : Fin k → Fin n → E)) = W ∧ deg x W = degG x P) := by
    have tr : (fun j i => PositivityTheory.Rg.BcB.basisMat W i j : Fin (Module.finrank E W) → Fin n → E)
        = W.subtype ∘ (Module.finBasis E W) := by
      funext j i
      exact aux_tr W i j
    have l1 : LinearIndependent E (fun j i => PositivityTheory.Rg.BcB.basisMat W i j : Fin (Module.finrank E W) → Fin n → E) := by
      rw [tr]
      exact (Module.finBasis E W).linearIndependent.map' W.subtype (Submodule.ker_subtype W)
    have s1 : Submodule.span E (Set.range (fun j i => PositivityTheory.Rg.BcB.basisMat W i j : Fin (Module.finrank E W) → Fin n → E)) = W := by
      rw [tr, Set.range_comp, Submodule.span_image, (Module.finBasis E W).span_eq, Submodule.map_top,
        Submodule.range_subtype]
    refine ⟨_, PositivityTheory.Rg.BcB.basisMat W, (Submodule.finrank_le W).trans_eq (Module.finrank_fin_fun E), l1, s1, ?_⟩
    have h1 : degG x (PositivityTheory.Rg.BcB.basisMat W)
        = deg x (Submodule.span E (Set.range (PositivityTheory.Rg.BcB.basisMat W)ᵀ)) := hB E n _ x _ l1
    have h2 : Submodule.span E (Set.range (PositivityTheory.Rg.BcB.basisMat W)ᵀ) = W := s1
    rw [h1, h2]
  obtain ⟨sp, d1⟩ := sp
  set cols : Fin k → Fin n → E := fun j i => P i j with hcols
  set gcols : Fin k → Fin n → E := fun j i => (g.val * P) i j with hgcols
  have gtr : gcols = (Matrix.toLin' g.val) ∘ cols := by
    funext j i
    rfl
  have inj : Function.Injective (Matrix.toLin' g.val) := by
    intro a b hab
    have h := congrArg (fun v => (g⁻¹ : GL (Fin n) E).val *ᵥ v) hab
    simpa only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] using h
  have gli' : LinearIndependent E gcols := by
    rw [gtr]
    exact li'.map' _ (LinearMap.ker_eq_bot.mpr inj)
  have gsp : Submodule.span E (Set.range gcols) = img g W := by
    rw [gtr, Set.range_comp, Submodule.span_image, sp]
    rfl
  have li : LinearIndependent E Pᵀ := li'
  have gli : LinearIndependent E (g.val * P)ᵀ := gli'
  have d2 : deg x (img g W) = degG x (g.val * P) := by
    have h1 : degG x (g.val * P) = deg x (Submodule.span E (Set.range (g.val * P)ᵀ)) := hB E n (Fin k) x _ gli
    have h2 : Submodule.span E (Set.range (g.val * P)ᵀ) = img g W := gsp
    rw [h1, h2]
  set A : Matrix (Fin n) (Fin k) (Ad E) := (x⁻¹ : GA E n).val * P.map (algebraMap E (Ad E)) with hA
  set h : GA E n := x⁻¹ * ratGL E n g * x with hh
  have fr : (x⁻¹ : GA E n).val * (g.val * P).map (algebraMap E (Ad E)) = h.val * A := by
    have r : (ratGL E n g).val = g.val.map (algebraMap E (Ad E)) := rfl
    rw [hh, hA, Units.val_mul, Units.val_mul, r, Matrix.map_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc x.val, Units.mul_inv, Matrix.one_mul]
  obtain ⟨L, hL⟩ : ∃ L : Matrix (Fin k) (Fin n) E, L * P = 1 := by
    have hinj : Function.Injective (Matrix.toLin' P) := by
      have : Function.Injective P.mulVec := Matrix.mulVec_injective_iff.mpr li
      exact this
    obtain ⟨q, hq⟩ := (Matrix.toLin' P).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
    refine ⟨LinearMap.toMatrix' q, ?_⟩
    have := congrArg LinearMap.toMatrix' hq
    rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] at this
  have hY : (L.map (algebraMap E (Ad E)) * x.val) * A = 1 := by
    rw [hA, Matrix.mul_assoc, ← Matrix.mul_assoc x.val, Units.mul_inv, Matrix.one_mul, ← Matrix.map_mul, hL]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have co := aux_core hF hI hSz hFS hkn h A _ hY
  rw [← hc] at co
  have S0 : ∀ M : Matrix (Fin n) (Fin n) (Ad E), 0 ≤ logSizeM M := by
    intro M
    unfold PositivityTheory.Rg.BcB.logSizeM
    exact add_nonneg (Finset.sum_nonneg fun _ _ => Real.posLog_nonneg) (finsum_nonneg fun _ => Real.posLog_nonneg)
  have S1 : logSizeM h.val ≤ logSize h := le_add_of_nonneg_right (S0 _)
  have S2 : 0 ≤ logSize h := (S0 _).trans S1
  have bound : (n:ℝ) * c + n * logSizeM h.val ≤ ((n:ℝ) * c + n) * (1 + logSize h) := by
    have m1 : (n:ℝ) * logSizeM h.val ≤ n * logSize h := mul_le_mul_of_nonneg_left S1 (Nat.cast_nonneg _)
    have m2 : 0 ≤ (n:ℝ) * c * logSize h := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) c0) S2
    have m3 : (0:ℝ) ≤ n := Nat.cast_nonneg _
    nlinarith
  rw [d1, d2]
  unfold PositivityTheory.Rg.BcB.D1.degG
  rw [fr, ← hA]
  linarith

