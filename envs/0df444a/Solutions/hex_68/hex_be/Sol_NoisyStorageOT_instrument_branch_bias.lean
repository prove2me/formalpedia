-- Prove2me | solution 1 for NoisyStorageOT.instrument_branch_bias
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T18:54:19.018468+00:00
-- url     : https://prove2.me/submissions/2a58dfb2-f3af-424f-a337-bc647c3c5d85

import Definitions.hex_9e.hex_4c.Def_NoisyStorageOT_Depolarizing

open NoisyStorageOT Matrix
open scoped ComplexOrder Kronecker
noncomputable section
private abbrev Qub := Matrix (Fin 2) (Fin 2) ℂ

-- Diagonalizing the signed signal bounds the advantage of every binary readout.
private theorem readout_bound (H B C : Qub) (hH : H.IsHermitian)
    (hB : B.PosSemidef) (hC : C.PosSemidef) (hs : B+C=1) :
    |((B-C)*H).trace.re| ≤ |hH.eigenvalues 0| + |hH.eigenvalues 1| := by
  let U : Qub := hH.eigenvectorUnitary
  let b (i : Fin 2) := (Uᴴ*B*U) i i
  let c (i : Fin 2) := (Uᴴ*C*U) i i
  have unit : Uᴴ * U = 1 := Unitary.coe_star_mul_self _
  have diag (i : Fin 2) : b i + c i = 1 := by
    change (Uᴴ*B*U + Uᴴ*C*U) i i = _
    rw [← Matrix.add_mul, ← Matrix.mul_add, hs, mul_one,unit,Matrix.one_apply_eq]
  have dif (i : Fin 2) : |(b i).re - (c i).re| ≤ 1 := by
    have p := (RCLike.nonneg_iff.mp ((hB.conjTranspose_mul_mul_same U).diag_nonneg (i := i))).1
    have q := (RCLike.nonneg_iff.mp ((hC.conjTranspose_mul_mul_same U).diag_nonneg (i := i))).1
    change 0 ≤ (b i).re at p
    change 0 ≤ (c i).re at q
    have e := congrArg Complex.re (diag i)
    simp only [Complex.add_re,Complex.one_re] at e
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have expansion : ((B-C)*H).trace.re =
      ((b 0).re-(c 0).re)*hH.eigenvalues 0 + ((b 1).re-(c 1).re)*hH.eigenvalues 1 := by
    conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
    change ((B-C)*(U * diagonal _ * Uᴴ)).trace.re = _
    rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, ← Matrix.mul_assoc]
    simp [Matrix.trace,Fin.sum_univ_two, Matrix.mul_sub, Matrix.sub_mul, b,c]
    ring
  rw [expansion]
  apply (abs_add_le ..).trans
  simp only [abs_mul]
  exact add_le_add (by simpa using mul_le_mul_of_nonneg_right (dif 0) (abs_nonneg (hH.eigenvalues 0)))
    (by simpa using mul_le_mul_of_nonneg_right (dif 1) (abs_nonneg (hH.eigenvalues 1)))

private def effect (A : Qub) := Aᴴ*A
private def mass (A : Qub) := (effect A).trace.re
private def axis : Basis → Qub := fun b => bb84 false b - bb84 true b
private def component (A : Qub) (b : Basis) := ((effect A) * axis b).trace.re
private def signal (A : Qub) (b : Basis) := A * axis b * Aᴴ

private theorem axis_data (b : Basis) : (axis b).IsHermitian ∧ (axis b).det = -1 := by
  cases b <;> constructor
  all_goals first
    | (ext i j; fin_cases i <;> fin_cases j <;> norm_num [axis,bb84])
    | norm_num [axis,bb84,Matrix.det_fin_two]

private theorem mass_ge (A : Qub) : 0 ≤ mass A :=
  (RCLike.nonneg_iff.mp (posSemidef_conjTranspose_mul_self A).trace_nonneg).1

-- The missing Bloch coordinate contributes a nonnegative square.
private theorem disk (A : Qub) :
    component A .plus ^ 2 + component A .cross ^ 2 + 4*(effect A).det.re ≤ (mass A)^2 := by
  let E := effect A
  have hE : E.IsHermitian := (posSemidef_conjTranspose_mul_self A).isHermitian
  have h (i j : Fin 2) := hE.apply i j
  have d0 := congrArg Complex.im (h 0 0)
  have d1 := congrArg Complex.im (h 1 1)
  have hre := congrArg Complex.re (h 0 1)
  have him := congrArg Complex.im (h 0 1)
  change ((E * axis .plus).trace.re)^2 + ((E * axis .cross).trace.re)^2 + 4*E.det.re ≤ E.trace.re^2
  simp [Matrix.trace,Matrix.det_fin_two,Matrix.mul_apply,axis,bb84,Fin.sum_univ_two,
    Complex.mul_re] at d0 d1 hre him ⊢
  have im0 : (E 0 0).im = 0 := by linarith
  have im1 : (E 1 1).im = 0 := by linarith
  rw [im0,im1,hre,← him]
  norm_num
  nlinarith [sq_nonneg (E 1 0).im]

private theorem depol_trace (r : ℝ) (A : Qub) : (depol r A).trace = A.trace := by
  simp [depol,Matrix.trace_smul,Matrix.trace_one]; ring

private theorem spread (r : ℝ) (A : Qub) :
    (depol r A).trace^2 - 4*(depol r A).det =
    (r:ℂ)^2 * (A.trace^2 - 4*A.det) := by
  rw [depol_trace]
  simp [depol, Matrix.det_fin_two,Matrix.trace,Fin.sum_univ_two]
  ring

private theorem signal_spec (A : Qub) (b : Basis) :
    (signal A b).IsHermitian ∧ (signal A b).trace.re = component A b ∧
      (signal A b).det = -(effect A).det := by
  refine ⟨?_,congrArg Complex.re (Matrix.trace_mul_cycle ..),?_⟩
  · change (A * axis b * Aᴴ)ᴴ = A * axis b * Aᴴ
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,(axis_data b).1.eq,Matrix.mul_assoc]
  · simp [signal,effect,Matrix.det_mul,(axis_data b).2]; ring

private theorem depol_herm (r : ℝ) {A : Qub} (h : A.IsHermitian) : (depol r A).IsHermitian := by
  have e : star A.trace = A.trace := by
    rw [← Matrix.trace_conjTranspose, h.eq]
  apply IsHermitian.add
  · exact h.smul (by simp [IsSelfAdjoint])
  · apply IsHermitian.smul _ (by simp [IsSelfAdjoint])
    exact (Matrix.isHermitian_one).smul (by simp [IsSelfAdjoint,e])

private noncomputable def coord (A : Qub) (b : Basis) := component A b / mass A

private theorem raw_disk (A : Qub) (b : Basis) :
    component A b ^ 2 + component A b.other ^ 2 + 4*(effect A).det.re ≤ mass A ^ 2 := by
  cases b
  · exact disk A
  · simpa [Basis.other,add_comm (component A .cross ^ 2)] using disk A

private theorem det_ge (A : Qub) : 0 ≤ (effect A).det.re :=
  (RCLike.nonneg_iff.mp (posSemidef_conjTranspose_mul_self A).det_nonneg).1

private theorem scale_coord (A : Qub) (b : Basis) : mass A * coord A b = component A b := by
  rcases eq_or_ne (mass A) 0 with h|h
  · have d := raw_disk A b
    rw [h] at d ⊢
    nlinarith [sq_nonneg (component A b.other),det_ge A, sq_nonneg (component A b)]
  · dsimp [coord]; field_simp

private theorem coord_disk (A : Qub) : coord A .cross^2 + coord A .plus^2 ≤ 1 := by
  rcases eq_or_lt_of_le (mass_ge A) with h|h
  · simp [coord,← h]
  · dsimp [coord]
    rw [div_pow,div_pow,← add_div,div_le_iff₀ (sq_pos_of_pos h)]
    linarith [disk A,det_ge A]

private theorem branch_bound (r : ℝ) (hr : 0 ≤ r) (A B C : Qub) (b : Basis)
    (hB : B.PosSemidef) (hC : C.PosSemidef) (hs : B+C=1) :
    |((B-C)*depol r (signal A b)).trace.re| ≤
      mass A * max |coord A b| (r*Real.sqrt (1-(coord A b.other)^2)) := by
  let H := depol r (signal A b)
  obtain ⟨hSig,htr,hdet⟩ := signal_spec A b
  have hH : H.IsHermitian := depol_herm r hSig
  let l := hH.eigenvalues 0
  let m := hH.eigenvalues 1
  have tr0 := hH.trace_eq_sum_eigenvalues
  have det0 := hH.det_eq_prod_eigenvalues
  simp only [Fin.sum_univ_two,Fin.prod_univ_two] at tr0 det0
  change H.trace = (l:ℂ)+m at tr0
  change H.det = (l:ℂ)*m at det0
  have s : l+m = component A b := by
    rw [← htr, ← depol_trace r]
    exact (congrArg Complex.re tr0).symm
  have sp : (l-m)^2 = r^2 * ((component A b)^2+4*(effect A).det.re) := by
    have e := spread r (signal A b)
    change H.trace^2-4*H.det = _ at e
    have trS : (signal A b).trace = (l:ℂ)+m := (depol_trace r _).symm.trans tr0
    rw [tr0,det0,trS,hdet] at e
    rw [← s]
    have er := congrArg Complex.re e
    simp [Complex.mul_re,Complex.mul_im,pow_two] at er
    linarith only [er]
  have hd := raw_disk A b
  have hw := mass_ge A
  have scale := scale_coord A b.other
  have d := coord_disk A
  have range : 0 ≤ 1-(coord A b.other)^2 := by
    cases b <;> simp only [Basis.other] <;> nlinarith [sq_nonneg (coord A .cross), sq_nonneg (coord A .plus)]
  have diff : |l-m| ≤ mass A * (r*Real.sqrt (1-(coord A b.other)^2)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,sp,mul_pow,mul_pow,Real.sq_sqrt range]
    have h : (component A b)^2+4*(effect A).det.re ≤ mass A^2*(1-(coord A b.other)^2) := by
      rw [← scale] at hd
      nlinarith only [hd]
    nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg r)]
  have sum : |l+m| = mass A * |coord A b| := by
    rw [s,← scale_coord A b,abs_mul,abs_of_nonneg hw]
  apply (readout_bound H B C hH hB hC hs).trans
  change |l|+|m| ≤ _
  rw [mul_max_of_nonneg _ _ hw]
  cases le_total 0 l with
  | inl hl =>
    rcases le_total 0 m with hm|hm
    · rw [abs_of_nonneg hl,abs_of_nonneg hm]
      exact (le_abs_self _).trans (sum.trans_le (le_max_left _ _))
    · rw [abs_of_nonneg hl,abs_of_nonpos hm,← sub_eq_add_neg]
      exact (le_abs_self _).trans (diff.trans (le_max_right _ _))
  | inr hl =>
    rcases le_total 0 m with hm|hm
    · rw [abs_of_nonpos hl,abs_of_nonneg hm]
      have e := (neg_le_abs (l-m)).trans (diff.trans (le_max_right (mass A * |coord A b|) _))
      linarith
    · rw [abs_of_nonpos hl,abs_of_nonpos hm,← neg_add]
      exact (neg_le_abs _).trans (sum.trans_le (le_max_left _ _))

private theorem depol_sub (r : ℝ) (X Y : Qub) : depol r (X-Y) = depol r X - depol r Y := by
  simp [depol,smul_sub,sub_div,sub_smul]; abel

private theorem depol_sum {J : Type} [Fintype J] (r : ℝ) (X : J → Qub) :
    depol r (∑ j,X j) = ∑ j,depol r (X j) := by
  simp [depol,Finset.smul_sum,Matrix.trace_sum,Finset.sum_div,Finset.sum_smul,Finset.sum_add_distrib]

private def output (r : ℝ) (A : Qub) (h : Bool) (b : Basis) := depol r (A * bb84 h b * Aᴴ)

private theorem branch_score (r : ℝ) (hr : 0 ≤ r) (A B C : Qub) (b : Basis)
    (hB : B.PosSemidef) (hC : C.PosSemidef) (hs : B+C=1) :
    |(B*output r A false b).trace.re + (C*output r A true b).trace.re| ≤
      mass A / 2 * (1+max |coord A b| (r*Real.sqrt (1-(coord A b.other)^2))) := by
  let X := output r A false b
  let Y := output r A true b
  have hsum : bb84 false b + bb84 true b = 1 := by
    ext i j; cases b <;> fin_cases i <;> fin_cases j <;> norm_num [bb84,Matrix.one_apply]
  have total : X.trace.re + Y.trace.re = mass A := by
    dsimp [X,Y,output,mass,effect]
    rw [depol_trace,depol_trace,← Complex.add_re,← Matrix.trace_add,← Matrix.add_mul,
      ← Matrix.mul_add,hsum,mul_one,Matrix.trace_mul_comm]
  have sd : depol r (signal A b) = X-Y := by
    simp only [X,Y,output,signal,axis,Matrix.mul_sub,Matrix.sub_mul,depol_sub]
  have ed : (B*X).trace.re + (C*Y).trace.re =
      (mass A + ((B-C)*depol r (signal A b)).trace.re)/2 := by
    have sumX := congrArg (fun N : Qub => (N*X).trace.re) hs
    have sumY := congrArg (fun N : Qub => (N*Y).trace.re) hs
    simp only [Matrix.add_mul,Matrix.trace_add,Complex.add_re,one_mul] at sumX sumY
    rw [sd]
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.trace_sub,Complex.sub_re]
    linarith
  change |(B*X).trace.re + (C*Y).trace.re| ≤ _
  rw [ed,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h := abs_add_le (mass A) (((B-C)*depol r (signal A b)).trace.re)
  rw [abs_of_nonneg (mass_ge A)] at h
  linarith only [h,branch_bound r hr A B C b hB hC hs]

private def block {K : Type} (M : Matrix (K × Fin 2) (K × Fin 2) ℂ) (k : K) : Qub :=
  M.submatrix (Prod.mk k) (Prod.mk k)

private theorem flag_eval {K : Type} [Fintype K] [DecidableEq K]
    (M : Matrix (K × Fin 2) (K × Fin 2) ℂ) (k : K) (X : Qub) :
    (M * ((cproj k) ⊗ₖ X)).trace = (block M k * X).trace := by
  classical
  simp [Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    cproj, block, mul_ite, ite_mul, Finset.sum_ite_irrel]
  rw [Finset.sum_eq_single k]
  · simp
  · intro a _ ha; simp [ha]
  · simp

private theorem score_expand {K J : Type} [Fintype K] [DecidableEq K] [Fintype J] (r : ℝ)
    (A : K → J → Qub) (M : Bool → Matrix (K × Fin 2) (K × Fin 2) ℂ) (b : Basis) :
    (∑ h : Bool, (M h * ((1/2 : ℂ) • depolAttack r A (bb84 h b))).trace.re) =
    (∑ k, ∑ j, ((block (M false) k * output r (A k j) false b).trace.re +
                 (block (M true) k * output r (A k j) true b).trace.re))/2 := by
  have atom (h : Bool) : (M h * depolAttack r A (bb84 h b)).trace.re =
       ∑ k, ∑ j, (block (M h) k * output r (A k j) h b).trace.re := by
    simp only [depolAttack, Finset.mul_sum,Matrix.trace_sum,Complex.re_sum,flag_eval,
      instrBranch,depol_sum,output]
  simp [Matrix.trace_smul,Complex.mul_re,atom,Finset.sum_add_distrib]
  ring

theorem solution (r : ℝ) (hr0 : 0 ≤ r) (_hr1 : r ≤ 1)
    {K J : Type} [Fintype K] [DecidableEq K] [Fintype J]
    (A : K → J → Matrix (Fin 2) (Fin 2) ℂ) (hA : IsInstrument A) :
    ∃ w x z : K → J → ℝ, (∀ k j, 0 ≤ w k j) ∧ (∑ k, ∑ j, w k j) = 1 ∧
      (∀ k j, (x k j)^2 + (z k j)^2 ≤ 1) ∧
      ∀ M : Bool → Matrix (K × Fin 2) (K × Fin 2) ℂ, IsPOVM M →
        (|(∑ h : Bool, ((M h) * ((1/2 : ℂ) • depolAttack r A (bb84 h .plus))).trace.re)| ≤
          (1 + ∑ k, ∑ j, w k j * max |z k j| (r * Real.sqrt (1-(x k j)^2)))/2) ∧
        (|(∑ h : Bool, ((M h) * ((1/2 : ℂ) • depolAttack r A (bb84 h .cross))).trace.re)| ≤
          (1 + ∑ k, ∑ j, w k j * max |x k j| (r * Real.sqrt (1-(z k j)^2)))/2) := by
  classical
  let w := fun k j => mass (A k j)/2
  have hn : (∑ k, ∑ j, w k j) = 1 := by
    have h := congrArg (fun N : Qub => N.trace.re) hA
    change (∑ k, ∑ j, (A k j)ᴴ * A k j).trace.re = (1 : Qub).trace.re at h
    simp only [Matrix.trace_sum,Complex.re_sum,Matrix.trace_one,Fintype.card_fin,Complex.natCast_re] at h
    simp only [w,mass,effect,← Finset.sum_div]
    rw [h]; norm_num
  refine ⟨w,fun k j => coord (A k j) .cross,fun k j => coord (A k j) .plus,
    fun k j => div_nonneg (mass_ge _) (by norm_num),hn,fun k j => coord_disk _,?_⟩
  intro M hM
  have hs (k : K) : block (M false) k + block (M true) k = 1 := by
    have e := hM.2
    simp only [Fintype.sum_bool] at e
    ext i j
    have t := congrFun (congrFun e (k,i)) (k,j)
    simpa [block,Matrix.one_apply,add_comm] using t
  have bound (b : Basis) :
      |∑ h : Bool, (M h * ((1/2 : ℂ) • depolAttack r A (bb84 h b))).trace.re| ≤
        (1 + ∑ k, ∑ j, w k j * max |coord (A k j) b|
          (r * Real.sqrt (1 - (coord (A k j) b.other)^2)))/2 := by
    rw [score_expand,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    let bias := fun k j => max |coord (A k j) b| (r*Real.sqrt (1-(coord (A k j) b.other)^2))
    calc
      _ ≤ ∑ k, |∑ j, ((block (M false) k * output r (A k j) false b).trace.re +
           (block (M true) k * output r (A k j) true b).trace.re)| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ k, ∑ j, w k j*(1+bias k j) := by
        apply Finset.sum_le_sum; intro k _
        apply (Finset.abs_sum_le_sum_abs ..).trans
        exact Finset.sum_le_sum fun j _ => branch_score r hr0 (A k j) _ _ b
          ((hM.1 false).submatrix (Prod.mk k)) ((hM.1 true).submatrix (Prod.mk k)) (hs k)
      _ = _ := by simp only [mul_add,mul_one,Finset.sum_add_distrib,hn,bias]
  exact ⟨bound .plus,bound .cross⟩
