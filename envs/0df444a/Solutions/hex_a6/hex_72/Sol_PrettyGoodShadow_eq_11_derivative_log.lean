-- Prove2me | solution 1 for PrettyGoodShadow.eq_11_derivative_log
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-10T19:51:35.409374+00:00
-- url     : https://prove2.me/submissions/b64f4110-0750-474f-a4fc-e0bf68d0e8db

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic
import Definitions.hex_17.hex_18.Def_PrettyGoodShadow_divS
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Definitions.hex_63.hex_d5.Def_FuchsThesis_Holevo_phi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Definitions.hex_b1.hex_78.Def_FuchsThesis_Holevo_eigval
import Definitions.hex_45.hex_83.Def_FuchsThesis_Holevo_eigCoord
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity

set_option maxHeartbeats 1000000
section
open Matrix Unitary Polynomial PrettyGoodShadow
open scoped ComplexOrder MatrixOrder

private theorem log_add_orthogonal_projection {d : Type} [Fintype d] [DecidableEq d]
    (K Q : Matrix d d ℂ) (hK : K.IsHermitian) (hQ : Q.IsHermitian)
    (hQQ : Q*Q=Q) (hKQ : K*Q=0) (hQK : Q*K=0) :
    cfc Real.log (K+Q) = cfc Real.log K := by
  classical
  have hp (n : ℕ) : (K+Q)^(n+1) = K^(n+1) + Q := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        (K+Q)^(n+1+1) = (K^(n+1)+Q)*(K+Q) := by rw [pow_succ (K+Q) (n+1), ih]
        _ = K^(n+1+1) + Q := by
          have hn : K^(n+1)*Q=0 := by rw [pow_succ, mul_assoc,hKQ,mul_zero]
          rw [add_mul, mul_add, mul_add, hQK,hQQ,hn,add_zero,zero_add,← pow_succ]
  have hpoly (p : ℝ[X]) :
      aeval (K+Q) p = aeval K p + (p.eval 1 - p.eval 0) • Q := by
    induction p using Polynomial.induction_on' with
    | add p r hp hr =>
      rw [map_add,map_add,hp,hr,eval_add,eval_add,add_sub_add_comm,add_smul]
      abel
    | monomial n a =>
      cases n with
      | zero => simp
      | succ n =>
        simp only [aeval_monomial,eval_monomial,one_pow,zero_pow (by omega : n+1 ≠ 0),
          mul_one,mul_zero,sub_zero,hp,mul_add,Algebra.smul_def]
  let nodes : Finset ℝ := insert 0 (insert 1
    ((K.finite_real_spectrum).toFinset ∪ ((K+Q).finite_real_spectrum).toFinset))
  let p := Lagrange.interpolate nodes id Real.log
  have hpval (t : ℝ) (ht : t ∈ nodes) : p.eval t = Real.log t :=
    Lagrange.eval_interpolate_at_node Real.log (Set.injOn_id _) ht
  have hlogK : cfc p.eval K = cfc Real.log K :=
    cfc_congr fun t ht => hpval _ <| by simp [nodes, ht]
  have hlogKQ : cfc p.eval (K+Q) = cfc Real.log (K+Q) :=
    cfc_congr fun t ht => hpval _ <| by simp [nodes, ht]
  have hpzero := hpval 0 (by simp [nodes])
  have hpone := hpval 1 (by simp [nodes])
  rw [← hlogKQ, ← hlogK, cfc_polynomial p (K+Q) (hK.add hQ).isSelfAdjoint,
    cfc_polynomial p K hK.isSelfAdjoint,hpoly,hpone,hpzero,Real.log_one,Real.log_zero,sub_zero,
    zero_smul,add_zero]

private theorem log_support_regularization {d : Type} [Fintype d] [DecidableEq d]
    (S H : Matrix d d ℂ) (hS : S.PosSemidef) (hH : H.IsHermitian)
    (hsupp : suppProj S * H * suppProj S = H) :
    let P := suppProj S
    let Q := 1 - P
    P.IsHermitian ∧ P*P=P ∧ S*P=S ∧ P*S=S ∧ Q*H=0 ∧ H*Q=0 ∧
      (S+Q).PosDef ∧ (∀ u : ℝ, cfc Real.log (S+u•H+Q) = cfc Real.log (S+u•H)) := by
  classical
  let h := hS.isHermitian
  let T := conjStarAlgAut ℂ (Matrix d d ℂ) h.eigenvectorUnitary
  let e := h.eigenvalues
  let D : Matrix d d ℂ := diagonal fun i => (e i : ℂ)
  let J : Matrix d d ℂ := diagonal fun i => if e i = 0 then 0 else 1
  let P := suppProj S
  let Q := 1 - P
  have hD : S = T D := by
    simpa only [D,e,T, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using h.spectral_theorem
  have hJ : P = T J := by
    rw [show P = suppProj S from rfl,suppProj, h.cfc_eq,Matrix.IsHermitian.cfc]
    simp [J,e,T,Function.comp_def,apply_ite]
  have hJh : J.IsHermitian := by
    apply isHermitian_diagonal_of_self_adjoint
    funext i
    by_cases hi : e i = 0 <;> simp [hi]
  have hPh : P.IsHermitian := hJ ▸ hJh.isSelfAdjoint.map T
  have hPP : P*P=P := by
    rw [hJ,← map_mul]; congr 1
    simp only [J,diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : e i=0 <;> simp [hi]
  have hSP : S*P=S := by
    rw [hD,hJ,← map_mul]; congr 1
    simp only [D,J,diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : e i=0 <;> simp [hi]
  have hPS : P*S=S := by
    simpa only [conjTranspose_mul,hPh.eq,h.eq] using congrArg conjTranspose hSP
  have hPH : P*H=H := calc
    P*H = P*(P*H*P) := congrArg (P*·) hsupp.symm
    _ = P*H*P := by rw [← mul_assoc,← mul_assoc,hPP]
    _ = H := hsupp
  have hHP : H*P=H := by
    simpa only [conjTranspose_mul,hPh.eq,hH.eq] using congrArg conjTranspose hPH
  have hQH : Q*H=0 := by simp [Q,sub_mul,hPH]
  have hHQ : H*Q=0 := by simp [Q,mul_sub,hHP]
  have hSQ : S*Q=0 := by simp [Q,mul_sub,hSP]
  have hQS : Q*S=0 := by simp [Q,sub_mul,hPS]
  have hQQ : Q*Q=Q := by dsimp [Q]; simp [sub_mul,mul_sub,hPP]
  refine ⟨hPh,hPP,hSP,hPS,hQH,hHQ,?_,?_⟩
  · let g : d → ℂ := fun i => if e i = 0 then 1 else (e i : ℂ)
    have hg (i : d) : 0 < g i := by
      by_cases hi : e i=0
      · simp [g,hi]
      · have hp := lt_of_le_of_ne (hS.eigenvalues_nonneg i) (Ne.symm hi)
        simpa [g,hi] using (Complex.zero_lt_real.mpr hp)
    have hR : S+Q = T (diagonal g) := by
      change S + (1-P) = _
      rw [hD,hJ,← map_one T,← map_sub,← map_add]; congr 1
      ext i j
      by_cases hij : i=j
      · subst j
        by_cases hi : e i=0 <;> simp [g,D,J,hi]
      · simp [g,D,J,diagonal,hij]
    rw [hR]
    exact (Unitary.isUnit_coe.posDef_star_right_conjugate_iff).mpr (PosDef.diagonal hg)
  · intro u
    apply log_add_orthogonal_projection _ Q (h.add (hH.smul (IsSelfAdjoint.all u)))
        (isHermitian_one.sub hPh) hQQ
    · simp [add_mul,hSQ,hHQ]
    · simp [mul_add,hQS,hQH]
end


section
open Set Filter MeasureTheory
open scoped Topology

private theorem log_kernel_integral (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    IntegrableOn (fun t : ℝ => (x+t)⁻¹ * (y+t)⁻¹) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0 : ℝ), (x+t)⁻¹ * (y+t)⁻¹) = FuchsThesis.Holevo.phi x y := by
  let K := fun t : ℝ => (x+t)⁻¹ * (y+t)⁻¹
  have pos : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ K t := fun t ht =>
    mul_nonneg (inv_nonneg.mpr (hx.le.trans (le_add_of_nonneg_right ht.le)))
      (inv_nonneg.mpr (hy.le.trans (le_add_of_nonneg_right ht.le)))
  suffices h : ∃ F : ℝ → ℝ, (∀ t ∈ Ici (0 : ℝ), HasDerivAt F (K t) t) ∧
      Tendsto F atTop (𝓝 0) ∧ -F 0 = FuchsThesis.Holevo.phi x y by
    obtain ⟨F,hd,hl,hv⟩ := h
    refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd pos hl, ?_⟩
    change (∫ t in Ioi (0 : ℝ), K t) = _
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd pos hl, zero_sub,hv]
  by_cases hxy : x = y
  · subst y
    refine ⟨fun t => -(x+t)⁻¹, ?_, ?_, ?_⟩
    · intro t ht
      have hp := (add_pos_of_pos_of_nonneg hx ht).ne'
      convert! (((hasDerivAt_id t).const_add x).inv hp).neg using 1
      dsimp [K]
      field_simp
    · simpa using (tendsto_atTop_add_const_left atTop x tendsto_id).inv_tendsto_atTop.neg
    · simp [FuchsThesis.Holevo.phi, one_div]
  · let F := fun t : ℝ => (Real.log (x+t) - Real.log (y+t)) / (y-x)
    refine ⟨F, ?_, ?_, ?_⟩
    · intro t ht
      have hxt := (add_pos_of_pos_of_nonneg hx ht).ne'
      have hyt := (add_pos_of_pos_of_nonneg hy ht).ne'
      have hx' := ((hasDerivAt_id t).const_add x).log hxt
      have hy' := ((hasDerivAt_id t).const_add y).log hyt
      convert! (hx'.sub hy').div_const (y-x) using 1
      dsimp [K]
      field_simp [hxt,hyt,sub_ne_zero.mpr (Ne.symm hxy)]
      ring
    · have hat : Tendsto (fun t : ℝ => y+t) atTop atTop :=
        tendsto_atTop_add_const_left atTop y tendsto_id
      have hratio : Tendsto (fun t : ℝ => (x+t)/(y+t)) atTop (𝓝 1) := by
        have h := (hat.inv_tendsto_atTop.const_mul (x-y)).const_add 1
        have h' : Tendsto (fun t : ℝ => 1 + (x-y)*(y+t)⁻¹) atTop (𝓝 1) := by simpa using h
        apply h'.congr'
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        field_simp [(add_pos hy ht).ne']
        ring
      have hlog := ((Real.continuousAt_log one_ne_zero).tendsto.comp hratio).div_const (y-x)
      have hlog' : Tendsto (fun t : ℝ => Real.log ((x+t)/(y+t))/(y-x)) atTop (𝓝 0) := by
        simpa using hlog
      apply hlog'.congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      simp [F,Real.log_div (add_pos hx ht).ne' (add_pos hy ht).ne']
    · simp only [F,FuchsThesis.Holevo.phi,if_neg hxy,add_zero]
      rw [← neg_sub x y, div_neg, neg_neg]


open Matrix MeasureTheory FuchsThesis.Holevo PrettyGoodShadow
open scoped MatrixOrder ComplexOrder

private theorem integral_matrix_sandwich {d : Type} [Fintype d]
    (U V : Matrix d d ℂ) (N : ℝ → Matrix d d ℂ)
    (hi : ∀ j k, IntegrableOn (fun t => N t j k) (Set.Ioi (0 : ℝ))) (a b : d) :
    (∫ t in Set.Ioi (0 : ℝ), (U * N t * V) a b) =
      (U * (Matrix.of fun j k => ∫ t in Set.Ioi (0 : ℝ), N t j k) * V) a b := by
  classical
  simp only [Matrix.mul_apply, Matrix.of_apply]
  have hsum (k : d) : IntegrableOn (fun t => ∑ j, U a j * N t j k) (Set.Ioi (0 : ℝ)) :=
    integrable_finsetSum _ fun j _ => (hi j k).const_mul _
  rw [integral_finsetSum _ (fun k _ => (hsum k).mul_const (V k b))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_mul_const, integral_finsetSum _ (fun j _ => (hi j k).const_mul (U a j))]
  simp only [integral_const_mul]

private theorem divS_spectral {d : Type} [Fintype d] [DecidableEq d]
    (S H : Matrix d d ℂ) (hS : S.PosSemidef)
    :
    let U : Matrix d d ℂ := hS.isHermitian.eigenvectorUnitary
    divS S H = U * Matrix.of (fun j k => if eigval S j = 0 ∨ eigval S k = 0 then 0
      else (phi (eigval S j) (eigval S k) : ℂ) * eigCoord S H j k) * star U := by
  classical
  let U : Matrix d d ℂ := hS.isHermitian.eigenvectorUnitary
  let l := eigval S
  let C := eigCoord S H
  let r := fun (t : ℝ) (j : d) => if l j = 0 then 0 else (l j + t)⁻¹
  let D := fun t => diagonal fun j => (r t j : ℂ)
  let N := fun t => Matrix.of fun j k => ((r t j * r t k : ℝ) : ℂ) * C j k
  have hC : C = star U * H * U := by simp only [C, eigCoord, dif_pos hS.isHermitian, U]
  have hshift (t : ℝ) : shiftInv S t = U * D t * star U := by
    rw [shiftInv, hS.isHermitian.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    simp only [D, r, l, eigval, dif_pos hS.isHermitian, U, Function.comp_def]
    rfl
  have hN (t : ℝ) : D t * C * D t = N t := by
    ext j k
    simp only [D, N, mul_diagonal, diagonal_mul, Matrix.of_apply, Complex.ofReal_mul]
    ring
  have hconj (t : ℝ) : shiftInv S t * H * shiftInv S t = U * N t * star U := by
    rw [hshift, ← hN, hC]
    simp only [Matrix.mul_assoc]
  have hl (j : d) : 0 ≤ l j := by
    simpa only [l, eigval, dif_pos hS.isHermitian] using hS.eigenvalues_nonneg j
  have entry (j k : d) :
      IntegrableOn (fun t => N t j k) (Set.Ioi (0 : ℝ)) ∧
      (∫ t in Set.Ioi (0 : ℝ), N t j k) =
        if l j = 0 ∨ l k = 0 then 0 else (phi (l j) (l k) : ℂ) * C j k := by
    by_cases hj : l j = 0
    · simp [N, r, hj]
    by_cases hk : l k = 0
    · simp [N, r, hk]
    obtain ⟨hint, heq⟩ := log_kernel_integral (l j) (l k) (lt_of_le_of_ne (hl j) (Ne.symm hj))
      (lt_of_le_of_ne (hl k) (Ne.symm hk))
    simp only [N, r, Matrix.of_apply, hj, hk, if_false, or_self]
    refine ⟨(hint.ofReal (𝕜 := ℂ)).mul_const _, ?_⟩
    rw [integral_mul_const, integral_complex_ofReal, heq]
  ext a b
  change (∫ t in Set.Ioi (0 : ℝ), (shiftInv S t * H * shiftInv S t) a b) = _
  simp_rw [hconj]
  rw [integral_matrix_sandwich U (star U) N (fun j k => (entry j k).1)]
  simp only [fun j k => (entry j k).2, U, l, C]
end


section
open Matrix
open scoped MatrixOrder ComplexOrder

private theorem cfc_scalar_difference {d : Type} [Fintype d] [DecidableEq d]
    (B : Matrix d d ℂ) (hB : B.IsHermitian) (f : ℝ → ℝ) (x : ℝ) :
    (B - (x : ℂ) • 1) * cfc (dslope f x) B = cfc f B - ((f x : ℝ) : ℂ) • 1 := by
  have hc (g : ℝ → ℝ) : ContinuousOn g (spectrum ℝ B) := B.finite_real_spectrum.continuousOn g
  have hconst (k : ℝ) : cfc (fun _ : ℝ => k) B = (k : ℂ) • 1 := by
    rw [cfc_const k B hB.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
    exact RCLike.real_smul_eq_coe_smul (K := ℂ) _ _
  have hid : cfc (fun y : ℝ => y) B = B := cfc_id' ℝ B hB.isSelfAdjoint
  have hsub : cfc (fun y => y-x) B = B - (x : ℂ) • 1 := by
    rw [cfc_sub (fun y : ℝ => y) (fun _ => x) B (hc _) (hc _), hid, hconst]
  rw [← hsub, ← cfc_mul _ _ B (hc _) (hc _)]
  have hfun : (fun y : ℝ => (y-x) * dslope f x y) = fun y => f y - f x :=
    funext fun y => sub_smul_dslope f x y
  rw [hfun, cfc_sub f (fun _ => f x) B (hc _) (hc _), hconst]

private theorem cfc_diag_row {d : Type} [Fintype d] [DecidableEq d]
    (R U : Matrix d d ℂ) (r : d → ℝ) (f : ℝ → ℝ) (hU : U ∈ unitaryGroup d ℂ)
    (hR : R = U * diagonal (fun i => (r i : ℂ)) * star U) :
    star U * cfc f R = diagonal (fun i => (f (r i) : ℂ)) * star U := by
  have hdiag : (diagonal fun i => (r i : ℂ)).IsHermitian :=
    isHermitian_diagonal_iff.mpr fun i => by simp [IsSelfAdjoint]
  have hhR : R.IsHermitian := hR ▸ isHermitian_mul_mul_conjTranspose U hdiag
  have hW : star U * R = diagonal (fun i => (r i : ℂ)) * star U := by
    rw [hR, ← mul_assoc, ← mul_assoc, mem_unitaryGroup_iff'.mp hU, one_mul]
  ext i j
  let T := cfc (dslope f (r i)) R
  have he := congrArg (fun X : Matrix d d ℂ => (star U * X) i j)
    (cfc_scalar_difference R hhR f (r i))
  change (star U * ((R - (r i : ℂ) • 1) * T)) i j = _ at he
  simp only [← Matrix.mul_assoc, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    mul_one, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hW] at he
  rw [Matrix.mul_assoc (diagonal _), diagonal_mul] at he
  rw [diagonal_mul]
  exact sub_eq_zero.mp (by simpa using he.symm)

private theorem cfc_of_unitary_diag {d : Type} [Fintype d] [DecidableEq d]
    (R U : Matrix d d ℂ) (r : d → ℝ) (f : ℝ → ℝ) (hU : U ∈ unitaryGroup d ℂ)
    (hR : R = U * diagonal (fun i => (r i : ℂ)) * star U) :
    cfc f R = U * diagonal (fun i => (f (r i) : ℂ)) * star U := by
  have hu := congrArg (U * ·) (cfc_diag_row R U r f hU hR)
  simpa only [← Matrix.mul_assoc, mem_unitaryGroup_iff.mp hU, one_mul] using hu

private theorem cfc_difference_entry {d : Type} [Fintype d] [DecidableEq d]
    (B R U : Matrix d d ℂ) (r : d → ℝ) (f : ℝ → ℝ) (hB : B.IsHermitian)
    (hU : U ∈ unitaryGroup d ℂ)
    (hR : R = U * diagonal (fun i => (r i : ℂ)) * star U) (i j : d) :
    (star U * (cfc f B - cfc f R)) i j =
      (star U * (B - R) * cfc (dslope f (r i)) B) i j := by
  have hW : star U * R = diagonal (fun i => (r i : ℂ)) * star U := by
    rw [hR, ← mul_assoc, ← mul_assoc, mem_unitaryGroup_iff'.mp hU, one_mul]
  have hrow := cfc_diag_row R U r f hU hR
  have he := congrArg (fun X : Matrix d d ℂ => (star U * X) i j)
    (cfc_scalar_difference B hB f (r i))
  simp only [← Matrix.mul_assoc, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    mul_one, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at he
  simpa only [mul_sub, sub_mul, Matrix.sub_apply, hW, hrow, Matrix.mul_assoc (diagonal _),
    diagonal_mul] using he.symm
end


section
open Matrix Filter Set
open scoped Topology Matrix.Norms.L2Operator

private theorem log_regular_deriv {d : Type} [Fintype d] [DecidableEq d]
    (R H U : Matrix d d ℂ) (r : d → ℝ) (hRherm : R.IsHermitian) (hH : H.IsHermitian)
    (hRunit : IsUnit R) (hr : ∀ i, r i ≠ 0) (hU : U ∈ unitaryGroup d ℂ)
    (hd : R = U * diagonal (fun i => (r i : ℂ)) * star U) (a b : d) :
    HasDerivAt (fun u : ℝ => cfc Real.log (R + u • H) a b)
      ((U * Matrix.of (fun i j => ((dslope Real.log (r i) (r j) : ℝ) : ℂ) *
          (star U * H * U) i j) * star U) a b) 0 := by
  classical
  let B := fun u : ℝ => R + u • H
  let g := fun i => dslope Real.log (r i)
  let N : Matrix d d ℂ := Matrix.of fun i j => (g i (r j) : ℂ) * (star U * H * U) i j
  have hB : Continuous B := by dsimp [B]; fun_prop
  have herm u : (B u).IsHermitian := hRherm.add (hH.smul (IsSelfAdjoint.all u))
  let T := {u : ℝ | IsUnit (B u)}
  have hT : IsOpen T := Units.isOpen.preimage hB
  have hT0 : 0 ∈ T := by simpa [T,B] using hRunit
  have hc (i : d) : ContinuousAt (fun u => cfc (g i) (B u)) 0 := by
    have hs : IsOpen ({0}ᶜ : Set ℝ) := isOpen_compl_singleton
    have hg : ContinuousOn (g i) ({0}ᶜ : Set ℝ) :=
      (continuousOn_dslope (hs.mem_nhds (hr i))).mpr
        ⟨Real.continuousOn_log, Real.differentiableAt_log (hr i)⟩
    apply ContinuousOn.continuousAt (s := T) _ (hT.mem_nhds hT0)
    apply ContinuousOn.cfc_of_mem_nhdsSet (s := ({0}ᶜ : Set ℝ)) (g i) _ hB.continuousOn
      (fun u _ => (herm u).isSelfAdjoint) hg
    apply hs.mem_nhdsSet.mpr
    intro z hz
    rcases mem_iUnion.mp hz with ⟨u, hu⟩
    rcases mem_iUnion.mp hu with ⟨hut, hz⟩
    exact (Set.subset_compl_singleton_iff.mpr (spectrum.zero_notMem ℝ (show IsUnit (B u) from hut))) hz
  have row (i j : d) : HasDerivAt (fun u => (star U * cfc Real.log (B u)) i j)
      ((N * star U) i j) 0 := by
    have hf (u : ℝ) : (star U * cfc Real.log (B u)) i j -
        (star U * cfc Real.log (B 0)) i j =
        u • (star U * H * cfc (g i) (B u)) i j := by
      have h := cfc_difference_entry (B u) R U r Real.log (herm u) hU hd i j
      simpa only [B, zero_smul, add_zero, Matrix.mul_sub, Matrix.sub_apply,
        add_sub_cancel_left, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, g] using h
    have hval : (star U * H * cfc (g i) (B 0)) i j = (N * star U) i j := by
      rw [show B 0 = R by simp [B], cfc_of_unitary_diag R U r (g i) hU hd]
      simp only [← Matrix.mul_assoc]
      simp only [Matrix.mul_apply, N, Matrix.of_apply, Matrix.diagonal_apply]
      simp [mul_comm, mul_left_comm]
    rw [← hval, hasDerivAt_iff_tendsto_slope]
    have hc' : ContinuousAt (fun u => (star U * H * cfc (g i) (B u)) i j) 0 := by
      fun_prop (disch := assumption)
    apply (hc'.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ 0)
    rw [slope_def_module, sub_zero, hf, inv_smul_smul₀ hu]
  have hleft : U * star U = 1 := Unitary.mul_star_self_of_mem hU
  have finalDeriv : HasDerivAt (fun u => (U * (star U * cfc Real.log (B u))) a b)
      ((U * (N * star U)) a b) 0 := by
    simp only [Matrix.mul_apply (M := U)]
    exact HasDerivAt.fun_sum (fun k _ => (row k b).const_mul (U a k))
  simpa only [← Matrix.mul_assoc, hleft, one_mul, N, g, B] using finalDeriv
end


section
open Matrix Unitary FuchsThesis.Holevo PrettyGoodShadow
open scoped MatrixOrder ComplexOrder

private theorem log_from_regular {d : Type} [Fintype d] [DecidableEq d]
    (regular : ∀ (R H U : Matrix d d ℂ) (r : d → ℝ), R.IsHermitian → H.IsHermitian → IsUnit R →
      (∀ i, r i ≠ 0) → U ∈ unitaryGroup d ℂ →
      R = U * diagonal (fun i => (r i : ℂ)) * star U → ∀ (a b : d),
      HasDerivAt (fun u : ℝ => cfc Real.log (R + u • H) a b)
        ((U * Matrix.of (fun i j => ((dslope Real.log (r i) (r j) : ℝ) : ℂ) *
            (star U * H * U) i j) * star U) a b) 0)
    (S H : Matrix d d ℂ) (hS : S.PosSemidef) (hH : H.IsHermitian)
    (hsupp : suppProj S * H * suppProj S = H) (a b : d) :
    HasDerivAt (fun u : ℝ => cfc Real.log (S + u • H) a b) (divS S H a b) 0 := by
  classical
  let h := hS.isHermitian
  let U : Matrix d d ℂ := h.eigenvectorUnitary
  let T := conjStarAlgAut ℂ (Matrix d d ℂ) h.eigenvectorUnitary
  let l := eigval S
  let D : Matrix d d ℂ := diagonal fun i => (l i : ℂ)
  let J : Matrix d d ℂ := diagonal fun i => if l i = 0 then 0 else 1
  let P := suppProj S
  let Q := 1 - P
  let r : d → ℝ := fun i => if l i = 0 then 1 else l i
  let K := eigCoord S H
  have hK : T.symm H = K := by simp only [T, K, eigCoord, dif_pos h, conjStarAlgAut_symm_apply]
  have hHK : H = T K := by rw [← hK, T.apply_symm_apply]
  have hD : S = T D := by
    simpa only [D, l, eigval, dif_pos h, T, Function.comp_def, RCLike.ofReal_eq_complex_ofReal]
      using h.spectral_theorem
  have hJ : P = T J := by
    rw [show P = suppProj S from rfl, suppProj, h.cfc_eq, Matrix.IsHermitian.cfc]
    simp [T, J, l, eigval, h, Function.comp_def, apply_ite]
  have hR : S + Q = T (diagonal fun i => (r i : ℂ)) := by
    change S + (1-P) = _
    rw [hD,hJ,← map_one T,← map_sub,← map_add]
    apply congrArg T
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : l i=0 <;> simp [r,D,J,hi]
    · simp [D,J,r,diagonal,Matrix.one_apply,hij]
  have hr (i : d) : r i ≠ 0 := by by_cases hi : l i = 0 <;> simp [r,hi]
  have hsupport : J * K * J = K := by
    have z : P * H * P = H := hsupp
    rw [hJ, hHK, ← map_mul, ← map_mul] at z
    exact T.injective z
  have hzero (i j : d) (hz : l i = 0 ∨ l j = 0) : K i j = 0 := by
    have hh := congrFun (congrFun hsupport i) j
    rcases hz with hi | hj
    · simpa [J, Matrix.mul_diagonal, Matrix.diagonal_mul, hi] using hh.symm
    · simpa [J, Matrix.mul_diagonal, Matrix.diagonal_mul, hj] using hh.symm
  have dsphi (x y : ℝ) : dslope Real.log x y = phi x y := by
    by_cases he : x = y
    · subst y; simp [phi, Real.deriv_log]
    · rw [dslope_of_ne _ (Ne.symm he), slope_def_field, phi, if_neg he]
      rw [← neg_sub (Real.log x) (Real.log y), ← neg_sub x y, neg_div_neg_eq]
  have hKU : star U * H * U = K := by simpa only [T, U, conjStarAlgAut_symm_apply] using hK
  have hmat : Matrix.of (fun i j => ((dslope Real.log (r i) (r j) : ℝ) : ℂ) * (star U * H * U) i j) =
      Matrix.of (fun i j => if l i = 0 ∨ l j = 0 then 0 else (phi (l i) (l j) : ℂ) * K i j) := by
    rw [hKU]
    ext i j
    by_cases hij : l i = 0 ∨ l j = 0
    · simp [hij, hzero i j hij]
    · obtain ⟨hi,hj⟩ := not_or.mp hij
      simp [r,hi,hj,dsphi]
  have hd := divS_spectral S H hS
  change divS S H = U * Matrix.of (fun i j => if l i = 0 ∨ l j = 0 then 0
      else (phi (l i) (l j) : ℂ) * K i j) * star U at hd
  obtain ⟨_, _, _, _, _, _, hpos, hlog⟩ := log_support_regularization S H hS hH hsupp
  have ha := regular (S+Q) H U r hpos.isHermitian hH hpos.isUnit hr h.eigenvectorUnitary.prop hR a b
  rw [hmat, ← hd] at ha
  apply ha.congr_of_eventuallyEq
  filter_upwards with u
  change (cfc Real.log (S+u•H)) a b = (cfc Real.log (S+Q+u•H)) a b
  simpa only [add_right_comm S Q (u•H)] using congrFun (congrFun (hlog u).symm a) b
end

open Matrix PrettyGoodShadow
open scoped ComplexOrder

theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (S H : Matrix ι ι ℂ)
    (hS : S.PosSemidef) (hH : H.IsHermitian) (hsupp : suppProj S * H * suppProj S = H) (a b : ι) :
    HasDerivAt (fun u : ℝ => (cfc Real.log (S + u • H)) a b) ((divS S H) a b) 0 :=
  log_from_regular log_regular_deriv S H hS hH hsupp a b
