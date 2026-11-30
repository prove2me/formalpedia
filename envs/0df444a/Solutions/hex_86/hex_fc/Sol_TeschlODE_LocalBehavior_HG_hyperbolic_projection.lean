-- Prove2me | solution 1 for TeschlODE.LocalBehavior.HG.hyperbolic_projection
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T09:22:10.486479+00:00
-- url     : https://prove2.me/submissions/5d0febee-f1bb-4e8c-ba4d-34670ec28e79

import Mathlib
import Definitions.hex_4d.hex_81.Def_TeschlODE_LocalBehavior_eigenvalues

namespace HGScratch

open NormedSpace Filter Topology Module

noncomputable def toCLMc (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →+* ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) where
  toFun M := LinearMap.toContinuousLinearMap (Matrix.toLin' M)
  map_one' := by ext; simp
  map_mul' M N := by ext; simp [Matrix.toLin'_mul]
  map_zero' := by ext; simp
  map_add' M N := by ext; simp

theorem toCLMc_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    toCLMc n M x = M.mulVec x := rfl

theorem continuous_toCLMc (n : ℕ) : Continuous (toCLMc n) := by
  let L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) :=
    { toFun := toCLMc n
      map_add' := map_add _
      map_smul' := fun c M => by ext; simp [toCLMc_apply, Matrix.smul_mulVec] }
  exact L.continuous_of_finiteDimensional

set_option backward.isDefEq.respectTransparency false in
open scoped Matrix.Norms.Operator in
theorem exp_map_ofReal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (exp A).map (fun r : ℝ => (r : ℂ)) = exp (A.map (fun r : ℝ => (r : ℂ))) := by
  have h := map_exp (Complex.ofRealHom.mapMatrix : Matrix (Fin n) (Fin n) ℝ →+* _)
    (Continuous.matrix_map continuous_id Complex.continuous_ofReal) A
  exact h

set_option backward.isDefEq.respectTransparency false in
open scoped Matrix.Norms.Operator in
theorem exp_mulVec_eq_c {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (t : ℂ) (x : Fin n → ℂ) :
    (exp (t • A)).mulVec x = exp (t • toCLMc n A) x := by
  have h := map_exp (toCLMc n) (continuous_toCLMc n) (t • A)
  have h2 : toCLMc n (t • A) = t • toCLMc n A := by
    ext; simp [toCLMc_apply, Matrix.smul_mulVec]
  rw [← toCLMc_apply, h, h2]

/-- complexification of the real flow -/
theorem ofReal_exp_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (y : Fin n → ℝ) :
    (fun i => (((exp (t • A)).mulVec y i : ℝ) : ℂ)) =
      exp ((t : ℂ) • toCLMc n (A.map (fun r : ℝ => (r : ℂ)))) (fun i => (y i : ℂ)) := by
  rw [← exp_mulVec_eq_c]
  have : ((t : ℂ) • A.map (fun r : ℝ => (r : ℂ))) = (t • A).map (fun r : ℝ => (r : ℂ)) := by
    ext i j; simp
  rw [this, ← exp_map_ofReal]
  ext i
  simp [Matrix.mulVec, dotProduct]

section Nil
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

theorem exp_add_comm_c {x y : V →L[ℂ] V} (hxy : Commute x y) : exp (x + y) = exp x * exp y :=
  exp_add_of_commute_of_mem_ball (𝕂 := ℂ) hxy
    ((expSeries_radius_eq_top ℂ (V →L[ℂ] V)).symm ▸ edist_lt_top _ _)
    ((expSeries_radius_eq_top ℂ (V →L[ℂ] V)).symm ▸ edist_lt_top _ _)

theorem exp_smul_apply_of_pow_eq_zero (N : V →L[ℂ] V) (v : V) (k : ℕ) (hk : (N ^ k) v = 0)
    (t : ℂ) :
    exp (t • N) v = ∑ j ∈ Finset.range k, (((j.factorial : ℂ)⁻¹ * t ^ j) • (N ^ j) v) := by
  have hs := (exp_series_hasSum_exp' (𝕂 := ℂ) (t • N)).mapL (ContinuousLinearMap.apply ℂ V v)
  simp only [ContinuousLinearMap.apply_apply] at hs
  have hf : ∀ j, ((j.factorial : ℂ)⁻¹ • (t • N) ^ j) v = (((j.factorial : ℂ)⁻¹ * t ^ j) • (N ^ j) v) := by
    intro j
    rw [smul_pow, smul_smul, IsSMulApply.smul_apply]
  simp only [hf] at hs
  refine hs.unique (hasSum_sum_of_ne_finset_zero fun j hj => ?_)
  rw [Finset.mem_range, not_lt] at hj
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [show N ^ (k + m) = N ^ m * N ^ k by rw [← pow_add, add_comm], mul_apply_eq_comp,
    hk, map_zero, smul_zero]

theorem tendsto_exp_smul_apply_of_mem_maxGen (B : V →L[ℂ] V) (μ : ℂ) (hμ : μ.re < 0) (v : V)
    (hv : v ∈ Module.End.maxGenEigenspace (B : Module.End ℂ V) μ) :
    Tendsto (fun t : ℝ => exp ((t : ℂ) • B) v) atTop (𝓝 0) := by
  rw [Module.End.mem_maxGenEigenspace] at hv
  obtain ⟨k, hk⟩ := hv
  set N : V →L[ℂ] V := B - μ • 1 with hN
  have hNk : (N ^ k) v = 0 := by
    have : ((N : Module.End ℂ V) ^ k) v = 0 := by
      convert hk using 3; simp [hN]
    rwa [← ContinuousLinearMap.toLinearMap_pow] at this
  have hexp : ∀ t : ℝ, exp ((t : ℂ) • B) v =
      ∑ j ∈ Finset.range k, ((Complex.exp ((t : ℂ) * μ) * ((j.factorial : ℂ)⁻¹ * (t : ℂ) ^ j)) •
        (N ^ j) v) := by
    intro t
    have hB : (t : ℂ) • B = algebraMap ℂ (V →L[ℂ] V) ((t : ℂ) * μ) + (t : ℂ) • N := by
      rw [hN, Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul]; abel
    rw [hB, exp_add_comm_c (Algebra.commute_algebraMap_left _ _), ← algebraMap_exp_comm,
      ← Complex.exp_eq_exp_ℂ, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      IsSMulApply.smul_apply, exp_smul_apply_of_pow_eq_zero N v k hNk, Finset.smul_sum]
    simp only [smul_smul]
  simp only [hexp]
  rw [show (0 : V) = ∑ j ∈ Finset.range k, (0 : ℂ) • (N ^ j) v by simp]
  refine tendsto_finsetSum _ fun j _ => Tendsto.smul_const ?_ _
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hc : 0 < -μ.re := by linarith
  have key : ∀ t : ℝ, 0 ≤ t → ‖Complex.exp ((t : ℂ) * μ) * ((j.factorial : ℂ)⁻¹ * (t : ℂ) ^ j)‖ =
      (j.factorial : ℝ)⁻¹ * ((-μ.re)⁻¹ ^ j * ((-μ.re * t) ^ j * Real.exp (-(-μ.re * t)))) := by
    intro t ht
    rw [norm_mul, norm_mul, Complex.norm_exp, norm_inv, norm_pow, Complex.norm_real,
      Complex.norm_natCast, Real.norm_eq_abs, abs_of_nonneg ht]
    have : ((t : ℂ) * μ).re = t * μ.re := by simp
    rw [this, show Real.exp (t * μ.re) = Real.exp (-(-μ.re * t)) by ring_nf,
      ← mul_assoc ((-μ.re)⁻¹ ^ j), ← mul_pow, ← mul_assoc ((-μ.re)⁻¹), inv_mul_cancel₀ hc.ne',
      one_mul]
    ring
  have hlim : Tendsto (fun t : ℝ => (j.factorial : ℝ)⁻¹ * ((-μ.re)⁻¹ ^ j *
      ((-μ.re * t) ^ j * Real.exp (-(-μ.re * t))))) atTop (𝓝 0) := by
    have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp
      (tendsto_id.const_mul_atTop hc)
    simpa using (this.const_mul ((-μ.re)⁻¹ ^ j)).const_mul (j.factorial : ℝ)⁻¹
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact (key t ht).symm

end Nil
local notation "Vc" n => (Fin n → ℂ)

/-- complexified matrix as endomorphism -/
noncomputable abbrev Ac {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : End ℂ (Fin n → ℂ) :=
  Matrix.toLin' (A.map (fun r : ℝ => (r : ℂ)))

noncomputable def Ws {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (S : Set ℂ) :
    Submodule ℂ (Fin n → ℂ) :=
  ⨆ μ ∈ S, (Ac A).maxGenEigenspace μ

theorem Ac_star {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℂ) :
    Ac A (star v) = star (Ac A v) := by
  ext i
  simp [Ac, Matrix.mulVec, dotProduct, Matrix.toLin'_apply]

theorem pow_sub_star {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (μ : ℂ) (k : ℕ) (v : Fin n → ℂ) :
    ((Ac A - (starRingEnd ℂ μ) • 1) ^ k) (star v) = star (((Ac A - μ • 1) ^ k) v) := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, pow_succ, Module.End.mul_apply]
    have : (Ac A - (starRingEnd ℂ μ) • 1) (star v) = star ((Ac A - μ • 1) v) := by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, Ac_star]
      ext i; simp
    rw [this, ih]

theorem star_mem_Ws {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (S : Set ℂ)
    (hS : ∀ μ ∈ S, starRingEnd ℂ μ ∈ S) (v : Fin n → ℂ) (hv : v ∈ Ws A S) :
    star v ∈ Ws A S := by
  let T : Submodule ℂ (Fin n → ℂ) :=
    { carrier := {v | star v ∈ Ws A S}
      add_mem' := fun {a b} ha hb => by simpa [star_add] using add_mem ha hb
      zero_mem' := by simp
      smul_mem' := fun c v hv => by
        simp only [Set.mem_setOf_eq, star_smul] at hv ⊢
        exact Submodule.smul_mem _ _ hv }
  have : Ws A S ≤ T := by
    refine iSup₂_le fun μ hμ w hw => ?_
    show star w ∈ Ws A S
    rw [Module.End.mem_maxGenEigenspace] at hw
    obtain ⟨k, hk⟩ := hw
    refine Submodule.mem_iSup_of_mem (starRingEnd ℂ μ) (Submodule.mem_iSup_of_mem (hS μ hμ) ?_)
    rw [Module.End.mem_maxGenEigenspace]
    exact ⟨k, by rw [pow_sub_star, hk, star_zero]⟩
  exact this hv

theorem Ac_mem_Ws {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (S : Set ℂ) (v : Fin n → ℂ)
    (hv : v ∈ Ws A S) : Ac A v ∈ Ws A S := by
  have : Ws A S ≤ (Ws A S).comap (Ac A) := by
    refine iSup₂_le fun μ hμ w hw => ?_
    simp only [Submodule.mem_comap]
    exact Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ
      (Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl _) μ hw))
  exact this hv

theorem isCompl_Ws {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hhyp : ∀ z, (Ac A).HasEigenvalue z → z.re ≠ 0) :
    IsCompl (Ws A {z | z.re < 0}) (Ws A {z | 0 < z.re}) := by
  constructor
  · rw [disjoint_iff_inf_le]
    refine ((Module.End.independent_maxGenEigenspace (Ac A)).disjoint_biSup_biSup ?_).le_bot
    rw [Set.disjoint_left]; intro z h1 h2; simp only [Set.mem_setOf_eq] at h1 h2; linarith
  · rw [codisjoint_iff, eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top (Ac A)]
    refine iSup_le fun μ => ?_
    rcases lt_trichotomy μ.re 0 with h | h | h
    · exact le_sup_of_le_left (le_iSup₂ (f := fun μ (_ : μ ∈ {z : ℂ | z.re < 0}) =>
        (Ac A).maxGenEigenspace μ) μ h)
    · have : (Ac A).maxGenEigenspace μ = ⊥ := by
        by_contra hne
        have h1 : (Ac A).HasUnifEigenvalue μ ⊤ := hne
        rw [Module.End.hasUnifEigenvalue_iff_hasUnifEigenvalue_one (by simp)] at h1
        exact hhyp μ h1 h
      rw [this]; exact bot_le
    · exact le_sup_of_le_right (le_iSup₂ (f := fun μ (_ : μ ∈ {z : ℂ | 0 < z.re}) =>
        (Ac A).maxGenEigenspace μ) μ h)


/-- coordinatewise complexification -/
def ofR {n : ℕ} (x : Fin n → ℝ) : Fin n → ℂ := fun i => (x i : ℂ)

theorem ofR_injective {n : ℕ} : Function.Injective (@ofR n) := fun x y h => by
  funext i; exact Complex.ofReal_injective (congrFun h i)

theorem ofR_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    ofR (A.mulVec x) = Ac A (ofR x) := by
  ext i; simp [ofR, Ac, Matrix.mulVec, dotProduct, Matrix.toLin'_apply]

theorem ofR_add {n : ℕ} (x y : Fin n → ℝ) : ofR (x + y) = ofR x + ofR y := by
  ext; simp [ofR]

theorem ofR_smul {n : ℕ} (c : ℝ) (x : Fin n → ℝ) : ofR (c • x) = (c : ℂ) • ofR x := by
  ext; simp [ofR]

theorem proj_add_eq {E : Type*} [AddCommGroup E] [Module ℂ E] {p q : Submodule ℂ E}
    (h : IsCompl p q) {a b : E} (ha : a ∈ p) (hb : b ∈ q) : p.projection q h (a + b) = a := by
  rw [map_add, Submodule.projection_apply_of_mem_left h ha,
    (Submodule.projection_apply_eq_zero_iff h).2 hb, add_zero]

theorem tendsto_of_mem_Ws {n : ℕ} (B : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) (S : Set ℂ)
    (hS : ∀ μ ∈ S, μ.re < 0) (v : Fin n → ℂ)
    (hv : v ∈ ⨆ μ ∈ S, Module.End.maxGenEigenspace (B : End ℂ (Fin n → ℂ)) μ) :
    Tendsto (fun t : ℝ => exp ((t : ℂ) • B) v) atTop (𝓝 0) := by
  let T : Submodule ℂ (Fin n → ℂ) :=
    { carrier := {v | Tendsto (fun t : ℝ => exp ((t : ℂ) • B) v) atTop (𝓝 0)}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢
        simpa using ha.add hb
      zero_mem' := by simp
      smul_mem' := fun c v hv => by
        simp only [Set.mem_ofPred_eq, map_smul] at hv ⊢
        simpa using hv.const_smul c }
  have : (⨆ μ ∈ S, Module.End.maxGenEigenspace (B : End ℂ (Fin n → ℂ)) μ) ≤ T :=
    iSup₂_le fun μ hμ w hw => tendsto_exp_smul_apply_of_mem_maxGen B μ (hS μ hμ) w hw
  exact this hv

theorem re_ofR_tendsto {n : ℕ} (f : ℝ → Fin n → ℝ)
    (hf : Tendsto (fun t => ofR (f t)) atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  have hc : Continuous (fun v : Fin n → ℂ => fun i => (v i).re) :=
    continuous_pi fun i => Complex.continuous_re.comp (continuous_apply i)
  have := (hc.tendsto 0).comp hf
  convert this using 1
  · funext t; ext i; simp [ofR]
  · congr 1

theorem mul_apply_eq_mulVec {n : ℕ} (M P : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (M * P) i j = (M.mulVec (P.mulVec (Pi.single j 1))) i := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one]; rfl

theorem matrix_tendsto_of_cols {n : ℕ} (F : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ j, Tendsto (fun t => (F t).mulVec (Pi.single j 1)) atTop (𝓝 0)) :
    Tendsto F atTop (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  have := (tendsto_pi_nhds.1 (h j)) i
  simp only [Matrix.mulVec_single_one, Matrix.transpose_apply] at this
  simpa using this

theorem ofR_exp_mulVec' {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (y : Fin n → ℝ) :
    ofR ((exp (t • A)).mulVec y) =
      exp ((t : ℂ) • toCLMc n (A.map (fun r : ℝ => (r : ℂ)))) (ofR y) :=
  ofReal_exp_mulVec A t y

theorem neg_pow_apply' {n : ℕ} (X : End ℂ (Fin n → ℂ)) (k : ℕ) (v : Fin n → ℂ) :
    ((-X) ^ k) v = (-1 : ℂ) ^ k • (X ^ k) v := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, LinearMap.neg_apply, map_neg, ih, pow_succ,
      pow_succ X, Module.End.mul_apply]
    simp [smul_neg, mul_smul]

theorem maxGen_neg_le {n : ℕ} (B : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) (μ : ℂ) :
    Module.End.maxGenEigenspace (B : End ℂ (Fin n → ℂ)) μ ≤
      Module.End.maxGenEigenspace ((-B : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) : End ℂ (Fin n → ℂ)) (-μ) := by
  intro v hv
  rw [Module.End.mem_maxGenEigenspace] at hv ⊢
  obtain ⟨k, hk⟩ := hv
  refine ⟨k, ?_⟩
  have : ((((-B : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) : End ℂ (Fin n → ℂ))) - (-μ) • 1) =
      -((B : End ℂ (Fin n → ℂ)) - μ • 1) := by
    ext w; simp; abel
  rw [this, neg_pow_apply', hk, smul_zero]

end HGScratch

open HGScratch NormedSpace Filter Topology Module in
theorem solution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hhyp : ∀ z ∈ TeschlODE.LocalBehavior.eigenvalues A, z.re ≠ 0) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, P * P = P ∧ P * A = A * P ∧
      Filter.Tendsto (fun t : ℝ => NormedSpace.exp (t • A) * P) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t : ℝ => NormedSpace.exp (-t • A) * (1 - P)) Filter.atTop (nhds 0) := by
  have hc := isCompl_Ws A (fun z hz => hhyp z hz)
  set Ss := Ws A {z | z.re < 0}
  set Su := Ws A {z | 0 < z.re}
  set π := Ss.projection Su hc
  have hπmem : ∀ v, π v ∈ Ss := fun v => Submodule.projection_apply_mem hc v
  have hπsub : ∀ v, v - π v ∈ Su := fun v => Submodule.sub_projection_mem hc v
  -- the projection of a real vector is real
  have hreal : ∀ x : Fin n → ℝ, star (π (ofR x)) = π (ofR x) := by
    intro x
    have hs : star (ofR x) = ofR x := by ext i; simp [ofR]
    have e : ofR x = star (π (ofR x)) + star (ofR x - π (ofR x)) := by
      rw [← star_add, add_sub_cancel, hs]
    have h1 := proj_add_eq hc
      (star_mem_Ws A _ (fun μ hμ => by simpa using hμ) _ (hπmem (ofR x)))
      (star_mem_Ws A _ (fun μ hμ => by simpa using hμ) _ (hπsub (ofR x)))
    rw [← e] at h1
    exact h1.symm
  let Pl : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun x i => (π (ofR x) i).re
      map_add' := fun x y => by
        ext i; simp only [ofR_add, map_add, Pi.add_apply, Complex.add_re]
      map_smul' := fun c x => by
        ext i; simp only [ofR_smul, map_smul, Pi.smul_apply, smul_eq_mul, Complex.re_ofReal_mul,
          RingHom.id_apply] }
  have hPl : ∀ x, ofR (Pl x) = π (ofR x) := by
    intro x; ext i
    have := congrFun (hreal x) i
    simp only [Pi.star_apply, RCLike.star_def] at this
    apply Complex.ext
    · simp [ofR, Pl]
    · simp only [ofR, Pl, LinearMap.coe_mk, AddHom.coe_mk, Complex.ofReal_im]
      have h2 := congrArg Complex.im this
      simp at h2; linarith
  have hcomm : ∀ v, π (Ac A v) = Ac A (π v) := by
    intro v
    have e : Ac A v = Ac A (π v) + Ac A (v - π v) := by rw [← map_add, add_sub_cancel]
    rw [e]
    exact proj_add_eq hc (Ac_mem_Ws A _ _ (hπmem v)) (Ac_mem_Ws A _ _ (hπsub v))
  refine ⟨LinearMap.toMatrix' Pl, ?_, ?_, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp]
    congr 1
    refine LinearMap.ext fun x => ?_
    apply ofR_injective
    simp only [LinearMap.comp_apply, hPl]
    exact Submodule.projection_apply_of_mem_left hc (hπmem _)
  · have : LinearMap.toMatrix' (Pl ∘ₗ Matrix.toLin' A) =
        LinearMap.toMatrix' (Matrix.toLin' A ∘ₗ Pl) := by
      congr 1
      refine LinearMap.ext fun x => ?_
      apply ofR_injective
      simp only [LinearMap.comp_apply, hPl, Matrix.toLin'_apply, ofR_mulVec]
      exact hcomm _
    simpa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin'] using this
  · refine matrix_tendsto_of_cols _ fun j => ?_
    simp only [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    apply re_ofR_tendsto
    simp only [ofR_exp_mulVec']
    exact tendsto_of_mem_Ws (toCLMc n (A.map (fun r : ℝ => (r : ℂ)))) {z | z.re < 0}
      (fun μ h => h) _ (by rw [hPl]; exact hπmem _)
  · refine matrix_tendsto_of_cols _ fun j => ?_
    simp only [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      LinearMap.toMatrix'_mulVec]
    apply re_ofR_tendsto
    simp only [ofR_exp_mulVec']
    set B := toCLMc n (A.map (fun r : ℝ => (r : ℂ)))
    have hB : ∀ t : ℝ, (((-t : ℝ)) : ℂ) • B = (t : ℂ) • (-B) := fun t => by
      ext w; simp
    simp only [hB]
    have hmem : ofR (Pi.single j 1 - Pl (Pi.single j 1)) ∈
        ⨆ μ ∈ {z : ℂ | z.re < 0}, Module.End.maxGenEigenspace
          ((-B : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) : End ℂ (Fin n → ℂ)) μ := by
      have h1 : ofR (Pi.single j 1 - Pl (Pi.single j 1)) ∈ Su := by
        have : ofR (Pi.single j 1 - Pl (Pi.single j 1)) =
            ofR (Pi.single j 1) - π (ofR (Pi.single j 1)) := by
          rw [← hPl]; ext i; simp [ofR]
        rw [this]; exact hπsub _
      refine (iSup₂_le fun μ hμ => ?_ : Su ≤ _) h1
      refine (maxGen_neg_le B μ).trans ?_
      exact le_iSup₂ (f := fun μ (_ : μ ∈ {z : ℂ | z.re < 0}) => Module.End.maxGenEigenspace
          ((-B : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) : End ℂ (Fin n → ℂ)) μ) (-μ)
          (by simp only [Set.mem_ofPred_eq, Complex.neg_re] at hμ ⊢; linarith)
    exact tendsto_of_mem_Ws (-B) {z | z.re < 0} (fun μ h => h) _ hmem

