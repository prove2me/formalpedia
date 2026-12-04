-- Prove2me | solution 1 for GeomRescale.lemma_3_12
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T10:44:31.050568+00:00
-- url     : https://prove2.me/submissions/eda4f12d-5b9c-4e8b-a8cf-85f99862c81c

import Mathlib
import Definitions.hex_4a.hex_2c.Def_NonmonotoneSubmod_Shared_Submodular
import Definitions.hex_bd.hex_ad.Def_GeomRescale_fR
import Definitions.hex_de.hex_fd.Def_GeomRescale_Ltwo
import Definitions.hex_0e.hex_79.Def_GeomRescale_Reachable
import Theorems.hex_03.hex_fd.Thm_GeomRescale_lemma_3_5

open NonmonotoneSubmod.Shared
open SchrijverSFM.Alg
open Matrix

lemma GR_prod_one_add {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    have h0 : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg (fun i _ => ha i)
    nlinarith [ha j]

lemma GR_det_one_add {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosSemidef) :
    1 + M.trace ≤ (1 + M).det := by
  have hH := hM.isHermitian
  set U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU : U * star U = 1 := Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2
  have hspec : M = U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star U := by
    have := hH.spectral_theorem
    simpa using this
  have h1 : 1 + M = U * diagonal (fun i => 1 + hH.eigenvalues i) * star U := by
    have : diagonal (fun i => 1 + hH.eigenvalues i) = 1 + diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
      ext i j; by_cases h : i = j <;> simp [diagonal, h, one_apply]
    rw [this, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU, ← hspec]
  have hdetU : U.det * (star U).det = 1 := by rw [← det_mul, hU, det_one]
  have hdet : (1 + M).det = ∏ i, (1 + hH.eigenvalues i) := by
    rw [h1, det_mul, det_mul, det_diagonal]
    linear_combination (∏ i, (1 + hH.eigenvalues i)) * hdetU
  rw [hdet, hH.trace_eq_sum_eigenvalues]
  simpa using GR_prod_one_add Finset.univ hH.eigenvalues (fun i => hM.eigenvalues_nonneg i)

open scoped MatrixOrder in
lemma GR_det_add {n : ℕ} (R P : Matrix (Fin n) (Fin n) ℝ) (hR : R.PosDef) (hP : P.PosSemidef) :
    R.det * (1 + (R⁻¹ * P).trace) ≤ (R + P).det := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hR.posSemidef.nonneg
  have hBu : IsUnit B.det := by
    have : R.det ≠ 0 := hR.det_pos.ne'
    rw [hB, det_mul] at this
    exact (isUnit_iff_ne_zero).2 (right_ne_zero_of_mul this)
  have hBi : B * B⁻¹ = 1 := mul_nonsing_inv B hBu
  have hBi' : B⁻¹ * B = 1 := nonsing_inv_mul B hBu
  have hsBi : star B * star B⁻¹ = 1 := by rw [← star_mul, hBi', star_one]
  have hsBi' : star B⁻¹ * star B = 1 := by rw [← star_mul, hBi, star_one]
  set M := star B⁻¹ * P * B⁻¹ with hMdef
  have hM : M.PosSemidef := by
    have := hP.conjTranspose_mul_mul_same B⁻¹
    simpa [hMdef, star_eq_conjTranspose] using this
  have hRP : R + P = star B * (1 + M) * B := by
    rw [hMdef, hB, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
    congr 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hsBi, Matrix.one_mul, Matrix.mul_assoc, hBi', Matrix.mul_one]
  have hRinv : R⁻¹ = B⁻¹ * star B⁻¹ := by
    rw [hB, Matrix.mul_inv_rev, star_eq_conjTranspose, star_eq_conjTranspose, conjTranspose_nonsing_inv]
  have htr : (R⁻¹ * P).trace = M.trace := by
    rw [hRinv, hMdef, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  rw [hRP, det_mul, det_mul, htr]
  have hdR : R.det = (star B).det * B.det := by rw [hB, det_mul]
  rw [hdR]
  have hpos : 0 ≤ (star B).det * B.det := hdR ▸ hR.det_pos.le
  calc (star B).det * B.det * (1 + M.trace) ≤ (star B).det * B.det * (1 + M).det :=
        mul_le_mul_of_nonneg_left (GR_det_one_add M hM) hpos
    _ = _ := by ring

lemma GR_list_psd {n : ℕ} (l : List (Matrix (Fin n) (Fin n) ℝ)) (h : ∀ M ∈ l, M.PosSemidef) :
    l.sum.PosSemidef := by
  induction l with
  | nil => simpa using (PosSemidef.zero : (0 : Matrix (Fin n) (Fin n) ℝ).PosSemidef)
  | cons M l ih =>
    rw [List.sum_cons]
    exact (h M (by simp)).add (ih (fun N hN => h N (by simp [hN])))

lemma GR_vmv_psd {n : ℕ} (g : Fin n → ℝ) : (vecMulVec g g).PosSemidef := by
  simpa using posSemidef_vecMulVec_self_star g

lemma GR_qnorm_sq {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef) (g : Fin n → ℝ)
    (hg : g ≠ 0) : 0 < GeomRescale.qnorm Q g ^ 2 ∧
      GeomRescale.qnorm Q g ^ 2 = g ⬝ᵥ (Q *ᵥ g) := by
  have hpos : 0 < g ⬝ᵥ (Q *ᵥ g) := by simpa using hQ.dotProduct_mulVec_pos hg
  have : GeomRescale.qnorm Q g ^ 2 = g ⬝ᵥ (Q *ᵥ g) := by
    unfold GeomRescale.qnorm GeomRescale.qdot; rw [Real.sq_sqrt hpos.le]
  exact ⟨this ▸ hpos, this⟩

lemma GR_trace_vmv {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) :
    (Q * vecMulVec g g).trace = g ⬝ᵥ (Q *ᵥ g) := by
  simp only [trace, diag, mul_apply, vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

lemma GR_trace_sum {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef)
    (data : List ((Fin n → ℝ) × ℝ)) (hnz : ∀ p ∈ data, p.1 ≠ 0) :
    (Q * (data.map (fun p => (p.2 / GeomRescale.qnorm Q p.1 ^ 2) • vecMulVec p.1 p.1)).sum).trace
      = (data.map Prod.snd).sum := by
  induction data with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons, List.sum_cons, Matrix.mul_add, trace_add, Matrix.mul_smul, trace_smul,
      GR_trace_vmv, ih (fun q hq => hnz q (by simp [hq])), List.map_cons, List.sum_cons]
    obtain ⟨h1, h2⟩ := GR_qnorm_sq Q hQ p.1 (hnz p (by simp))
    rw [smul_eq_mul, ← h2, div_mul_cancel₀ _ h1.ne']

lemma GR_upd {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) (v : GeomRescale.VN n)
    (hinv : ∀ p ∈ v.data, p.1 = 0 → v.y = 0) (hy : 0 < GeomRescale.qnorm Q v.y) :
    ∀ p ∈ (GeomRescale.vnUpdate Q g v).data, p.1 = 0 → (GeomRescale.vnUpdate Q g v).y = 0 := by
  have hy0 : v.y ≠ 0 := by
    rintro h; rw [h] at hy; simp [GeomRescale.qnorm, GeomRescale.qdot] at hy
  intro p hp hp0
  simp only [GeomRescale.vnUpdate, List.mem_append, List.mem_map, List.mem_singleton] at hp
  rcases hp with ⟨a, ha, rfl⟩ | rfl
  · exact absurd (hinv a ha hp0) hy0
  · simp only at hp0
    subst hp0
    have hq : 0 < GeomRescale.qdot Q v.y v.y := by
      unfold GeomRescale.qnorm at hy; exact Real.sqrt_pos.mp hy
    have hsq : GeomRescale.qnorm Q v.y ^ 2 = GeomRescale.qdot Q v.y v.y := by
      unfold GeomRescale.qnorm; rw [Real.sq_sqrt hq.le]
    simp only [GeomRescale.vnUpdate, GeomRescale.unitQ, smul_zero, sub_zero, hsq,
      div_self hq.ne']
    simp

lemma GR_vn_nz {n : ℕ} (f : Finset (Fin n) → ℤ) (Q : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ)
    (hε : 0 ≤ ε) (μ : ℤ) (W : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) (e o : ℕ)
    (v : GeomRescale.VN n)
    (hv : Relation.ReflTransGen (GeomRescale.VNStep f Q ε) (GeomRescale.vnStart f μ W Q σ e o) v) :
    ∀ p ∈ v.data, p.1 = 0 → v.y = 0 := by
  induction hv with
  | refl =>
    intro p hp hp0
    simp only [GeomRescale.vnStart, List.mem_singleton] at hp
    subst hp
    simp only at hp0
    simp [GeomRescale.vnStart, GeomRescale.unitQ, hp0]
  | tail _ hstep ih =>
    cases hstep with
    | plain σ' hq _ _ => exact GR_upd Q _ _ ih (lt_of_le_of_lt hε hq)
    | slide σ' W' hq _ _ _ => exact GR_upd Q _ _ ih (lt_of_le_of_lt hε hq)

def GRInv {n : ℕ} (f : Finset (Fin n) → ℤ) (s : GeomRescale.St n) : Prop :=
  s.R.PosDef ∧ s.Q = s.R⁻¹ ∧
    match s.mode with
    | .head => max 0 (-f Finset.univ) ≤ s.vn.μ ∧ f s.vn.W = -s.vn.μ
    | .inner => ∃ (μ0 : ℤ) (W0 : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) (e o : ℕ),
        max 0 (-f Finset.univ) ≤ μ0 ∧ f W0 = -μ0 ∧
        Relation.ReflTransGen (GeomRescale.VNStep f s.Q (GeomRescale.eps n))
          (GeomRescale.vnStart f μ0 W0 s.Q σ e o) s.vn
    | .afterCall => max 0 (-f Finset.univ) ≤ s.vn.μ ∧ f s.vn.W = -s.vn.μ ∧
        (∀ p ∈ s.vn.data, 0 ≤ p.2) ∧ (s.vn.data.map Prod.snd).sum = 1 ∧
        (∀ p ∈ s.vn.data, p.1 = 0 → s.vn.y = 0)
    | _ => True

lemma GR_eps_pos {n : ℕ} (hn : 1 ≤ n) : 0 < GeomRescale.eps n := by
  unfold GeomRescale.eps
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  positivity

lemma GR_rescaled_psd {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (data : List ((Fin n → ℝ) × ℝ))
    (hx : ∀ p ∈ data, 0 ≤ p.2) :
    (data.map (fun p => (p.2 / GeomRescale.qnorm Q p.1 ^ 2) • vecMulVec p.1 p.1)).sum.PosSemidef := by
  apply GR_list_psd
  intro M hM
  simp only [List.mem_map] at hM
  obtain ⟨p, hp, rfl⟩ := hM
  exact (GR_vmv_psd p.1).smul (div_nonneg (hx p hp) (sq_nonneg _))

lemma GR_step {n : ℕ} (hn : 1 ≤ n) (f : Finset (Fin n) → ℤ)
    (hsub : Submodular (GeomRescale.fR f)) (hf0 : f ∅ = 0) (Λ : ℝ) (s s' : GeomRescale.St n)
    (hstep : GeomRescale.Step f Λ s s') (hinv : GRInv f s) : GRInv f s' := by
  obtain ⟨hR, hQ, hm⟩ := hinv
  cases hstep with
  | start hmode =>
    refine ⟨hR, hQ, ?_⟩
    refine ⟨le_rfl, ?_⟩
    split_ifs with h
    · simp only; omega
    · simp only [hf0]; omega
  | finish hmode _ => exact ⟨hR, hQ, trivial⟩
  | call σ hmode _ =>
    rw [hmode] at hm
    exact ⟨hR, hQ, s.vn.μ, s.vn.W, σ, s.vn.evals, s.vn.ops, hm.1, hm.2, Relation.ReflTransGen.refl⟩
  | iterate v' hmode hv =>
    rw [hmode] at hm
    obtain ⟨μ0, W0, σ, e, o, h1, h2, hr⟩ := hm
    refine ⟨hR, hQ, ?_⟩
    dsimp only
    simp only [hmode]
    exact ⟨μ0, W0, σ, e, o, h1, h2, hr.tail hv⟩
  | exit hmode hq =>
    rw [hmode] at hm
    obtain ⟨μ0, W0, σ, e, o, h1, h2, hr⟩ := hm
    have hQpd : s.Q.PosDef := hQ ▸ hR.inv
    have hc := (GeomRescale.lemma_3_5 f hsub hf0 μ0 h1 W0 h2 s.Q hQpd (GeomRescale.eps n)
      (GR_eps_pos hn) σ e o).2.2 s.vn hr hq
    obtain ⟨c1, c2, _, c4, c5, _, _⟩ := hc
    have hnz := GR_vn_nz f s.Q (GeomRescale.eps n) (GR_eps_pos hn).le μ0 W0 σ e o s.vn hr
    exact ⟨hR, hQ, le_trans h1 c1, c2, c4, c5, hnz⟩
  | stop hmode _ => exact ⟨hR, hQ, trivial⟩
  | rescale hmode hy =>
    rw [hmode] at hm
    obtain ⟨h1, h2, h3, _, _⟩ := hm
    refine ⟨?_, rfl, h1, h2⟩
    unfold GeomRescale.rescaled
    exact (hR.add_posSemidef (GR_rescaled_psd s.Q s.vn.data h3)).smul
      (inv_pos.mpr (by have := GR_eps_pos hn; positivity))

lemma GR_reach {n : ℕ} (hn : 1 ≤ n) (f : Finset (Fin n) → ℤ)
    (hsub : Submodular (GeomRescale.fR f)) (hf0 : f ∅ = 0) (Λ : ℝ) (s : GeomRescale.St n)
    (hs : GeomRescale.Reachable f Λ s) : GRInv f s := by
  induction hs with
  | refl =>
    refine ⟨PosDef.one, ?_, trivial⟩
    simp [GeomRescale.init]
  | tail _ hst ih => exact GR_step hn f hsub hf0 Λ _ _ hst ih

lemma GR_growth {n : ℕ} (hn : 1 ≤ n) :
    (1 + GeomRescale.eps n) ^ (2 * n) ≤ 9 / 8 := by
  have hε := GR_eps_pos hn
  have hprod : (2 * n : ℕ) * GeomRescale.eps n = 1 / 10 := by
    unfold GeomRescale.eps
    have : (n : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      positivity
    push_cast; field_simp; ring
  calc (1 + GeomRescale.eps n) ^ (2 * n) ≤ Real.exp (GeomRescale.eps n) ^ (2 * n) :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (GeomRescale.eps n)]) _
    _ = Real.exp (1 / 10) := by rw [← Real.exp_nat_mul, hprod]
    _ ≤ 1 / (1 - 1 / 10) := Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
    _ ≤ 9 / 8 := by norm_num

theorem solution {n : ℕ} (hn : 1 ≤ n) (f : Finset (Fin n) → ℤ) (hsub : Submodular (GeomRescale.fR f))
    (hf0 : f ∅ = 0) (Λ : ℝ) (hΛ : GeomRescale.Ltwo (GeomRescale.fR f) ≤ Λ) (s s' : GeomRescale.St n)
    (hs : GeomRescale.Reachable f Λ s)
    (hstep : GeomRescale.Step f Λ s s') (hi : s'.i = s.i + 1) :
    (16 / 9 : ℝ) * s.R.det ≤ s'.R.det := by
  obtain ⟨hR, hQ, hm⟩ := GR_reach hn f hsub hf0 Λ s hs
  cases hstep with
  | start _ => simp at hi
  | finish _ _ => simp at hi
  | call _ _ _ => simp at hi
  | iterate _ _ _ => simp at hi
  | exit _ _ => simp at hi
  | stop _ _ => simp at hi
  | rescale hmode hy =>
    rw [hmode] at hm
    obtain ⟨_, _, h3, h4, h5⟩ := hm
    have hnz : ∀ p ∈ s.vn.data, p.1 ≠ 0 := fun p hp h0 => hy (h5 p hp h0)
    have hQpd : s.Q.PosDef := hQ ▸ hR.inv
    set P := (s.vn.data.map
      (fun p => (p.2 / GeomRescale.qnorm s.Q p.1 ^ 2) • vecMulVec p.1 p.1)).sum with hP
    have hPpsd : P.PosSemidef := GR_rescaled_psd s.Q s.vn.data h3
    have htr : (s.R⁻¹ * P).trace = 1 := by
      rw [← hQ, hP, GR_trace_sum s.Q hQpd s.vn.data hnz, h4]
    have hdet := GR_det_add s.R P hR hPpsd
    rw [htr] at hdet
    have hK := GR_growth hn
    have hKpos : 0 < (1 + GeomRescale.eps n) ^ (2 * n) := by
      have := GR_eps_pos hn; positivity
    have hRdet := hR.det_pos
    show (16 / 9 : ℝ) * s.R.det ≤ (GeomRescale.rescaled (GeomRescale.eps n) s.Q s.R s.vn.data).det
    unfold GeomRescale.rescaled
    rw [← hP, det_smul, Fintype.card_fin, inv_pow, ← pow_mul, le_inv_mul_iff₀ hKpos]
    nlinarith
