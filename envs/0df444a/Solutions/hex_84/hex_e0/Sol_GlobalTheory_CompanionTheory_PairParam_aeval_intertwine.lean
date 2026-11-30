-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PairParam.aeval_intertwine
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:36:01.881769+00:00
-- url     : https://prove2.me/submissions/c9b1c669-eecd-48ed-b0d2-033260f6707a

import Definitions.hex_7d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CharpolyBlockAndInvariantUnderStabilizerNilradic
import Definitions.hex_ef.hex_e9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AevalIntertwining
import Definitions.hex_e2.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImgEqOfInvariant
import Definitions.hex_fc.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwCentPreservesFlag
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Mathlib
import Mathlib.Tactic
import Theorems.hex_a1.hex_5c.Thm_UpperTheory_Reformulated_B_AevalIntertwining_aeval_intertwine
set_option maxHeartbeats 1000000

section
open Polynomial

section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem aux_inter {M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] (φ : M →ₗ[K] N)
    (f : Module.End K M) (f' : Module.End K N) (h : ∀ x, φ (f x) = f' (φ x)) (p : K[X]) (x : M) :
    φ (aeval f p x) = aeval f' p (φ x) := by
  have pw : ∀ (n : ℕ) (x : M), φ ((f ^ n) x) = (f' ^ n) (φ x) := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih => intro x; rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, h]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hp, hq]
  | monomial n c =>
    rw [aeval_monomial, aeval_monomial, Module.End.mul_apply, Module.End.mul_apply,
      Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul, pw]

theorem aux_mem (f : Module.End K V) (W : Submodule K V) (hW : ∀ x ∈ W, f x ∈ W) (p : K[X]) {w : V} (hw : w ∈ W) :
    aeval f p w ∈ W := by
  have h := aux_inter W.subtype (f.restrict hW) f (fun x => rfl) p ⟨w, hw⟩
  have h' : ((aeval (f.restrict hW) p ⟨w, hw⟩ : W) : V) = aeval f p w := h
  rw [← h']; exact (aeval (f.restrict hW) p ⟨w, hw⟩).2

theorem aux_mapQ (f : Module.End K V) (W : Submodule K V) (hW : ∀ x ∈ W, f x ∈ W) (p : K[X]) (v : V) :
    aeval (W.mapQ W f (fun x hx => hW x hx) : Module.End K (V ⧸ W)) p (W.mkQ v) = W.mkQ (aeval f p v) :=
  (aux_inter W.mkQ f (W.mapQ W f (fun x hx => hW x hx)) (fun x => rfl) p v).symm

theorem aux_deg {M : Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M] (g : Module.End K M) :
    (minpoly K g).natDegree ≤ Module.finrank K M := by
  have h := minpoly.dvd K g (LinearMap.aeval_self_charpoly g)
  have := Polynomial.natDegree_le_of_dvd h (LinearMap.charpoly_monic g).ne_zero
  rwa [LinearMap.charpoly_natDegree] at this

theorem aux_mat_dvd {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n K) :
    M.charpoly ∣ (minpoly K M) ^ (Fintype.card n) := by
  set A : Matrix n n K[X] := Matrix.scalar n (X : K[X]) with hA
  set φ : Matrix n n K →+* Matrix n n K[X] := (C : K →+* K[X]).mapMatrix with hφ
  set B : Matrix n n K[X] := φ M with hB
  set m := minpoly K M with hm
  have hcomm : Commute A B := Matrix.scalar_commute _ (fun r => Commute.all _ _) B
  have hsum : ∀ N : ℕ, m.natDegree < N →
      ∑ k ∈ Finset.range N, (Matrix.scalar n (C (m.coeff k)) : Matrix n n K[X]) * B ^ k = 0 := by
    intro N hN
    have h0 : aeval M m = 0 := minpoly.aeval K M
    rw [aeval_eq_sum_range' hN] at h0
    have h1 := congrArg φ h0
    rw [map_sum, map_zero] at h1
    rw [← h1]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Algebra.smul_def, map_mul, map_pow]
    congr 1
    ext i j
    simp [hφ, Matrix.algebraMap_matrix_apply, Matrix.diagonal_apply, apply_ite]
  have hsc : (Matrix.scalar n m : Matrix n n K[X])
      = ∑ k ∈ Finset.range (m.natDegree + 1), (Matrix.scalar n (C (m.coeff k)) : Matrix n n K[X]) * A ^ k := by
    conv_lhs => rw [m.as_sum_range_C_mul_X_pow]
    rw [map_sum]
    exact Finset.sum_congr rfl (fun k _ => by rw [map_mul, map_pow])
  have hdiv : (Matrix.scalar n m : Matrix n n K[X])
      = ∑ k ∈ Finset.range (m.natDegree + 1), (Matrix.scalar n (C (m.coeff k)) : Matrix n n K[X]) * (A ^ k - B ^ k) := by
    rw [hsc]
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hsum _ (Nat.lt_succ_self _), sub_zero]
  have hfac : ∃ Q : Matrix n n K[X], (Matrix.scalar n m : Matrix n n K[X]) = (A - B) * Q := by
    refine ⟨∑ k ∈ Finset.range (m.natDegree + 1), (Matrix.scalar n (C (m.coeff k)) : Matrix n n K[X]) *
        ∑ i ∈ Finset.range k, A ^ i * B ^ (k - 1 - i), ?_⟩
    rw [hdiv, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hc : Commute (A - B) (Matrix.scalar n (C (m.coeff k)) : Matrix n n K[X]) :=
      (Matrix.scalar_commute _ (fun r => Commute.all _ _) _).symm
    rw [← mul_assoc, hc.eq, mul_assoc, hcomm.mul_geom_sum₂]
  obtain ⟨Q, hQ⟩ := hfac
  have hdet := congrArg Matrix.det hQ
  rw [Matrix.det_mul] at hdet
  have h1 : (Matrix.scalar n m : Matrix n n K[X]).det = m ^ Fintype.card n := by
    rw [Matrix.scalar_apply, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ]
  have h2 : (A - B).det = M.charpoly := by
    unfold Matrix.charpoly Matrix.charmatrix
    rfl
  rw [h1, h2] at hdet
  exact ⟨Q.det, hdet⟩

theorem aux_char_dvd [FiniteDimensional K V] (f : Module.End K V) (hs : Squarefree f.charpoly) :
    f.charpoly ∣ minpoly K f := by
  let b := Module.finBasis K V
  have h : f.charpoly ∣ (minpoly K f) ^ (Module.finrank K V) := by
    have h0 := aux_mat_dvd (LinearMap.toMatrix b b f)
    rw [LinearMap.charpoly_toMatrix, LinearMap.minpoly_toMatrix, Fintype.card_fin] at h0
    exact h0
  have hm : (minpoly K f) ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral f)
  rcases Nat.eq_zero_or_pos (Module.finrank K V) with h0 | h0
  · rw [h0, pow_zero] at h
    exact h.trans (one_dvd _)
  · exact (hs.dvd_pow_iff_dvd (by omega)).mp h

theorem aux_inv_ker [FiniteDimensional K V] (f : Module.End K V) (hs : Squarefree f.charpoly) (W : Submodule K V)
    (hW : ∀ x ∈ W, f x ∈ W) : ∃ a b : K[X], a * b = f.charpoly ∧ W = LinearMap.ker (aeval f a) := by
  set fW : Module.End K W := f.restrict hW with hfW
  set fQ : Module.End K (V ⧸ W) := W.mapQ W f (fun x hx => hW x hx) with hfQ
  set a := minpoly K fW with ha
  set b := minpoly K fQ with hb
  have am : a.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral fW)
  have bm : b.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral fQ)
  have hWa : ∀ w ∈ W, aeval f a w = 0 := by
    intro w hw
    have h := aux_inter W.subtype fW f (fun x => rfl) a ⟨w, hw⟩
    rw [ha, minpoly.aeval, LinearMap.zero_apply, map_zero] at h
    exact h.symm
  have hbW : ∀ v, aeval f b v ∈ W := by
    intro v
    have h := aux_mapQ f W hW b v
    rw [← hfQ, hb, minpoly.aeval, LinearMap.zero_apply] at h
    exact (Submodule.Quotient.mk_eq_zero W).mp h.symm
  have hab : aeval f (a * b) = 0 := by
    refine LinearMap.ext (fun v => ?_)
    rw [map_mul, Module.End.mul_apply, LinearMap.zero_apply]
    exact hWa _ (hbW v)
  have hdvd : f.charpoly ∣ a * b := (aux_char_dvd f hs).trans (minpoly.dvd K f hab)
  have heq : a * b = f.charpoly := by
    have hdeg : (a * b).natDegree ≤ f.charpoly.natDegree := by
      rw [am.natDegree_mul bm, LinearMap.charpoly_natDegree]
      have h1 := aux_deg fW
      have h2 := aux_deg fQ
      have h3 := Submodule.finrank_quotient_add_finrank W
      rw [← ha] at h1
      rw [← hb] at h2
      omega
    exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (LinearMap.charpoly_monic f) (am.mul bm) hdvd hdeg)
  refine ⟨a, b, heq, le_antisymm (fun w hw => hWa w hw) (fun v hv => ?_)⟩
  have hcop : IsCoprime a b := by
    have : Squarefree (a * b) := by rw [heq]; exact hs
    exact ((squarefree_mul_iff.mp this).1).isCoprime
  obtain ⟨s, t, hst⟩ := hcop
  have q1 : aeval fQ a (W.mkQ v) = 0 := by
    rw [hfQ, aux_mapQ f W hW, LinearMap.mem_ker.mp hv, map_zero]
  have q2 : aeval fQ b = 0 := by rw [hb]; exact minpoly.aeval K fQ
  have h1 : aeval fQ (s * a + t * b) (W.mkQ v) = W.mkQ v := by rw [hst, map_one]; rfl
  rw [map_add, map_mul, map_mul, LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, q1, q2,
    map_zero, LinearMap.zero_apply, map_zero, add_zero] at h1
  exact (Submodule.Quotient.mk_eq_zero W).mp h1.symm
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
open Polynomial Matrix PositivityTheory.Rg.BcB
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairParam
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
theorem _root_.solution {M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] (φ : M →ₗ[K] N)
    (f : Module.End K M) (f' : Module.End K N) (h : ∀ x, φ (f x) = f' (φ x)) (p : K[X]) (x : M) :
    φ (aeval f p x) = aeval f' p (φ x)  := by
  exact aux_inter φ f f' h p x

