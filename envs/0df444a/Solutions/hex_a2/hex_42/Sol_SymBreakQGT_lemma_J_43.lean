-- Prove2me | solution 1 for SymBreakQGT.lemma_J_43
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-14T06:05:32.962655+00:00
-- url     : https://prove2.me/submissions/5e3204cb-1911-41c0-b17d-bda99305a813

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic

open Matrix Filter Asymptotics SymBreakQGT
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (K : Matrix V V ℂ) (hK : K.PosSemidef)
    (m : ℕ) (ev : Fin m → V → ℂ) (k : Fin m → ℝ) (hne : ∀ i, ev i ≠ 0)
    (heig : ∀ i, K *ᵥ ev i = (k i : ℂ) • ev i) (hspan : Submodule.span ℂ (Set.range ev) = ⊤) :
    K.trace.re ≤ ∑ i, k i := by
  classical
  have hk (i : Fin m) : 0 ≤ k i := by
    have h := hK.dotProduct_mulVec_nonneg (ev i)
    rw [heig, dotProduct_smul, smul_eq_mul] at h
    have hp := (Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr (hne i))).1
    have hr := (Complex.nonneg_iff.mp h).1
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hr
    exact nonneg_of_mul_nonneg_left hr hp
  obtain ⟨κ, f, hf, hs, hi⟩ := exists_linearIndependent' ℂ ev
  let := Fintype.ofInjective f hf
  let b := Module.Basis.mk hi (hs.trans hspan).ge
  let L := Matrix.toLin' K
  have hL (i : κ) : L (b i) = (k (f i) : ℂ) • b i := by
    simp only [b, Module.Basis.mk_apply, Function.comp_apply]
    exact heig (f i)
  have tr : K.trace = ∑ i, (k (f i) : ℂ) := by
    have he : K.trace = LinearMap.trace ℂ _ L := by
      rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ V)]
      simp [L]
    rw [he, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hL, map_smul, b.repr_self]
    simp
  rw [tr, Complex.re_sum]
  simp only [Complex.ofReal_re]
  have hj :=
    (Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.map ⟨f,hf⟩) hk)
  rw [Finset.sum_map] at hj
  exact hj
