-- Prove2me | solution 1 for GlobalTheory.CpAlgEmb.denseRange_of_isAlgClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:43:48.034578+00:00
-- url     : https://prove2.me/submissions/ac472937-32fe-41d4-8751-1bf0669a56c4

import Mathlib
import Definitions.hex_1f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicEmbeddingsSameNormConjugate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Polynomial
noncomputable section
open GlobalTheory GlobalTheory.CpAlgEmb
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.CpAlgEmb
theorem _root_.solution {Ω : Type} [Field Ω] [IsAlgClosed Ω] (j : Ω →+* ℂ_[p]) :
    DenseRange j := by
  have : CharZero Ω := (RingHom.charZero_iff j.injective).2 inferInstance
  have hsub : Set.range ((↑) : PadicAlgCl p → ℂ_[p]) ⊆ closure (Set.range j) := by
    rintro _ ⟨z, rfl⟩
    rw [Metric.mem_closure_iff]
    intro δ δpos
    have hi : DenseRange (algebraMap ℚ ℚ_[p]) := Padic.denseRange_ratCast p
    have hint : IsIntegral ℚ_[p] z := Algebra.IsIntegral.isIntegral z
    set f := minpoly ℚ_[p] z with hf
    have fmon : f.Monic := minpoly.monic hint
    have fa0 : f.aeval ((z : ℂ_[p])) = 0 := by
      rw [PadicComplex.coe_eq, Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero]
    have fnatdeg0 : f.natDegree ≠ 0 := (minpoly.natDegree_pos hint).ne'
    set a : ℂ_[p] := (z : ℂ_[p]) with ha
    have hε : (δ / (max ‖a‖ 1)) ^ f.natDegree / (f.natDegree + 1) > 0 := by positivity
    obtain ⟨g, gmon, gdeg, gcoeff⟩ :=
      exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt hi fmon hε
    obtain ⟨b, hb, hab⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt (L := ℂ_[p])
        hε fa0 fmon (gmon.map _) (gdeg ▸ (g.natDegree_map _)) gcoeff (IsAlgClosed.splits _)
    have hab : ‖a - b‖ < δ := by
      rw [← Real.rpow_natCast, ← mul_comm_div, div_self, one_mul,
          ← Real.rpow_mul (div_pos δpos (by positivity)).le, mul_inv_cancel₀] at hab
      · simpa [mul_assoc, div_mul_cancel₀ _ (by positivity : (max ‖a‖ 1) > 0).ne'] using hab
      · simp [fnatdeg0]
      · positivity
    have e : (g.map (algebraMap ℚ ℚ_[p])).map (algebraMap ℚ_[p] ℂ_[p]) =
        (g.map (algebraMap ℚ Ω)).map j := by
      rw [Polynomial.map_map, Polynomial.map_map]
      congr 1
      exact Subsingleton.elim _ _
    rw [Polynomial.aroots_def, e, Splits.roots_map (IsAlgClosed.splits _), Multiset.mem_map] at hb
    obtain ⟨y, -, rfl⟩ := hb
    exact ⟨j y, ⟨y, rfl⟩, by rwa [dist_eq_norm]⟩
  exact dense_closure.mp (UniformSpace.Completion.denseRange_coe.mono hsub)
end GlobalTheory.CpAlgEmb
