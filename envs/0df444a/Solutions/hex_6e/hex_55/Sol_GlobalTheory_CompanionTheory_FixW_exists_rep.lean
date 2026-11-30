-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FixW.exists_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:03:52.325712+00:00
-- url     : https://prove2.me/submissions/c6503ec3-9b48-479b-8bd9-9099641b358d

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_dc.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrthogonalIdempotentsOfPowPrimeEqSelf
import Definitions.hex_88.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemFixedIffIdempotentSum
import Theorems.hex_04.hex_73.Thm_GlobalTheory_CompanionTheory_FixW_coi_prod
import Theorems.hex_6c.hex_e3.Thm_GlobalTheory_CompanionTheory_FixW_phiW_teichmuller
import Theorems.hex_b4.hex_d8.Thm_GlobalTheory_CompanionTheory_FixW_sum_teichmuller
import Theorems.hex_e0.hex_e8.Thm_CrystallineSemistableComparison_PAlg_l_mul_eq_zero
import Theorems.hex_67.hex_1c.Thm_GlobalTheory_CompanionTheory_FrobFixed_fix_one
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FixW
variable {l : ℕ} [Fact l.Prime] (A : PAlg l)
local notation "τ" => WittVector.teichmuller l
namespace GlobalTheory.CompanionTheory.FixW
theorem _root_.solution (n : ℕ) : ∀ y : A.W, A.phiW y - y ∈ Ideal.span {(l : A.W) ^ n} →
    ∃ (I : Type) (_ : Fintype I) (v : I → ℕ) (e : I → A.A), CompleteOrthogonalIdempotents e ∧
      y - ∑ i, (v i : A.W) * τ (e i) ∈ Ideal.span {(l : A.W) ^ n} := by
  induction n with
  | zero =>
    intro y _
    refine ⟨Unit, inferInstance, fun _ => 0, fun _ => 1,
      CompleteOrthogonalIdempotents.unique_iff.2 rfl, ?_⟩
    simp
  | succ n ih =>
    intro y hy
    haveI : NeZero l := ⟨(Fact.out : l.Prime).ne_zero⟩
    have hl : Ideal.span {(l : A.W) ^ (n + 1)} ≤ Ideal.span {(l : A.W)} :=
      Ideal.span_singleton_le_span_singleton.2 (dvd_pow_self _ n.succ_ne_zero)
    have h0 : y.coeff 0 ^ l = y.coeff 0 := by
      have := (A.mem_span_l_iff _).1 (hl hy)
      rw [← WittVector.constantCoeff_apply, map_sub, sub_eq_zero, WittVector.constantCoeff_apply,
        WittVector.constantCoeff_apply, phiW, WittVector.map_coeff] at this
      exact this
    obtain ⟨f, hf, hfc⟩ := GlobalTheory.CompanionTheory.FrobFixed.fix_one A _ h0
    have hTφ : A.phiW (∑ c : ZMod l, (c.val : A.W) * τ (f c)) =
        ∑ c : ZMod l, (c.val : A.W) * τ (f c) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_mul, map_natCast, phiW_teichmuller A (hf.idem c)]
    have hT0 : (y - ∑ c : ZMod l, (c.val : A.W) * τ (f c)).coeff 0 = 0 := by
      rw [← WittVector.constantCoeff_apply, map_sub, map_sum]
      simp only [map_mul, map_natCast, WittVector.constantCoeff_apply,
        WittVector.teichmuller_coeff_zero]
      rw [sub_eq_zero]
      have hs : y.coeff 0 = ∑ c, f c * y.coeff 0 := by
        rw [← Finset.sum_mul, hf.complete, one_mul]
      rw [hs]
      refine Finset.sum_congr rfl fun c _ => ?_
      have := hfc c
      linear_combination this
    generalize hT : ∑ c : ZMod l, (c.val : A.W) * τ (f c) = T at hTφ hT0
    obtain ⟨y1, hy1⟩ := Ideal.mem_span_singleton'.1 ((A.mem_span_l_iff _).2 hT0)
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 hy
    have e1 : y = T + y1 * l := by rw [hy1]; ring
    have e3 : A.phiW y = T + A.phiW y1 * l := by
      rw [e1, map_add, map_mul, map_natCast, hTφ]
    have e2 : (l : A.W) * (A.phiW y1 - y1 - d * (l : A.W) ^ n) = 0 := by
      linear_combination -hd - e3 + e1
    have hφ : A.phiW y1 - y1 ∈ Ideal.span {(l : A.W) ^ n} :=
      Ideal.mem_span_singleton'.2 ⟨d, (sub_eq_zero.1 (A.l_mul_eq_zero e2)).symm⟩
    obtain ⟨I, _, v, e, he, hm⟩ := ih y1 hφ
    obtain ⟨d', hd'⟩ := Ideal.mem_span_singleton'.1 hm
    have hS : ∑ p : ZMod l × I, (((p.1.val + l * v p.2 : ℕ)) : A.W) * τ (f p.1 * e p.2) =
        T + (l : A.W) * ∑ i, (v i : A.W) * τ (e i) := by
      rw [Fintype.sum_prod_type]
      calc ∑ c : ZMod l, ∑ i, (((c.val + l * v i : ℕ)) : A.W) * τ (f c * e i)
          = ∑ c : ZMod l, ∑ i, (((c.val : A.W) * τ (f c)) * τ (e i) +
              τ (f c) * ((l : A.W) * ((v i : A.W) * τ (e i)))) := by
            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => ?_
            rw [map_mul]
            push_cast
            ring
        _ = (∑ c : ZMod l, (c.val : A.W) * τ (f c)) * (∑ i, τ (e i)) +
              (∑ c, τ (f c)) * ((l : A.W) * ∑ i, (v i : A.W) * τ (e i)) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        _ = T + (l : A.W) * ∑ i, (v i : A.W) * τ (e i) := by
            rw [sum_teichmuller A he, sum_teichmuller A hf, hT, mul_one, one_mul]
    refine ⟨ZMod l × I, inferInstance, fun p => p.1.val + l * v p.2, fun p => f p.1 * e p.2,
      coi_prod hf he, ?_⟩
    beta_reduce
    rw [hS]
    refine Ideal.mem_span_singleton'.2 ⟨d', ?_⟩
    linear_combination (l : A.W) * hd' + hy1
end GlobalTheory.CompanionTheory.FixW
