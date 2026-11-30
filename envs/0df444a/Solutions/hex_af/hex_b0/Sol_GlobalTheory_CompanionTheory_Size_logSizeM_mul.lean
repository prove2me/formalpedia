-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Size.logSizeM_mul
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:29:29.3939+00:00
-- url     : https://prove2.me/submissions/28c0e990-d879-4323-ab02-a5ec0effbb0a

import Definitions.hex_50.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SizeBasicOfConjPlaces
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Mathlib
import Mathlib.Tactic
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
set_option maxHeartbeats 1000000

section
open NumberField IsDedekindDomain Matrix Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Size

theorem aux_ultra {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) :
    IsUltrametricDist (w.adicCompletion E) := by
  first
    | infer_instance
    | exact IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => Valued.toNormedField.norm_add_le_max_norm _ _ x y
    | exact IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => IsUltrametricDist.norm_add_le_max x y

section
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ}

theorem aux_supp (hS : SzFin) (A : Matrix (Fin n) (Fin n) (Ad E)) :
    (Function.support fun w => Real.posLog (sz (A.map (cW w)))).Finite := by
  refine (hS E (Fin n) (Fin n) A).subset fun w hw => ?_
  by_contra h
  apply hw
  have h1 : sz (A.map (cW w)) ≤ 1 := not_lt.mp h
  have h0 : 0 ≤ sz (A.map (cW w)) := Real.iSup_nonneg fun _ => norm_nonneg _
  show Real.posLog (sz (A.map (cW w))) = 0
  rw [Real.posLog_eq_zero_iff, abs_of_nonneg h0]
  exact h1

theorem aux_le_sz (f : Fin n × Fin n → ℝ) (p : Fin n × Fin n) : f p ≤ ⨆ q, f q :=
  le_ciSup (Set.finite_range f).bddAbove p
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
open NumberField IsDedekindDomain Matrix Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Size
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ}
theorem _root_.solution (hS : SzFin) (A B : Matrix (Fin n) (Fin n) (Ad E)) :
    logSizeM (A * B) ≤ logSizeM A + logSizeM B +
      Fintype.card (InfinitePlace E) * Real.posLog ((n : ℝ) ^ 2)  := by
  have hfin : ∀ C : Matrix (Fin n) (Fin n) (Ad E),
      (Function.support fun w => Real.posLog (⨆ p : Fin n × Fin n, ‖cW w (C p.1 p.2)‖)).Finite := fun C => aux_supp hS C
  have hv : ∀ v : InfinitePlace E, Real.posLog (⨆ p : Fin n × Fin n, ‖cV v ((A * B) p.1 p.2)‖ ^ 2)
      ≤ Real.posLog (⨆ p : Fin n × Fin n, ‖cV v (A p.1 p.2)‖ ^ 2) +
        Real.posLog (⨆ p : Fin n × Fin n, ‖cV v (B p.1 p.2)‖ ^ 2) + Real.posLog ((n : ℝ) ^ 2) := by
    intro v
    set a := ⨆ p : Fin n × Fin n, ‖cV v (A p.1 p.2)‖ ^ 2 with ha
    set b := ⨆ p : Fin n × Fin n, ‖cV v (B p.1 p.2)‖ ^ 2 with hb
    have a0 : 0 ≤ a := Real.iSup_nonneg fun _ => sq_nonneg _
    have b0 : 0 ≤ b := Real.iSup_nonneg fun _ => sq_nonneg _
    have key : (⨆ p : Fin n × Fin n, ‖cV v ((A * B) p.1 p.2)‖ ^ 2) ≤ (n : ℝ) ^ 2 * (a * b) := by
      refine Real.iSup_le (fun p => ?_) (mul_nonneg (sq_nonneg _) (mul_nonneg a0 b0))
      have h1 : ‖cV v ((A * B) p.1 p.2)‖ ≤ (n : ℝ) * (Real.sqrt a * Real.sqrt b) := by
        rw [Matrix.mul_apply, map_sum]
        refine (norm_sum_le _ _).trans ?_
        have : ∀ k ∈ Finset.univ, ‖cV v (A p.1 k * B k p.2)‖ ≤ Real.sqrt a * Real.sqrt b := by
          intro k _
          rw [map_mul, norm_mul]
          refine mul_le_mul ?_ ?_ (norm_nonneg _) (Real.sqrt_nonneg _)
          · refine Real.le_sqrt_of_sq_le ?_
            exact aux_le_sz (fun q => ‖cV v (A q.1 q.2)‖ ^ 2) (p.1, k)
          · refine Real.le_sqrt_of_sq_le ?_
            exact aux_le_sz (fun q => ‖cV v (B q.1 q.2)‖ ^ 2) (k, p.2)
        refine (Finset.sum_le_sum this).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      refine h2.trans (le_of_eq ?_)
      rw [mul_pow, mul_pow, Real.sq_sqrt a0, Real.sq_sqrt b0]
    have s0 : 0 ≤ ⨆ p : Fin n × Fin n, ‖cV v ((A * B) p.1 p.2)‖ ^ 2 := Real.iSup_nonneg fun _ => sq_nonneg _
    refine (Real.posLog_le_posLog s0 key).trans ?_
    refine Real.posLog_mul.trans ?_
    have := Real.posLog_mul (x := a) (y := b)
    linarith
  have hw : ∀ w : HeightOneSpectrum (𝓞 E), Real.posLog (⨆ p : Fin n × Fin n, ‖cW w ((A * B) p.1 p.2)‖)
      ≤ Real.posLog (⨆ p : Fin n × Fin n, ‖cW w (A p.1 p.2)‖) +
        Real.posLog (⨆ p : Fin n × Fin n, ‖cW w (B p.1 p.2)‖) := by
    intro w
    haveI := aux_ultra w
    set a := ⨆ p : Fin n × Fin n, ‖cW w (A p.1 p.2)‖ with ha
    set b := ⨆ p : Fin n × Fin n, ‖cW w (B p.1 p.2)‖ with hb
    have a0 : 0 ≤ a := Real.iSup_nonneg fun _ => norm_nonneg _
    have b0 : 0 ≤ b := Real.iSup_nonneg fun _ => norm_nonneg _
    have key : (⨆ p : Fin n × Fin n, ‖cW w ((A * B) p.1 p.2)‖) ≤ a * b := by
      refine Real.iSup_le (fun p => ?_) (mul_nonneg a0 b0)
      rw [Matrix.mul_apply, map_sum]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg a0 b0) fun k _ => ?_
      rw [map_mul, norm_mul]
      exact mul_le_mul (aux_le_sz (fun q => ‖cW w (A q.1 q.2)‖) (p.1, k))
        (aux_le_sz (fun q => ‖cW w (B q.1 q.2)‖) (k, p.2)) (norm_nonneg _) a0
    have s0 : 0 ≤ ⨆ p : Fin n × Fin n, ‖cW w ((A * B) p.1 p.2)‖ := Real.iSup_nonneg fun _ => norm_nonneg _
    exact (Real.posLog_le_posLog s0 key).trans Real.posLog_mul
  have s1 := Finset.sum_le_sum (s := Finset.univ) (fun v (_ : v ∈ Finset.univ) => hv v)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at s1
  have f12 : (Function.support fun w => Real.posLog (⨆ p : Fin n × Fin n, ‖cW w (A p.1 p.2)‖) +
      Real.posLog (⨆ p : Fin n × Fin n, ‖cW w (B p.1 p.2)‖)).Finite :=
    ((hfin A).union (hfin B)).subset (Function.support_add _ _)
  have s2 : (∑ᶠ w : HeightOneSpectrum (𝓞 E), Real.posLog (⨆ p : Fin n × Fin n, ‖cW w ((A * B) p.1 p.2)‖))
      ≤ ∑ᶠ w : HeightOneSpectrum (𝓞 E), (Real.posLog (⨆ p : Fin n × Fin n, ‖cW w (A p.1 p.2)‖) +
        Real.posLog (⨆ p : Fin n × Fin n, ‖cW w (B p.1 p.2)‖)) := by
    classical
    set T := (hfin (A * B)).toFinset ∪ f12.toFinset with hT
    rw [finsum_eq_sum_of_support_subset _ (s := T) (by
        intro w hw'; rw [hT, Finset.coe_union]; left; simpa using hw'),
      finsum_eq_sum_of_support_subset _ (s := T) (by
        intro w hw'; rw [hT, Finset.coe_union]; right; simpa using hw')]
    exact Finset.sum_le_sum fun w _ => hw w
  rw [finsum_add_distrib (hfin A) (hfin B)] at s2
  unfold PositivityTheory.Rg.BcB.logSizeM
  linarith

