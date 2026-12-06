-- Prove2me | solution 1 for GlobalTheory.XiTopCoef.coefLast_xi
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:24:56.272425+00:00
-- url     : https://prove2.me/submissions/69dc5c60-b64a-46d3-a784-a48c5cf5abe8

import Mathlib
import Definitions.hex_ad.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InterlacingEquivariance
import Definitions.hex_b4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SplitLastBlockActX
import Definitions.hex_fa.hex_74.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeightedLeadingTermSplitZMinor
import Theorems.hex_75.hex_11.Thm_GlobalTheory_BranchFormula_coefLast_eq_coeff
import Theorems.hex_65.hex_58.Thm_GlobalTheory_XiTopCoef_TopTerm_mul
import Theorems.hex_18.hex_d0.Thm_GlobalTheory_XiTopCoef_TopTerm_pow
import Theorems.hex_83.hex_e3.Thm_GlobalTheory_XiTopCoef_TopTerm_prod
import Theorems.hex_24.hex_6a.Thm_GlobalTheory_XiTopCoef_exp_eq
import Theorems.hex_a7.hex_b1.Thm_GlobalTheory_XiTopCoef_lp_zero
import Theorems.hex_6d.hex_c2.Thm_GlobalTheory_XiTopCoef_prod_shift
import Theorems.hex_c4.hex_6e.Thm_GlobalTheory_XiTopCoef_split_lp
import Theorems.hex_84.hex_86.Thm_GlobalTheory_XiTopCoef_weightedLeadingTerm_split_zMinor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col GlobalTheory.IndefiniteRowSideFullHecke.InterlacingEquivariance GlobalTheory.BranchFormula
noncomputable section
open GlobalTheory GlobalTheory.XiTopCoef
variable (K : Type) [Field K] {N n : ℕ} (hN : N = n + 1)
theorem solution : ∀ (K : Type) [Field K] (N n : ℕ) (hN : N = n + 1) (lam : DomWeight N) (sg : DomWeight n), Br.Interlace hN lam sg → Br.SameShift lam sg → Br.coefLast (K := K) hN (Br.bExp hN (fun _ : Unit => lam) (fun _ : Unit => sg)) (rename (fun v : Fin N × Fin N => (((), v) : Unit × Fin N × Fin N)) (Br.xiBr K hN lam sg)) = rename (fun v : Fin n × Fin n => (((), v) : Unit × Fin n × Fin n)) (extremal K n sg) := by
  intro K _ N n hN lam sg hI hS
  have key := (TopTerm.prod (w := fun p : Unit × Fin n => p.2.val) Finset.univ fun i : Fin n =>
    ((TopTerm.C (lp K n (i.val + 1))).pow (Br.aBr hN lam sg i).toNat).mul
      ((weightedLeadingTerm_split_zMinor K hN i).pow (Br.bBr hN lam sg i).toNat)).1
  rw [coefLast_eq_coeff, Br.xiBr, map_prod, map_prod]
  simp only [map_mul, map_pow]
  have hsp : ∀ i : Fin n, _ := fun i : Fin n =>
    split_lp K hN (k := i.val + 1) i.2 (by have := i.2; omega) (by have := i.2; omega)
  simp only [hsp]
  refine Eq.trans (congrArg (fun e => coeff e _) ?_) (key.trans ?_)
  · ext ⟨u, s⟩
    simp [Br.bExp, Finsupp.finset_sum_apply, Finsupp.single_apply] <;> rfl
  · rw [Finset.prod_mul_distrib, prod_shift (lp K n) (lp_zero K) fun s => (Br.bBr hN lam sg s).toNat,
      ← Finset.prod_mul_distrib, extremal, Formalism.GradedWeylDivisibility.hw, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_add, exp_eq hN lam sg hI hS, map_pow, _root_.GlobalTheory.XiTopCoef.lp, dif_pos (show i.val + 1 ≤ n from i.2)]
