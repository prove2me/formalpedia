-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.fockF_rename
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:35:41.005198+00:00
-- url     : https://prove2.me/submissions/655f513f-6b20-45fa-b919-56f13bca6d5f

import Definitions.hex_8b.hex_84.Def_Formalism_RealPlaceAnalysis_FockPairGl
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
set_option autoImplicit false
noncomputable section
open MvPolynomial

theorem solution {σ τ : Type} (e : σ → τ) (he : Function.Injective e) (f g : MvPolynomial σ ℂ) :
    Formalism.REAL.fockF (rename e f) (rename e g) = Formalism.REAL.fockF f g := by
  classical
  unfold Formalism.REAL.fockF
  rw [MvPolynomial.support_rename_of_injective he, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro m hm
    rw [coeff_rename_mapDomain e he, coeff_rename_mapDomain e he]
    have hfac : (∏ k ∈ (m.mapDomain e).support, ((m.mapDomain e) k).factorial : ℕ) =
        ∏ k ∈ m.support, (m k).factorial := by
      exact Finsupp.prod_mapDomain_index_inj he
    rw [hfac]
  · intro a ha b hb hab
    exact Finsupp.mapDomain_injective he hab

#check solution
#print axioms solution
