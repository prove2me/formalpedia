-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.finite_restrictSupport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:07:40.796256+00:00
-- url     : https://prove2.me/submissions/3fe61fe9-d110-4293-bc88-278bc91c637f

import Definitions.hex_c5.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NonemptyDvrSettingOfStandard
import Definitions.hex_8c.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_Coarse

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (Fd : Type) [Field Fd] (σ : Type) (s : Set (σ →₀ ℕ)) (hs : s.Finite) :
    Module.Finite Fd (restrictSupport Fd s : Submodule Fd (MvPolynomial σ Fd)) := by
  have hle : (restrictSupport Fd s : Submodule Fd (MvPolynomial σ Fd)) ≤
      Submodule.span Fd ((fun m => (monomial m (1 : Fd) : MvPolynomial σ Fd)) '' s) := by
    intro P hP
    rw [MvPolynomial.mem_restrictSupport_iff] at hP
    rw [P.as_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    have : (monomial m (coeff m P) : MvPolynomial σ Fd) = coeff m P • monomial m (1 : Fd) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, hP (by exact_mod_cast hm), rfl⟩)
  have : Module.Finite Fd (Submodule.span Fd ((fun m => (monomial m (1 : Fd) : MvPolynomial σ Fd)) '' s)) :=
    FiniteDimensional.span_of_finite Fd (hs.image _)
  exact Submodule.finiteDimensional_of_le hle
end Formalism.MainNotions.SelectionLemmas.Pf
