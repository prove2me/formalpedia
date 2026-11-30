-- Prove2me | solution 1 for Formalism.L2.G.Model.mono_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:50:35.28608+00:00
-- url     : https://prove2.me/submissions/414a3a0b-b9a6-408f-b589-2aa848ad471d

import Definitions.hex_95.hex_e4.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_LetterB
import Definitions.hex_5b.hex_c5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_PolynomialThetaProduct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
namespace Formalism.L2.G.Model
theorem _root_.solution {R : Type} [CommRing R] {σ : Type} [Fintype σ] (μ : σ →₀ ℕ) :
    (monomial μ (1 : R)) = ∏ v, X v ^ μ v := by
  rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul, Finsupp.prod_fintype]
  intro i
  exact pow_zero _
end Formalism.L2.G.Model
