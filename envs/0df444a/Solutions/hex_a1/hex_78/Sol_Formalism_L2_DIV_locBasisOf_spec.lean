-- Prove2me | solution 1 for Formalism.L2.DIV.locBasisOf_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:08:06.484142+00:00
-- url     : https://prove2.me/submissions/5c5fc9ad-c69b-4978-85ef-e5239e2ee61e

import Mathlib
import Definitions.hex_ee.hex_78.Def_Formalism_LocalToGlobal_Divisibility_RowLat
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_14.hex_05.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondStepGluing
import Definitions.hex_78.hex_dd.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_PlaceSumSquares
import Definitions.hex_47.hex_f2.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_LocBasis
import Definitions.hex_c0.hex_97.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ConjTransposeEqOfPosDef
import Definitions.hex_8c.hex_29.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ReductionLemmaFirst
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Theorems.hex_f2.hex_e5.Thm_Formalism_DivisionValues_semilocal_basis_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {Df : DefSide Bs}
namespace Formalism.L2.DIV
theorem _root_.solution {D : ℕ} (L : Submodule (𝓞 K) (Fin D → K)) (hL : Submodule.IsLattice K L)
    (w : HeightOneSpectrum (𝓞 K)) : IsLocBasis L w (locBasisOf L w) := by
  have hex := semilocal_basis_exists K D L hL w
  unfold locBasisOf
  rw [dif_pos hex]
  exact hex.choose_spec
end Formalism.L2.DIV
