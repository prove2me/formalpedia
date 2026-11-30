-- Prove2me | solution 1 for Formalism.DivisionValues.scaleFrame_inv
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T00:15:07.463677+00:00
-- url     : https://prove2.me/submissions/754f2087-7a7c-47d4-b499-e652676d9680

import Mathlib
import Definitions.hex_88.hex_c9.Def_Formalism_QuotientMetricDivisors_PassageScaleFree
import Definitions.hex_62.hex_13.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_DualMu
import Definitions.hex_f6.hex_af.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_TheoremDivIneq
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_43.hex_ae.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_KappaNormalise
import Theorems.hex_b9.hex_4f.Thm_Formalism_DivisionValues_inv_inv_real_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.DivisionValues
variable {K : Type} [Field K] [NumberField K]
namespace Formalism.DivisionValues
theorem _root_.solution {d : ℕ} (t : InfinitePlace K → ℝ) (ht : ∀ v, 0 < t v)
    (X : InfinitePlace K → Matrix (Fin d) (Fin d) ℂ) (hX : ∀ v, IsUnit (X v).det) (v : InfinitePlace K) :
    (scaleFrame t X v)⁻¹ = ((Real.sqrt (t v) : ℝ) : ℂ) • (X v)⁻¹ :=
  inv_inv_real_smul _ (Real.sqrt_pos.mpr (ht v)) (X v) (hX v)
end Formalism.DivisionValues
