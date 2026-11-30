-- Prove2me | solution 1 for P2M_Formalism_L2_Indef_Examples__castN___c2cccbd51d11
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:26:28.108181+00:00
-- url     : https://prove2.me/submissions/c8b71f91-631c-4bff-91f3-9e76b4f81ffe

import Mathlib
import Definitions.hex_a4.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefSide
import Definitions.hex_a1.hex_60.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ConjugateWeightLatticeOfGeneral
import Definitions.hex_43.hex_ae.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_KappaNormalise
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_00.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefExample

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Indef Formalism.L2.Indef.Examples₂
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling
variable {K : Type} [Field K] [NumberField K] [StarRing K]
namespace Formalism.L2.Indef.Examples₂
theorem _root_.solution {Bs : DefBase K} {Df0 Df1 : DefSide Bs} {Dc : DefCols Df1} {Sp : SPer Dc} {N N' : IndefNum Bs}
    (h : N = N') (P : IndefCore Df0 Df1 Dc Sp N) : (castN h P).base.μ = P.base.μ := by
  subst h
  rfl
end Formalism.L2.Indef.Examples₂
