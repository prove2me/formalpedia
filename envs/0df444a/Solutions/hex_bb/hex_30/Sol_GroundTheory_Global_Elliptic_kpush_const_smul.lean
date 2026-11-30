-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.kpush_const_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:42:11.445734+00:00
-- url     : https://prove2.me/submissions/15e108de-40c1-45b7-9405-c8fa98bc546d

import Mathlib
import Definitions.hex_51.hex_e6.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicIndependent
import Definitions.hex_27.hex_21.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicUnivAdd
import Definitions.hex_5a.hex_17.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialConstant
import Definitions.hex_46.hex_6a.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualWeil
import Definitions.hex_a8.hex_c1.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicIsogeny
import Theorems.hex_58.hex_f7.Thm_GroundTheory_Global_kpush_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian KaehlerDifferential
open scoped PeriodPair
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable (L₁ L₂ : PeriodPair)
variable {L₁ L₂}
namespace GroundTheory.Global.Elliptic
theorem _root_.solution {K M : Type*} [Field K] [Algebra ℂ K] [Field M] [Algebra ℂ M]
    (σ : K →ₐ[ℂ] M) (c : ℂ) (η : KaehlerDifferential ℂ K) : kpush σ (c • η) = c • kpush σ η := by
  rw [← algebraMap_smul K c η, kpush_smul, AlgHom.commutes, algebraMap_smul]
end GroundTheory.Global.Elliptic
