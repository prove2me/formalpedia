-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.pfCoeff_letE_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:56:31.150155+00:00
-- url     : https://prove2.me/submissions/2c1cd033-8a67-4f46-a90b-93b9583304a6

import Definitions.hex_37.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordStepsOf
import Definitions.hex_a5.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfCoeff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_78.hex_7d.Thm_Formalism_MainNotions_WachCoordinates_Br_letE_mul_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.MainNotions.N.Ln03
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
namespace Formalism.MainNotions.N.Ln03.Pf
theorem _root_.solution (j : ZMod n) : algebraMap (LetA O n) W.EE (letE j) ∈ EEl W j := by
  rw [pfCoeff_mem_iff]
  refine ⟨by rw [← map_mul, letE_mul_self], fun δ _ => ?_⟩
  rw [W.γE_ext]
  exact congrArg _ (γA_letE W δ j)
end Formalism.MainNotions.N.Ln03.Pf
