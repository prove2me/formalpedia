-- Prove2me | solution 1 for GlobalTheory.AinfCont.units_zpow_sub_one_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T07:02:49.909077+00:00
-- url     : https://prove2.me/submissions/2bfe5056-2d3c-4ea5-a6d6-e7ce90c260ad

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_7d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOrbitPadicComplex
import Definitions.hex_89.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAdicModuleIff
import Definitions.hex_42.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFontaineThetaOnAinfStatement
import Definitions.hex_74.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOrbitOfEventually

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open Topology Filter
open GlobalTheory GlobalTheory.AinfCont
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} (AI : LocAinf l P)
namespace GlobalTheory.AinfCont
theorem _root_.solution {R : Type} [CommRing R] (J : Ideal R) (u : Rˣ)
    (hu : (u : R) - 1 ∈ J) (a : ℤ) : ((u ^ a : Rˣ) : R) - 1 ∈ J := by
  have h1 : Units.map (Ideal.Quotient.mk J).toMonoidHom u = 1 := by
    ext
    exact Ideal.Quotient.eq.2 hu
  have h2 : Units.map (Ideal.Quotient.mk J).toMonoidHom (u ^ a) = 1 := by
    rw [map_zpow, h1, one_zpow]
  exact Ideal.Quotient.eq.1 (congrArg Units.val h2)
end GlobalTheory.AinfCont
