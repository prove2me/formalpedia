-- Prove2me | solution 1 for GlobalTheory.AinfCont.eventually_actTZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:37:36.695528+00:00
-- url     : https://prove2.me/submissions/3d592469-7875-4151-9a8b-d7dc72e08e78

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_7d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOrbitPadicComplex
import Definitions.hex_89.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAdicModuleIff
import Definitions.hex_42.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFontaineThetaOnAinfStatement
import Definitions.hex_74.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOrbitOfEventually
import Theorems.hex_fe.hex_46.Thm_GlobalTheory_AinfCont_eventually_actT
import Theorems.hex_8d.hex_41.Thm_GlobalTheory_AinfCont_pow_mul_OL_mem_nhds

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
namespace GlobalTheory.AinfCont
theorem _root_.solution {G : Type} [Group G] [TopologicalSpace G] (LL : FinExt l)
    (T : LocLat G ℚ_[l] ↥LL.1 ↥(OL LL)) (r : ℕ) (t : ↥T.L.T) :
    letI := zlMod LL T
    ∀ᶠ g in 𝓝 (1 : G), ∃ y, actTZ LL T g t - t = (l : ℤ_[l]) ^ r • y := by
  haveI : IsTopologicalRing ↥LL.1 := inferInstanceAs (IsTopologicalRing ↥LL.1.toSubfield.toSubring)
  exact eventually_actT T _ (pow_mul_OL_mem_nhds LL r) t
end GlobalTheory.AinfCont
