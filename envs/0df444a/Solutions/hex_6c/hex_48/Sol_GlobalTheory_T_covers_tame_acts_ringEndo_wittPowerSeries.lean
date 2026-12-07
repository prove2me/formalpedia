-- Prove2me | solution 1 for GlobalTheory.T.covers_tame_acts_ringEndo_wittPowerSeries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:30:06.351516+00:00
-- url     : https://prove2.me/submissions/d32dd31a-6628-4486-850b-94100627f544

import Mathlib
import Definitions.hex_41.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoversTameActsRingEndoWittPowerSeries
import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_77.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoversTameActsRingEndoWittPowerSeriesStatement
import Theorems.hex_e8.hex_28.Thm_GlobalTheory_BKGal_covers_ringEndo


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] (a e : ℕ) [NeZero a] [NeZero e] (ϖ : PiSys l e) (LL : FinExt l) [HasUnr a LL] [TameDescentExponentData ↥LL.1 l e a] (g : GQ l) (γ : TameGal ↥LL.1 l e a), Covers ↥LL.1 (thetaW a LL) ϖ g γ → ∃ ψ : (Wq l a)⟦X⟧ →+* (Wq l a)⟦X⟧, ∀ x, ϖ.ev a (ψ x) = Per.σA g (ϖ.ev a x) := by
  first | exact @GlobalTheory.BKGal.covers_ringEndo | exact GlobalTheory.BKGal.covers_ringEndo | (intros; apply GlobalTheory.BKGal.covers_ringEndo <;> assumption)
end _root_.GlobalTheory.T
