-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeMass.stdSpace_case
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:07:15.587011+00:00
-- url     : https://prove2.me/submissions/215fc0f9-a831-44b0-9e13-ba7cf768bb8e

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_49.hex_4e.Def_Formalism_HermitianLattices_StatementMass
import Definitions.hex_51.hex_96.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelfDualLatticeMass
import Theorems.hex_2b.hex_06.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SelfDualLatticeMass_stdSpace_posDef

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeMass
open NumberField Formalism.BasicNotions
namespace GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeMass
theorem _root_.solution (D : D7) (M : ℕ) :
    letI := D.host.cmStar
    PosDefAtRealPlaces (stdSpace D.host.E M) ∧
      Formalism.HermitianLatticesTheory.mass (stdSpace D.host.E M).hT (stdSpace D.host.E M).L0 =
        Formalism.MainNotions.StandardLattice.massI D (stdSpace D.host.E M).rank := by
  letI := D.host.cmStar
  exact ⟨stdSpace_posDef _ M D.sp.cm.cmUnram.2.1, rfl⟩
end GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeMass
