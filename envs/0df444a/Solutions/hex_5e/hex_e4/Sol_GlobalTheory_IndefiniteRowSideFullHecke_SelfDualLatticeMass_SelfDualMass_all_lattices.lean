-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeMass.SelfDualMass.all_lattices
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:07:11.754633+00:00
-- url     : https://prove2.me/submissions/f42823e6-5531-4638-b3dc-07e78c68656a

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_49.hex_4e.Def_Formalism_HermitianLattices_StatementMass
import Definitions.hex_51.hex_96.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelfDualLatticeMass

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
namespace SelfDualMass
theorem _root_.solution (h : SelfDualMass) (D : D7) :
    letI := D.host.cmStar
    ∀ W : HSpace D.host.E, PosDefAtRealPlaces W →
      ∀ L : Submodule (𝓞 D.host.E) W.V, Submodule.IsLattice D.host.E L →
        Formalism.HermitianLatticesTheory.IsUnimodular W.hT L →
        Formalism.HermitianLatticesTheory.mass W.hT L = Formalism.MainNotions.StandardLattice.massI D W.rank := by
  letI := D.host.cmStar
  intro W hW L hL hu
  exact h D { W with L0 := L, standardTuple_isLattice := hL, baseLattice_isUnimodular := hu } hW
end SelfDualMass
end GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeMass
