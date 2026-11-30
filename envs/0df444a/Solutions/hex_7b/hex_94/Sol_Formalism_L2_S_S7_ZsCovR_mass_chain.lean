-- Prove2me | solution 1 for Formalism.L2.S.S7.ZsCovR.mass_chain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:56:30.27679+00:00
-- url     : https://prove2.me/submissions/022a1917-93d8-47d2-982e-b9dd058ea838

import Definitions.hex_8a.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_IwasawaCovolume
import Definitions.hex_15.hex_77.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_Statement
import Definitions.hex_90.hex_08.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassRatioBoundPower
import Definitions.hex_9b.hex_2b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemV
import Definitions.hex_4f.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLevelGen
import Definitions.hex_f1.hex_4e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeVolRatio
import Definitions.hex_38.hex_85.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_ZsCovR
import Theorems.hex_91.hex_12.Thm_Formalism_HermitianLattices_Ext_L3_massRatio_pos
import Theorems.hex_29.hex_68.Thm_Formalism_MainNotions_MassRatioBoundPower_massRatio_pos
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.S7 Formalism.L2.S.S7.ZsCovR
open NumberField Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma Formalism.MainNotions.LeviCoordinates Formalism.L2.S.S7.IwasawaCovolume
namespace Formalism.L2.S.S7.ZsCovR
theorem _root_.solution (hMR : Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.MassRatioStd) (E : Type) [Field E] [NumberField E] [StarRing E]
    (hE : Formalism.HermitianLatticesTheory.IsCMUnram E) (n : ℕ) (hn : 2 ≤ n) :
    Formalism.HermitianLatticesTheory.mass (Formalism.MainNotions.StandardLattice.stdForm E n) (Formalism.MainNotions.StandardLattice.stdLat E n) =
      Formalism.HermitianLatticesTheory.mass (Formalism.MainNotions.StandardLattice.stdForm E 2) (Formalism.MainNotions.StandardLattice.stdLat E 2) *
        ∏ M ∈ Finset.Icc 3 n, Formalism.HermitianLatticesTheory.massRatioRightSide E M := by
  induction n, hn using Nat.le_induction with
  | base => rw [Finset.Icc_eq_empty (by omega), Finset.prod_empty, mul_one]
  | succ n hn ih =>
    have h3 : 3 ≤ n + 1 := by omega
    have hr := hMR E hE (n + 1) h3
    replace hr : Formalism.HermitianLatticesTheory.mass (Formalism.MainNotions.StandardLattice.stdForm E (n + 1)) (Formalism.MainNotions.StandardLattice.stdLat E (n + 1)) /
        Formalism.HermitianLatticesTheory.mass (Formalism.MainNotions.StandardLattice.stdForm E n) (Formalism.MainNotions.StandardLattice.stdLat E n) = Formalism.HermitianLatticesTheory.massRatioRightSide E (n + 1) := hr
    have hpos := Formalism.MainNotions.MassRatioBoundPower.massRatio_pos (K := E) h3
    have hne : Formalism.HermitianLatticesTheory.mass (Formalism.MainNotions.StandardLattice.stdForm E n) (Formalism.MainNotions.StandardLattice.stdLat E n) ≠ 0 := by
      intro h0; rw [h0, div_zero] at hr; exact hpos.ne' hr.symm
    rw [div_eq_iff hne] at hr
    rw [hr, ih, Finset.prod_Icc_succ_top (by omega)]
    ring
end Formalism.L2.S.S7.ZsCovR
