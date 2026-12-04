-- Prove2me | solution 1 for Formalism.L2.SG.DataCut.placesOver_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:13:21.0189+00:00
-- url     : https://prove2.me/submissions/4f302656-b07c-4d5b-898a-199e3d89db19

import Mathlib
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_cf.hex_bf.Def_Formalism_HermitianCurvature_StatementTC
import Definitions.hex_48.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TermDefPf
import Definitions.hex_8b.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AddedBlockKernelSupport
import Definitions.hex_96.hex_f2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DensitySumsAndDomination
import Definitions.hex_17.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportLoc
import Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_93.hex_2c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_CardFilterResCharLe
import Definitions.hex_53.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportProposition
import Definitions.hex_b1.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DataCut
import Theorems.hex_03.hex_80.Thm_Formalism_L2_SG_DataCut_locResChar_eq
import Theorems.hex_4c.hex_d1.Thm_Formalism_HermitianLattices_Ext_L3_IdealNormInequalities_card_filter_resChar_le
import Theorems.hex_d9.hex_f2.Thm_Formalism_HermitianLattices_Ext_L3_IdealNormInequalities_resChar_le_absNorm
import Theorems.hex_44.hex_45.Thm_Formalism_MainNotions_BridgeLemma_szf_finrankF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.DataCut
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.FourierDecayAlt Formalism.L2.SG.DataInst
open Classical ValuativeRel
open scoped ComplexOrder
namespace Formalism.L2.SG.DataCut
theorem _root_.solution {D : Formalism.BasicNotions.D7} (hR : ResCardD D) : PlacesOver D := by
  refine ⟨fun p => ?_, fun m S hS => ?_⟩
  · unfold qP
    rw [hR p, locResChar_eq]
    exact_mod_cast Formalism.HermitianLattices.Ext.L3.IdealNormInequalities.resChar_le_absNorm p.isMaximal
  · classical
    let g : PlF D → {P : Ideal (𝓞 D.host.F) // P.IsMaximal} := fun p => ⟨p.asIdeal, p.isMaximal⟩
    have hg : Function.Injective g := fun a b h =>
      IsDedekindDomain.HeightOneSpectrum.ext (congrArg Subtype.val h)
    have h1 := Formalism.HermitianLattices.Ext.L3.IdealNormInequalities.card_filter_resChar_le (K := D.host.F) (S.image g) m
    have hf : (S.image g).filter (fun P => Formalism.HermitianLattices.Ext.L3.IdealNormInequalities.resChar P.1 = m) = S.image g := by
      refine Finset.filter_true_of_mem fun P hP => ?_
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hP
      rw [← locResChar_eq]
      exact hS p hp
    rw [hf, Finset.card_image_of_injective _ hg, Formalism.MainNotions.BridgeLemma.szf_finrankF D] at h1
    exact h1
end Formalism.L2.SG.DataCut
