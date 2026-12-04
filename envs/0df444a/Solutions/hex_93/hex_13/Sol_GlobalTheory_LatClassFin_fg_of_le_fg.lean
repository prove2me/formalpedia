-- Prove2me | solution 1 for GlobalTheory.LatClassFin.fg_of_le_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:20:29.229578+00:00
-- url     : https://prove2.me/submissions/a040afa3-6873-43c3-9a7b-2b3ebe21d9e2

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_d0.hex_0e.Def_Formalism_HermitianLattices_HermitianLatticesProofs_ClassSetAssembly
import Definitions.hex_d7.hex_aa.Def_Formalism_HermitianLattices_HermitianLatticesProofs_GenusCovolBound
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_64.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteIsometryClassesDefiniteHermitianBoundedScaStatement
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteLatticesBetweenOfSmulLeStatement
import Definitions.hex_19.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsComplHermitianOrthogonalOfTotallyPositiveStatement
import Definitions.hex_f8.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryExtendOrthogonalByIdentityStatement
import Definitions.hex_7d.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLatticeComapSubspaceRingOfIntegersStatement
import Definitions.hex_43.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteClassesLatticesFixedFramePartBoundedScale

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LatClassFin
namespace GlobalTheory.LatClassFin
theorem _root_.solution {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module (𝓞 K) V]
    {N L : Submodule (𝓞 K) V} (hL : L.FG) (h : N ≤ L) : N.FG := by
  haveI := isNoetherian_of_fg_of_noetherian L hL
  have h1 := IsNoetherian.noetherian (N.comap L.subtype)
  have e : (N.comap L.subtype).map L.subtype = N := by
    rw [Submodule.map_comap_subtype, inf_of_le_right h]
  rw [← e]; exact h1.map _
end GlobalTheory.LatClassFin
