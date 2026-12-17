-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.RS.Leaf.leafIso_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:09:01.113422+00:00
-- url     : https://prove2.me/submissions/a1d63054-9ecc-4745-a851-808be6feb8c1

import Definitions.hex_7e.hex_e7.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LocalSeparation_LeafSeparation_SepOfIso
import Definitions.hex_50.hex_96.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_EventuallySatV
import Definitions.hex_c3.hex_ae.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LocalSeparation_LeafSeparation_PLeafIso
import Theorems.hex_7f.hex_5f.Thm_GlobalTheory_CuspRep_LocSph_iSup_range_eq
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_bf.hex_16.Thm_PositivityTheory_Rg_Rs_SatakeVectors_SatakeVectorEventually_iSup_range_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun Formalism.L2.Host
open PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcB.F.RS.Leaf
namespace PositivityTheory.Rg.BcB.F.RS.Leaf
theorem _root_.solution : LeafIso := by
  intro E _ _ _ N V w σ hV hσ
  exact (PositivityTheory.Rg.Rs.SatakeVectors.SatakeVectorEventually.iSup_range_eq hV w σ hσ).ge
end PositivityTheory.Rg.BcB.F.RS.Leaf
