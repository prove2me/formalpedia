-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Rd.LevOC.locLev_oc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T00:12:16.543498+00:00
-- url     : https://prove2.me/submissions/c96ac3df-4fba-460b-a556-cec2cd23176b

import Definitions.hex_f2.hex_29.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameBoundSpaces_FrameBound
import Definitions.hex_19.hex_38.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_MconvZeroRight
import Definitions.hex_e5.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLevelSubgroupProperties
import Definitions.hex_61.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralPointsOpenCompactStatement
import Definitions.hex_47.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_IwahoriPairLeMaximal
import Theorems.hex_88.hex_0d.Thm_PositivityTheory_Rg_BcB_F_Rd_LevOC_maximal_pair_isOpen
import Theorems.hex_36.hex_84.Thm_PositivityTheory_Rg_BcB_F_Rd_LevOC_iwahori_pair_isOpen
import Theorems.hex_c5.hex_2b.Thm_PositivityTheory_Rg_BcB_F_Rd_LevOC_I2_le_K2
import Theorems.hex_46.hex_b9.Thm_PositivityTheory_Rg_BcB_F_Rd_LevOC_compact_of_le
import Theorems.hex_30.hex_05.Thm_PositivityTheory_Rg_BcB_F_Rd_LevOC_L_open_le
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.BCT PositivityTheory.Rg.BcB.G8
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open PositivityTheory.Rg.BcB.F.Tail (I2)
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Rd PositivityTheory.Rg.BcB.F.Rd.LevOC
open PositivityTheory.Rg.BcB.F
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace PositivityTheory.Rg.BcB.F.Rd.LevOC
theorem _root_.solution (d : LocData E n) (hd : d.Ok) (a : ℕ) (ha : a ≤ n) (w : Pl E) :
    IsOpen (d.lev a w : Set (GLw a w × GLw (n - a) w)) ∧ IsCompact (d.lev a w : Set (GLw a w × GLw (n - a) w)) ∧
      d.lev a w ≤ K2 a (n - a) w := by
  have h : IsOpen (d.lev a w : Set (GLw a w × GLw (n - a) w)) ∧ d.lev a w ≤ K2 a (n - a) w := by
    unfold LocData.lev
    split_ifs with h1 h2
    · exact ⟨iwahori_pair_isOpen a (n - a) w, I2_le_K2 a (n - a) w⟩
    · exact L_open_le d hd a ha w h2
    · exact ⟨maximal_pair_isOpen a (n - a) w, le_rfl⟩
  exact ⟨h.1, compact_of_le _ h.1 h.2, h.2⟩
end PositivityTheory.Rg.BcB.F.Rd.LevOC
