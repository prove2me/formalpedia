-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.C3.clause3Asc_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T08:25:19.2957+00:00
-- url     : https://prove2.me/submissions/2d87c4b6-e806-4987-a5bb-7894e038fa06

import Definitions.hex_a4.hex_fc.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_Clause3Asc
import Definitions.hex_44.hex_2e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_ResidualSpectrumHilbertSum_ResidualSpectrumTensors_LocalComponentGL
import Definitions.hex_03.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteAutomorphicRepGLLocalComponentIsUnitaris
import Definitions.hex_d0.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_IwasawaCompletion_SpehCosocleUc
import Definitions.hex_17.hex_56.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_BernsteinExponentBounds_ExpBound
import Definitions.hex_bf.hex_17.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_GenericUnitary_IsGenericOfEquiv
import Definitions.hex_8c.hex_5f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_SegmentRepresentation
import Definitions.hex_82.hex_ec.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_GenericUnlinkedGLOfSegRep2
import Definitions.hex_7c.hex_f8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_LanglandsMultisegmentsOfSeg
import Definitions.hex_b0.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_IwasawaCompletion_CharZeroCompletion
import Theorems.hex_66.hex_20.Thm_PositivityTheory_Rg_Rs_C3_isSpeh_of_quot
import Theorems.hex_17.hex_c1.Thm_PositivityTheory_Rg_Rs_C3_charZero_completion
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_76.hex_38.Thm_GlobalTheory_DiscreteUnit_isUnitarisable_of_isLocCompGL
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_61.hex_9c.Thm_PositivityTheory_RSHS_LocalComponentGL_generic_unitarisable
import Theorems.hex_6b.hex_e8.Thm_PositivityTheory_Rg_Rs_C3_UC_spehCosocle_uc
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
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.C3
namespace PositivityTheory.Rg.Rs.C3
theorem _root_.solution (hL : LocSub) (hD : LocDual) (hG : PositivityTheory.RgUd.Exp.GenUnitCC)
    (hSC : GlobalTheory.Published.StandardCosocleGL) : Clause3Asc := by
  intro E _ _ _ N a d V π hN hV hu hn hasc w σ σ' hσ hσ'
  obtain ⟨hd, f, hf⟩ := hL E N a d V π hN hV hasc w σ σ' hσ hσ'
  obtain ⟨hg, hun⟩ := PositivityTheory.RSHS.LocalComponentGL.generic_unitarisable hu hn hσ
  have hU' : IsUnitarisable σ'.ρ := GlobalTheory.DiscreteUnit.isUnitarisable_of_isLocCompGL E N V hV w σ' hσ'
  have := charZero_completion (E := E) w
  obtain ⟨hd', g, hg'⟩ := hD _ N d _ σ' hun hU' hd f hf
  exact isSpeh_of_quot σ'.irred _ d hd' (UC.spehCosocle_uc hG hSC _ hg hun d hd') g hg'
end PositivityTheory.Rg.Rs.C3
