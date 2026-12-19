-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.N3.Pse.iP_sph
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T00:54:01.226496+00:00
-- url     : https://prove2.me/submissions/48e952bf-9bd3-487e-bcfc-b97fe982c806

import Definitions.hex_e8.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_StageLift
import Definitions.hex_af.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_ValuationDetKO
import Definitions.hex_9d.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_IsSmoothCharUnr
import Definitions.hex_c6.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSatakeParameterOfIsSubquotientOfInjective
import Definitions.hex_d7.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalPairIrreducibleUnlinked
import Definitions.hex_55.hex_5d.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnitaryDualGLOfTwo
import Definitions.hex_9e.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialOfIsSubquotient
import Definitions.hex_04.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PrincipalSeriesSubquotientOfCharacters
import Definitions.hex_94.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSubquotientUnramPrinSeriesOfHasSupport
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParIndJacPlacing
import Definitions.hex_6a.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_NoLinkRev
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a4.hex_c3.Thm_PositivityTheory_Rg_BcB_N3_Pee_exists_sph


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.TypeTwo GlobalTheory.ThetaGL GlobalTheory.LocGL ValuativeRel MeasureTheory
open GlobalTheory.TypeTwo.PowIrrProof
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.N3 PositivityTheory.Rg.BcB.N3.Pse
open PositivityTheory.Rg.BcB.N3
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.Rg.BcB.N3.Pse
theorem _root_.solution {n : ℕ} (ξ : Fin n → ℂˣ) : IsSpherical (iP (k := k) ξ) := by
  obtain ⟨f, hf, hf0⟩ := Pee.exists_sph (k := k) n ξ
  exact (Submodule.ne_bot_iff _).2 ⟨f, hf, hf0⟩
end PositivityTheory.Rg.BcB.N3.Pse
