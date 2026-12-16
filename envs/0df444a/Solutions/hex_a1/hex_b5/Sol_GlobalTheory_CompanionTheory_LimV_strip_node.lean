-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LimV.strip_node
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:52:43.695643+00:00
-- url     : https://prove2.me/submissions/2fcafa93-9535-4c33-bfcb-97cc3ce4928d

import Definitions.hex_98.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_InfinitesimalCharacterGlue
import Definitions.hex_7c.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinStable
import Definitions.hex_a4.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRescaledConvergentSubsequenceStatement
import Definitions.hex_39.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalPairTypedStatement
import Definitions.hex_5a.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairSpaceCarriesFlatStatement
import Definitions.hex_94.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatAbsoluteCharacterStatement
import Definitions.hex_5b.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TendstoAbsoluteCharacterOneStatement
import Definitions.hex_ca.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CarriesTwistAbsoluteCharacterStatement
import Definitions.hex_a7.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CarriesTwistStatement
import Definitions.hex_83.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinStableTwistStatement
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinStableInducedSpanStatement
import Definitions.hex_63.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalTypedDiscreteStatement
import Definitions.hex_57.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalTypedExtensionStatement
import Definitions.hex_e1.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalTypedNodeStatement
import Definitions.hex_29.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatNodeFunctionStatement
import Definitions.hex_6c.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CarriesInducedNodeStatement
import Definitions.hex_dc.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LimitVectorIdentity
import Theorems.hex_20.hex_2a.Thm_GlobalTheory_CompanionTheory_LimV_strip_node_inv
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LimV
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.CompanionTheory.LimV
theorem _root_.solution {r s : ℕ} (a : Tr E r) (b : Tr E s) (u : Tr E (r + s)) (h : u.strip = (Tr.node a b).strip) :
    ∃ (u₁ : Tr E r) (u₂ : Tr E s), u = Tr.node u₁ u₂ ∧ u₁.strip = a.strip ∧ u₂.strip = b.strip := by
  obtain ⟨u₁, u₂, h1, h2, h3⟩ := strip_node_inv a b u rfl (heq_of_eq h)
  exact ⟨u₁, u₂, eq_of_heq h1, h2, h3⟩
end GlobalTheory.CompanionTheory.LimV
