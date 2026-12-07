-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZNuPair.isSubquotient_of_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T18:27:25.161666+00:00
-- url     : https://prove2.me/submissions/ced7c150-8143-481a-b6db-65c642a01202

import Mathlib
import Definitions.hex_64.hex_ec.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_SegmentDerivatives_CuspPairSubGeneric
import Definitions.hex_cc.hex_f2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_GenericProdIff
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_b9.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothIterPhi
import Definitions.hex_50.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousInvAddChar
import Definitions.hex_e0.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsIrrRepInjectiveStatement
import Definitions.hex_ae.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairingTwistedDeterminantSubquotientStatement
import Definitions.hex_47.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhitImgMono
import Definitions.hex_96.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductTransposeInverseDualReverse
import Definitions.hex_3c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JhMultSubAddQuot
import Definitions.hex_de.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLanglandsOfIrreducibleAdmissible
import Definitions.hex_a8.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityOfEquiv
import Definitions.hex_41.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeJacquetTwistedQuotientStatement
import Definitions.hex_b0.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerKernelPullbackJacquetStatement
import Definitions.hex_09.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetThetaReverseBlocksStatement
import Definitions.hex_a2.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerTwoBlockInjectiveIrreducibleStatement
import Definitions.hex_d6.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerTwoBlockSubquotientTensorStatement
import Definitions.hex_8f.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NuPairOfAdmissibility
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_44.hex_78.Thm_GlobalTheory_LeviFactor_FinFixed_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZSeg GlobalTheory.BZMir Zc GlobalTheory.CompanionTheory.BZNuPair Zc.Cos GlobalTheory.CompanionTheory.ThetaProd GlobalTheory.JHMult
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZNuPair
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.BZNuPair
theorem _root_.solution {G H V W : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] {σ : Representation ℂ G W} {ρ : Representation ℂ G V} (θ : H →* G) (hθ : Function.Surjective θ)
    (h : IsSubquotient (σ.comp θ) (ρ.comp θ)) : IsSubquotient σ ρ := by
  obtain ⟨T, f, hf⟩ := h
  let T' : Subrepresentation ρ := ⟨T.toSubmodule, fun g v hv => by
    obtain ⟨c, rfl⟩ := hθ g
    exact T.apply_mem_toSubmodule c hv⟩
  refine ⟨T', .mk f.toLinearMap fun g => ?_, hf⟩
  obtain ⟨c, rfl⟩ := hθ g
  ext v
  exact f.isIntertwining _ _ c v
end GlobalTheory.CompanionTheory.BZNuPair
