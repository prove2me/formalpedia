-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_BZDerivJac_isSubquotient_twist__96ba644d0380
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:08:03.886559+00:00
-- url     : https://prove2.me/submissions/8459b2e6-f0ef-4c58-b06b-ff6b3b867c9e

import Mathlib
import Definitions.hex_5d.hex_aa.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_SegmentDerivatives_DerivJac
import Definitions.hex_79.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_ProdIrrFiniteLength
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_49.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicTwistedKernelDerivativeZeroStatement
import Definitions.hex_8e.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetPhiMinusEquiv
import Definitions.hex_c6.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionMirabolicTwistedKernelStatement
import Definitions.hex_8b.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviIrreducibleTensorDecompositionStatement
import Definitions.hex_5b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupercuspidalSupportUniqueGL
import Definitions.hex_b7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IrreducibleSubquotientParabolicProductTwoFiniteL
import Definitions.hex_97.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_JacquetModuleFiniteLength
import Definitions.hex_3c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JhMultSubAddQuot
import Definitions.hex_0a.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeJacquetHolds
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir GlobalTheory.SplitWeil GlobalTheory.JHMult
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZDerivJac
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.BZDerivJac
theorem _root_.solution {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {σ : Representation ℂ G W} {ρ : Representation ℂ G V} (h : IsSubquotient σ ρ) (χ : G →* ℂˣ) :
    IsSubquotient (twist σ χ) (twist ρ χ) := by
  obtain ⟨R, f, hf⟩ := h
  refine ⟨⟨R.toSubmodule, fun g v hv => ?_⟩, ⟨f.toLinearMap, fun g => LinearMap.ext fun v => ?_⟩, hf⟩
  · rw [twist_apply]
    exact R.toSubmodule.smul_mem _ (R.apply_mem_toSubmodule g hv)
  · show f.toLinearMap ((χ g : ℂ) • R.toRepresentation g v) = (χ g : ℂ) • σ g (f v)
    rw [map_smul]
    exact congrArg _ (f.isIntertwining _ _ g v)
end GlobalTheory.CompanionTheory.BZDerivJac
