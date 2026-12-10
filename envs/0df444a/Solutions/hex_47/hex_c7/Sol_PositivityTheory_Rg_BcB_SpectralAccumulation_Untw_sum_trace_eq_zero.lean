-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.SpectralAccumulation.Untw.sum_trace_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T04:49:28.418414+00:00
-- url     : https://prove2.me/submissions/043eafc2-1d32-4f27-93fe-36815f57af41

import Definitions.hex_98.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_InfinitesimalCharacterGlue
import Definitions.hex_76.hex_71.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_InfInd2Holds
import Definitions.hex_dd.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceOperatorEigenvalueSum
import Definitions.hex_ef.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieCentralElementTrace
import Definitions.hex_b1.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivSplitCentre
import Definitions.hex_8b.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHasInfCharGL
import Definitions.hex_1d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangeSpehOfDiscreteSeries
import Definitions.hex_b2.hex_eb.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_UntwistedCharacters_HasInfCharGLTopZero
import Theorems.hex_6b.hex_ee.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Untw_trace_eq
import Theorems.hex_9e.hex_ad.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Untw_lie_oneL_eq_zero
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_ba.hex_74.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sum
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_11.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_sum
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_fe.hex_4f.Thm_Formalism_PairingDivisionLocalBalance_GeV_sum
import Theorems.hex_61.hex_f7.Thm_GlobalTheory_CompanionTheory_ClozelLie_lie_oneL_eq_sum_Eop
import Theorems.hex_a9.hex_9d.Thm_GlobalTheory_OneRep_Repr_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField IsDedekindDomain MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.SpectralAccumulation
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Untw
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace PositivityTheory.Rg.BcB.SpectralAccumulation.Untw
theorem _root_.solution {N : ℕ} {V : Submodule ℂ (Sm E N)} (hV : IsDiscrete V) (m : (E →+* ℂ) → Multiset ℂ)
    (hm : ∀ τ, HasInfCharGL V τ (m τ)) : ∑ τ, (m τ).sum = 0 := by
  obtain ⟨φ, hφ, h0⟩ := (Submodule.ne_bot_iff _).1 hV.ne_bot
  have h := lie_oneL_eq_zero φ (hV.sqInt φ hφ).1
  rw [GlobalTheory.CompanionTheory.ClozelLie.lie_oneL_eq_sum_Eop, LinearMap.sum_apply,
    Finset.sum_congr rfl fun τ _ => trace_eq (hm τ) φ hφ, ← Finset.sum_smul] at h
  exact (smul_eq_zero.1 h).resolve_right h0
end PositivityTheory.Rg.BcB.SpectralAccumulation.Untw
