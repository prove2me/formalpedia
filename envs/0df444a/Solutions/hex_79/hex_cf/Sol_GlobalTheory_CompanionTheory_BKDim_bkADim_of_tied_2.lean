-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.BKDim.bkADim_of_tied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:51:38.943483+00:00
-- url     : https://prove2.me/submissions/2eb9f731-7a45-44ba-886a-a4e789fb220a

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_6b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoRightExact
import Definitions.hex_c8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsComponentEquiv
import Definitions.hex_b3.hex_92.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_LinearRelationExactSequenceDimStatement
import Definitions.hex_f8.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_TmulOneMemDcris
import Theorems.hex_97.hex_2c.Thm_GlobalTheory_CompanionTheory_BKDim_finrank_eq
import Theorems.hex_d3.hex_05.Thm_GlobalTheory_CompanionTheory_BKDim_finite_periods
import Theorems.hex_24.hex_b2.Thm_GlobalTheory_T_crystalline_coboundary_lift
import Theorems.hex_f5.hex_05.Thm_GlobalTheory_T_exists_blochKato_cocycle_of_crys_deRham_pair
import Theorems.hex_d8.hex_bb.Thm_GlobalTheory_T_tensor_fundamental_exact_sequence_crystalline


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
open TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BKDim
namespace GlobalTheory.CompanionTheory.BKDim
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P),
    LocTied l P AI → ∀ K : FinExt l, LocalSituation.bkADim (P.PD K) := by
  intro l _ P AI T K LL _ _ _ O _ _ hO A hdr
  haveI := hO.2.1
  obtain ⟨hD, hR⟩ := finite_periods T K LL A.ρ
  exact finrank_eq (P.PD K) A.ρ hD hR
    (GlobalTheory.T.tensor_fundamental_exact_sequence_crystalline l P AI T K LL A.V).2
    (fun d₁ h₁ d₂ h₂ => GlobalTheory.T.exists_blochKato_cocycle_of_crys_deRham_pair l P AI T K LL O hO A d₁ h₁ d₂ h₂)
    (fun c x hx => GlobalTheory.T.crystalline_coboundary_lift l P AI T K LL O hO A hdr c x hx)
end GlobalTheory.CompanionTheory.BKDim
