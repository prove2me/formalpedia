-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MatchPow.fU_hecke
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:35:18.346982+00:00
-- url     : https://prove2.me/submissions/e6d4aacd-642f-460a-86f2-97f463e3f0ef

import Mathlib
import Definitions.hex_de.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_MatchT
import Definitions.hex_11.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalAlgebraHolds
import Definitions.hex_e5.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLevelSubgroupProperties
import Definitions.hex_bb.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactSupportDcos
import Definitions.hex_73.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatchingTransferOf
import Theorems.hex_dd.hex_e6.Thm_GlobalTheory_CompanionTheory_MatchPow_fU_left
import Theorems.hex_30.hex_db.Thm_GlobalTheory_CompanionTheory_MatchPow_fU_right
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_93.hex_17.Thm_GlobalTheory_CompanionTheory_IwLevels_isCompact_support_fU
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial
open GlobalTheory.BCT GlobalTheory.UnitaryBC PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.BcB.F.MT
open PositivityTheory.Rg.BcB.F.Eig (lconv)
open PositivityTheory.Rg.BcB.F.U (lpow lone)
open PositivityTheory.Rg.BcN.F2 (mconv)
open Formalism.UG (qV)
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MatchPow
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.CompanionTheory.MatchPow
theorem _root_.solution {w : Pl E} (hw : ¬ IsSplitAt w) {n : ℕ} (b : GLw n w) (ϖ : (w.adicCompletion E)ˣ)
    (l : Fin (n / 2) → ℤ) (hc : Continuous (cj w)) : IsHecke (iwU n w b) (fU n w b ϖ l) :=
  ⟨(GlobalTheory.CompanionTheory.IwLevels.isCompact_support_fU hw n b ϖ l hc).closure,
    fun _ hk x => ⟨fU_left b ϖ l hk x, fU_right b ϖ l hk x⟩⟩
end GlobalTheory.CompanionTheory.MatchPow
