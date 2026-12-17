-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnitarySide.hasVals_conj_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:27:28.508067+00:00
-- url     : https://prove2.me/submissions/785a8c75-b17b-47e8-96ef-2c1df5d2fb15

import Mathlib
import Definitions.hex_f1.hex_59.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_LocalMatchingOfAssemblyHypotheses
import Definitions.hex_d0.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantCosetTwistedConjugacy
import Definitions.hex_e5.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLevelSubgroupProperties
import Definitions.hex_12.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularTwistedOrbitLocalFiniteness
import Definitions.hex_9a.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharpolyConjDiagonal
import Theorems.hex_1d.hex_7b.Thm_GlobalTheory_CompanionTheory_UnitarySide_charpoly_conj_diagonal
import Theorems.hex_b6.hex_e1.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M4
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_c0.hex_f8.Thm_GlobalTheory_Glob_ExtraTie_ne_zero
import Theorems.hex_f6.hex_73.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CharacterValuation_UnitAt_ne_zero
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_9c.hex_67.Thm_GlobalTheory_SmGL_val_diagT
import Theorems.hex_cc.hex_70.Thm_GlobalTheory_UnitLemma_Unr_IsUnrExt_ne_zero
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial Matrix
open GlobalTheory.BCT GlobalTheory.UnitaryBC Formalism.UG
open PositivityTheory.Rg.Bc.ArchbcB.B.M4 PositivityTheory.Rg.Bc.ArchbcB.B.M4.Tw
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitarySide
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.CompanionTheory.UnitarySide
theorem _root_.solution (w : Pl E) (n : ℕ) (c : GLw n w) (u : Fin n → (w.adicCompletion E)ˣ)
    (a : Fin n → ℤ) (hu : ∀ i, ordL (u i : w.adicCompletion E) = a i) (g : GLw n w)
    (hg : g = c * GlobalTheory.SmGL.diagT (w.adicCompletion E) (Fin n) u * c⁻¹) :
    HasVals g.val.charpoly a :=
  ⟨fun i => (u i : w.adicCompletion E),
    charpoly_conj_diagonal c _ g _ (GlobalTheory.SmGL.val_diagT _ _) hg,
    fun i => ⟨(u i).ne_zero, hu i⟩⟩
end GlobalTheory.CompanionTheory.UnitarySide
