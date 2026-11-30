-- Prove2me | solution 1 for GlobalTheory.LamTie.ConjLevel.levelLe_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:07:29.71155+00:00
-- url     : https://prove2.me/submissions/84e92892-9990-4bd5-acca-51020aa7c4bb

import Mathlib
import Definitions.hex_57.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAuxiliaryHeckeCharacter
import Definitions.hex_3c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharUnramifiedInverseSplitPair
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_fd.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelLeConjugateSplit
import Theorems.hex_dd.hex_72.Thm_GlobalTheory_LamTie_ConjLevel_levelLe_of_split
import Theorems.hex_f5.hex_c8.Thm_Formalism_FrobeniusOrbits_isCMField_hostE
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE
import Theorems.hex_9f.hex_8a.Thm_GlobalTheory_ToricDenom_over_below


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.CMVal.Euler GlobalTheory.CMVal.Euler.SplitPair
open GlobalTheory GlobalTheory.LamTie GlobalTheory.LamTie.ConjLevel
variable {E : Type} [Field E] [NumberField E]
open Formalism.BasicNotions GlobalTheory.ToricDenom
namespace GlobalTheory.LamTie.ConjLevel
theorem _root_.solution : ∀ (R : Ranks) (H : Formalism.BasicNotions.Host R) (χ : Formalism.L2.Host.HChar H.E), χ.TrivOn H.F →
    ∀ w w' : HeightOneSpectrum (𝓞 H.E), below w = below w' → Splits (below w) → ∀ n : ℕ, χ.LevelLe w n → χ.LevelLe w' n := by
  intro R H χ hF w w' hw hs n hn
  have : IsCMField H.E := H.isCMField_hostE
  exact levelLe_of_split hF hs (over_below w) (hw ▸ over_below w') hn
end GlobalTheory.LamTie.ConjLevel
