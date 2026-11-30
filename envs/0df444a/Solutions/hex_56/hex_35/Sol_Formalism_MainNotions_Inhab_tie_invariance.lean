-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.tie_invariance
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:51:25.39836+00:00
-- url     : https://prove2.me/submissions/9a26d22b-6224-457a-84a2-e0dd9bdafa33

import Definitions.hex_21.hex_12.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesCore
import Definitions.hex_0f.hex_76.Def_Formalism_SharpRestriction_InertJacobiLevels_TieTTwValsOfMem
import Definitions.hex_33.hex_45.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesView
import Theorems.hex_e7.hex_45.Thm_Formalism_MainNotions_Inhab_tie_wPart_V
import Theorems.hex_a7.hex_55.Thm_Formalism_MainNotions_Inhab_tie_gainTot_V
import Theorems.hex_bc.hex_66.Thm_Formalism_MainNotions_Inhab_tie_ioTot_V
import Theorems.hex_7f.hex_e3.Thm_Formalism_MainNotions_Inhab_tie_TTwVals_V

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits
namespace Formalism.MainNotions.Inhab
theorem _root_.solution {D D' : D7} (L0 : SizeData₂ D) (L0' : SizeData₂ D') (X0 : G.Inst D L0) (X0' : G.Inst D' L0')
    (K : G.Consts) (dr dr' : Set ℕ) (len : D.what₂.Word → D.what₂.places.Pl → ℚ)
    (len' : D'.what₂.Word → D'.what₂.places.Pl → ℚ) (hw : 1 ≤ L0.sc.w'' D.R.n) (hw' : 1 ≤ L0'.sc.w'' D'.R.n)
    (hg : ∀ i, ¬ (G.IsResidueClassZero D (D.host.g i) ∨ G.IsSg D (D.host.g i)))
    (hg' : ∀ i, ¬ (G.IsResidueClassZero D' (D'.host.g i) ∨ G.IsSg D' (D'.host.g i)))
    (hu : ∀ w, D.what₂.muAt w = D.what₂.mu0 → ∀ j, 1 ≤ j → j ≤ D.R.m → Fval L0 j w = 0)
    (hu' : ∀ w, D'.what₂.muAt w = D'.what₂.mu0 → ∀ j, 1 ≤ j → j ≤ D'.R.m → Fval L0' j w = 0)
    (hA : allOf X0 = allOf X0') :
    (∀ (t : D.host.TT) (t' : D'.host.TT), (t : D.R.A).val = (t' : D'.R.A).val →
      ∀ j p e, (tieWeightData L0 X0 K dr len hw hg hu).wPart j t p e =
        (tieWeightData L0' X0' K dr' len' hw' hg' hu').wPart j t' p e) ∧
    ∀ p : ℕ, p.Prime →
      gainTot (tieWeightData L0 X0 K dr len hw hg hu) p = gainTot (tieWeightData L0' X0' K dr' len' hw' hg' hu') p ∧
      ioTot (tieWeightData L0 X0 K dr len hw hg hu) p = ioTot (tieWeightData L0' X0' K dr' len' hw' hg' hu') p ∧
      ((UnderSupp L0 p ↔ UnderSupp L0' p) →
        TTwVals (tieWeightData L0 X0 K dr len hw hg hu) p = TTwVals (tieWeightData L0' X0' K dr' len' hw' hg' hu') p) := by
  classical
  refine ⟨fun t t' ht j p e => ?_, fun p hp => ⟨?_, ?_, fun hU => ?_⟩⟩
  · rw [tie_wPart_V, tie_wPart_V, hA, ht]
  · rw [tie_gainTot_V _ _ _ _ _ _ _ _ p hp, tie_gainTot_V _ _ _ _ _ _ _ _ p hp, hA]
  · rw [tie_ioTot_V _ _ _ _ _ _ _ _ p hp, tie_ioTot_V _ _ _ _ _ _ _ _ p hp, hA]
  · rw [tie_TTwVals_V _ _ _ _ _ _ _ _ p hp, tie_TTwVals_V _ _ _ _ _ _ _ _ p hp, hA]
    by_cases h : UnderSupp L0 p
    · rw [if_pos h, if_pos (hU.1 h)]
    · rw [if_neg h, if_neg (fun h' => h (hU.2 h'))]
end Formalism.MainNotions.Inhab
