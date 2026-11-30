-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.GenPf.goodCoeffs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:59:18.533739+00:00
-- url     : https://prove2.me/submissions/93cafdf4-e2ac-43b2-a337-0abe6a5b9136

import Definitions.hex_3d.hex_b4.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalFormOfThreeInputs
import Definitions.hex_a3.hex_f5.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GeneratorBoundOfHypotheses
import Theorems.hex_81.hex_70.Thm_Formalism_MainNotions_N_Ln34_GenPf_isDVR
import Theorems.hex_d4.hex_21.Thm_Formalism_MainNotions_N_Ln34_GenPf_isFractionRing
import Theorems.hex_e4.hex_88.Thm_Formalism_MainNotions_N_Ln34_GenPf_natCard_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.GenPf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
variable {l : ℕ} [Fact l.Prime]
namespace Formalism.MainNotions.N.Ln34.GenPf
theorem _root_.solution (P : LocPrime l) (K LL : FinExt l) (hg : Good K 1 LL)
    (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) [Fintype (↥K.1 →ₐ[ℚ_[l]] ↥LL.1)] :
    GoodCoeffs (K := ↥K.1) (Qp := ℚ_[l]) (LL := ↥LL.1) (O := ↥(OL LL)) (V := T.V) := by
  refine ⟨⟨LL.2, ?_⟩, inferInstance, inferInstance, isDVR P LL, isFractionRing LL⟩
  rw [Fintype.card_eq_nat_card, natCard_emb K LL hg]
end Formalism.MainNotions.N.Ln34.GenPf
