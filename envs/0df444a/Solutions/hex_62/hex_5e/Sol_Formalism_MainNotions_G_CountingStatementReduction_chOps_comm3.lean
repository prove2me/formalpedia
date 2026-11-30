-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.chOps_comm3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:02:31.09888+00:00
-- url     : https://prove2.me/submissions/9d847775-d68f-4d7d-839f-16422b35de87

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_dc.hex_a3.Thm_Formalism_MainNotions_G_CountingStatementReduction_subOps_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
variable {K : Type} [Field K] [CharZero K] {N r n : ℕ}
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution (D : Formalism.BasicNotions.D7) (LL : ChainLetters N)
    (hRep : ∀ j, IsGLRep (Formalism.MainNotions.flipOneThree.chOps (R := K) (r := r) LL j))
    (hRep' : ∀ j, IsGLRep (Formalism.MainNotions.flipOneThree.chOps' (R := K) (r := r) LL j)) (j j' : ℕ) (hjj : j ≤ j') :
    (∀ T T' e e', IsIsoProjSet (Formalism.MainNotions.flipOneThree.chOps (r := r) (R := K) LL j) T e →
        IsIsoProjSet (Formalism.MainNotions.flipOneThree.chOps (r := r) (R := K) LL j') T' e' → e * e' = e' * e) ∧
      (∀ T T' e e', IsIsoProjSet (Formalism.MainNotions.flipOneThree.chOps (r := r) (R := K) LL j) T e →
        IsIsoProjSet (Formalism.MainNotions.flipOneThree.chOps' (r := r) (R := K) LL j') T' e' → e * e' = e' * e) ∧
      (∀ T T' e e', IsIsoProjSet (Formalism.MainNotions.flipOneThree.chOps' (r := r) (R := K) LL j) T e →
        IsIsoProjSet (Formalism.MainNotions.flipOneThree.chOps' (r := r) (R := K) LL j') T' e' → e * e' = e' * e) := by
  have hS : {i : Fin N | (i : ℕ) < j} ⊆ {i : Fin N | (i : ℕ) < j'} := fun i hi => lt_of_lt_of_le hi hjj
  refine ⟨fun T T' e e' he he' => ?_, fun T T' e e' he he' => ?_, fun T T' e e' he he' => ?_⟩
  · exact subOps_comm D (⟨LL.vec⟩ : Letters (Fin N)) _ _ hS id id (fun a => ⟨a, rfl⟩) (hRep j) (hRep j') T T' e e' he he'
  · exact subOps_comm D (⟨LL.vec⟩ : Letters (Fin N)) _ _ hS id (Fin.castLE (Nat.sub_le r 1))
      (fun a => ⟨Fin.castLE (Nat.sub_le r 1) a, rfl⟩) (hRep j) (hRep' j') T T' e e' he he'
  · exact subOps_comm D (⟨LL.vec⟩ : Letters (Fin N)) _ _ hS (Fin.castLE (Nat.sub_le r 1))
      (Fin.castLE (Nat.sub_le r 1)) (fun a => ⟨a, rfl⟩) (hRep' j) (hRep' j') T T' e e' he he'
end Formalism.MainNotions.G.CountingStatementReduction
