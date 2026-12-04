-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.opOrder_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:03:10.293971+00:00
-- url     : https://prove2.me/submissions/870fa820-5611-490b-adbd-b87d8debb402

import Definitions.hex_69.hex_34.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_EvQTrJBFF
import Definitions.hex_13.hex_37.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFFinal
import Definitions.hex_ae.hex_36.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_Vander
import Definitions.hex_a5.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFCoreNS
import Definitions.hex_a0.hex_45.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NfTieHatSOf
import Theorems.hex_8c.hex_ad.Thm_Formalism_FourierDecayAlt_P_WordLiftInduction_word


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.MainStatements.NFTie
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
noncomputable section
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] {o : ℕ} (Dop : B.DiffOp k r Wp Wq)
    (h : ∀ T ∈ Dop, T.word.length ≤ o) : B.opOrder Dop ≤ o := by
  induction Dop with
  | nil => exact Nat.zero_le _
  | cons T l ih => exact max_le (h T List.mem_cons_self) (ih fun T' hT' => h T' (List.mem_cons_of_mem _ hT'))
end Formalism.FourierDecayAlt.P.NormalFormRelations
