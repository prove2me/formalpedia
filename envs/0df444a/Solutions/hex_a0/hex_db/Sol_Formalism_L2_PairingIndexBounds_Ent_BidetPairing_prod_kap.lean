-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.BidetPairing.prod_kap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:55:51.034199+00:00
-- url     : https://prove2.me/submissions/d6ea6bfd-1b28-490b-b47a-7bfc68ebb360

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
import Theorems.hex_ce.hex_a8.Thm_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_prod_colH
import Theorems.hex_03.hex_f0.Thm_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_kap_antitone
import Theorems.hex_ac.hex_e1.Thm_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_colH_kap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.L2.G.Pend
open Formalism.L2.PairingIndexBounds.Ent.BidetPairing
variable {n : ℕ} {μ : Fin n → ℕ}
namespace Formalism.L2.PairingIndexBounds.Ent.BidetPairing
theorem _root_.solution {M : Type*} [CommMonoid M] (hμ : Antitone μ) (c : ℕ) (hc : ∀ t, μ t ≤ c) (F : ℕ → M)
    (hF : F 0 = 1) :
    ∏ k : Fin c, F (n - colH μ k.val) =
      ∏ s : Fin n, F (s.val + 1) ^ ((fun t : Fin n => c - μ t.rev) s - nuNext (fun t : Fin n => c - μ t.rev) s) := by
  refine Eq.trans ?_ (prod_colH (kap_antitone hμ c) c (fun t => Nat.sub_le _ _) F hF)
  exact Fintype.prod_equiv Fin.revPerm _ _ fun k => by rw [colH_kap c hc k, Fin.revPerm_apply]
end Formalism.L2.PairingIndexBounds.Ent.BidetPairing
