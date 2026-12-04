-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PartialBesselProperness.foldT_transl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:19:57.920562+00:00
-- url     : https://prove2.me/submissions/4a36a0ae-0012-44f5-bcd9-9b50f9d40ce0

import Definitions.hex_44.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbWords
import Definitions.hex_4a.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftFubiniNormalizedTower
import Definitions.hex_af.hex_15.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RdVZeroOfVanish
import Theorems.hex_65.hex_c0.Thm_Formalism_FourierDecayAlt_P_PartialBesselProperness_rdV_transl
import Theorems.hex_bf.hex_d9.Thm_Formalism_FourierDecayAlt_P_CapelliWordSumExpansion_EH_apply
import Theorems.hex_04.hex_42.Thm_P2M_Formalism_FourierDecayAlt_P_CapelliWordSumExpansion_top_apply__d377369294b5


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PartialBesselProperness
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k p ρ n : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
open Formalism.FourierDecayAlt.P.CapelliWordSumExpansion
namespace Formalism.FourierDecayAlt.P.PartialBesselProperness
theorem _root_.solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (s : B.Mat k n) :
    ∀ (ts : List (ℂ × Fin (2 * n + k + 1) × Fin (2 * n + k + 1))) (Ψ : B.Mat k n → E),
      foldT ts (fun g => Ψ (s * g)) = fun g => foldT ts Ψ (s * g)
  | [], _ => rfl
  | t :: ts, Ψ => by
    have e0 : ∀ f : B.Mat k n → E, foldT (t :: ts) f = Top (Q.EH k n) t.1 t.2.1 t.2.2 (foldT ts f) := fun f => rfl
    funext g
    rw [e0, e0, top_apply', top_apply', EH_apply, EH_apply, solution s ts Ψ, rdV_transl, rdV_transl]
end Formalism.FourierDecayAlt.P.PartialBesselProperness
