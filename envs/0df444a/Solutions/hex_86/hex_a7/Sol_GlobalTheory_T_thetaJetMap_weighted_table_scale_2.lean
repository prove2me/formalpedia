-- Prove2me | solution 2 for GlobalTheory.T.thetaJetMap_weighted_table_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:06:02.751975+00:00
-- url     : https://prove2.me/submissions/8d1e1695-4482-4f96-8366-722a2b5923d1

import Mathlib
import Definitions.hex_d3.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaJetMapWeightedTableScale
import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_15.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaJetMapWeightedTableScaleStatement
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_d0.hex_59.Thm_GlobalTheory_JetScale_jetMap_weight_scale


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Ker MvPolynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {ι : Type} [Fintype ι] {a b : ℕ} (u : ℂ) (c : ι → ℂ) (J : (DVar ι a b →₀ ℕ) → ℂ) (nn : ι → ℕ) (P : Formalism.L2.DIV.Pol ℂ ι a), jetMap (fun m => u * ((m.prod fun k e => c k.1 ^ e) * J m)) nn P = u • Formalism.GradedWeylDivisibility.blockAct ℂ (fun τ => Matrix.diagonal fun _ : Fin b => c τ) (jetMap J nn P) := by
  first | exact @GlobalTheory.JetScale.jetMap_weight_scale | exact GlobalTheory.JetScale.jetMap_weight_scale | (intros; apply GlobalTheory.JetScale.jetMap_weight_scale <;> assumption)
end _root_.GlobalTheory.T
