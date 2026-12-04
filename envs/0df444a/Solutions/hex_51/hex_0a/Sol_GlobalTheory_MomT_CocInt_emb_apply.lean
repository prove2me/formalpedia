-- Prove2me | solution 1 for GlobalTheory.MomT.CocInt.emb_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:32:06.987581+00:00
-- url     : https://prove2.me/submissions/66e29cf9-b547-4b05-a537-e413c18f3e37

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_3d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeisenbergCocycleFormIntegralSelfDual
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.CocInt
variable {X : Fields} (A : Amb X) {a b : ℕ}
namespace GlobalTheory.MomT.CocInt
theorem _root_.solution (x : HomE X.E a b) (τ : X.Tau) (i : Fin b) (j : Fin a) :
    emb A x τ i j = A.δ * X.embC A.σ₀ τ (x (Pi.single j 1) i) := rfl
end GlobalTheory.MomT.CocInt
