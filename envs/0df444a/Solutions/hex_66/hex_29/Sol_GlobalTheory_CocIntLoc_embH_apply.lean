-- Prove2me | solution 1 for GlobalTheory.CocIntLoc.embH_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:57:31.625027+00:00
-- url     : https://prove2.me/submissions/e716fe62-865a-4d0c-8671-01ff516252ff

import Mathlib
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_c4.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianCocycleIntegralOfLocal
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Ker
open Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.L2.Th1.H
noncomputable section
open GlobalTheory GlobalTheory.CocIntLoc
variable {E : Type} [Field E] [NumberField E] [StarRing E] {ι : Type} [Fintype ι] {a b : ℕ}
namespace GlobalTheory.CocIntLoc
theorem _root_.solution (emb : ι → E →+* ℂ) (δ : ℂ) (x : HomE E a b) (τ : ι) (i : Fin b) (j : Fin a) :
    embH emb δ x τ i j = δ * emb τ (x (Pi.single j 1) i) := rfl
end GlobalTheory.CocIntLoc
