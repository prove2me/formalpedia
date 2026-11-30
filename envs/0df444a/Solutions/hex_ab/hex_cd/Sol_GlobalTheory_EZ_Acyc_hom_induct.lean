-- Prove2me | solution 1 for GlobalTheory.EZ.Acyc.hom_induct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:44:56.329416+00:00
-- url     : https://prove2.me/submissions/8998407a-a3cd-4473-91d6-23249a8ccd07

import Mathlib
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTotalBiChains
import Definitions.hex_ed.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwOCommD
import Definitions.hex_e6.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BisimplicialOperatorChainsAcyclicPositiveDegree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits Opposite AlgebraicTopology GlobalTheory.EZ
noncomputable section
open GlobalTheory GlobalTheory.EZ GlobalTheory.EZ.Acyc
open GlobalTheory.EZ.AWChain
namespace GlobalTheory.EZ.Acyc
theorem _root_.solution {a b p q : ℕ} (P : (bo a b ⟶ bo p q) → Prop) (h0 : P 0)
    (hadd : ∀ f g, P f → P g → P (f + g)) (hsm : ∀ (r : ℤ) f, P f → P (r • f))
    (hb : ∀ α β, P (bop α β)) (f : bo a b ⟶ bo p q) : P f := by
  induction f using Finsupp.induction_linear with
  | zero => exact h0
  | add f g hf hg => exact hadd _ _ hf hg
  | single g r =>
    have e : (Finsupp.single g r : bo a b ⟶ bo p q) = r • bop g.1.unop g.2.unop := by
      change Finsupp.single g r = r • Finsupp.single (g : Ix a b p q) (1 : ℤ)
      rw [Finsupp.smul_single_one]
    rw [e]
    exact hsm _ _ (hb _ _)
end GlobalTheory.EZ.Acyc
