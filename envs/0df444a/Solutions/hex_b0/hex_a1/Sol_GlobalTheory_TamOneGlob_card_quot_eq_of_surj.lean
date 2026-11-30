-- Prove2me | solution 1 for GlobalTheory.TamOneGlob.card_quot_eq_of_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:05:29.713189+00:00
-- url     : https://prove2.me/submissions/c2577a9b-97f6-4911-a000-a329383455b5

import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_35.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCountEqCardCongruenceQuotient
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
noncomputable section
open GlobalTheory GlobalTheory.TamOneGlob
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
namespace GlobalTheory.TamOneGlob
theorem _root_.solution {α β : Type} (r : α → α → Prop) (s : β → β → Prop) (hs : Equivalence s) (f : α → β)
    (hf : Function.Surjective f) (h : ∀ a b, r a b ↔ s (f a) (f b)) : Nat.card (Quot r) = Nat.card (Quot s) := by
  refine Nat.card_congr (Equiv.ofBijective (Quot.map f fun a b hab => (h a b).1 hab) ⟨?_, ?_⟩)
  · intro p q
    induction p using Quot.ind with | mk a => ?_
    induction q using Quot.ind with | mk b => ?_
    intro hpq
    exact Quot.sound ((h a b).2 (hs.eqvGen_iff.1 (Quot.eqvGen_exact hpq)))
  · intro q
    induction q using Quot.ind with | mk x => ?_
    obtain ⟨a, rfl⟩ := hf x
    exact ⟨Quot.mk _ a, rfl⟩
end GlobalTheory.TamOneGlob
