-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.InjRL.suppL_bdL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:41:50.075001+00:00
-- url     : https://prove2.me/submissions/296d9c1e-f40c-4493-aa38-c001c64ed89e

import Mathlib
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
import Definitions.hex_98.hex_2b.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_WtProj
import Definitions.hex_31.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveRestrictionOfBdsqVanish
import Theorems.hex_a0.hex_f9.Thm_GlobalTheory_CompanionTheory_InjRL_annL_ne
import Theorems.hex_40.hex_ff.Thm_GlobalTheory_CompanionTheory_InjRL_triL_ne
import Theorems.hex_7b.hex_b2.Thm_GlobalTheory_CompanionTheory_InjRL_bdL_ne
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InjRL
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CompanionTheory.InjRL
theorem _root_.solution {S : Lt n → Prop}
    (hS : ∀ l m k : Lt n, S l → S m → l.2.1.2 = m.2.1.1 → k.1 = xor l.1 m.1 → k.2.1 = (l.2.1.1, m.2.1.2) → S k)
    (E1 E2 : Fin n → Fin n → Module.End ℂ V) {x : Cq n V} (hx : SuppL S x) : SuppL S (bdL S E1 E2 x) := by
  intro A hA e he
  rcases bdL_ne S E1 E2 x A hA with ⟨l, -, h1⟩ | ⟨l, m, k, ht, h1⟩
  · exact hx _ (annL_ne h1).2 e (mem_insert_of_mem he)
  · have h5 := (triL_ne h1).2.2.2
    by_cases hk : e = k
    · subst hk
      exact hS l m e (hx _ h5 l (mem_insert_self _ _)) (hx _ h5 m (mem_insert_of_mem (mem_insert_self _ _))) ht.2.2.1
        ht.2.2.2.1 (Prod.ext ht.2.2.2.2.1 ht.2.2.2.2.2)
    · exact hx _ h5 e (mem_insert_of_mem (mem_insert_of_mem (mem_erase.2 ⟨hk, he⟩)))
end GlobalTheory.CompanionTheory.InjRL
