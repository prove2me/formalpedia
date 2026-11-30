-- Prove2me | solution 1 for UpperTheory.GalC.Alg.map_sum_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:19:15.630136+00:00
-- url     : https://prove2.me/submissions/e0dddcc0-cc35-4983-bdfe-29f57679605f

import Definitions.hex_dc.hex_76.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_ActEqZeroOfQK
import Definitions.hex_d9.hex_56.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_LengthLeOfSpan
import Theorems.hex_9e.hex_7a.Thm_UpperTheory_GalC_Alg_qK_mem
import Theorems.hex_6c.hex_c3.Thm_UpperTheory_GalC_Alg_qK_out


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalC UpperTheory.GalC.Alg
open Formalism.BasicNotions TensorProduct
variable {O X M : Type} [CommRing O] [IsDomain O] [AddCommGroup M] [Module O M]
  (T : Subalgebra O (X → O)) (act : T →ₐ[O] Module.End O M) (S : Set X)
  [Fintype X] (hs : ∀ x y : X, x ≠ y → ∃ f ∈ T, (f : X → O) x ≠ (f : X → O) y)
include hs
namespace UpperTheory.GalC.Alg
theorem _root_.solution (Y : Set X) (Y' : Set S) (h : ∀ x : S, x.1 ∈ Y → x ∈ Y') {v : FractionRing O ⊗[O] M}
    (hv : v ∈ ⨆ x ∈ Y, heckeEig T act x) : qK T act S v ∈ ⨆ x ∈ Y', heckeEig (cutT T S) (cutAct T act S) x := by
  have key : (⨆ x ∈ Y, heckeEig T act x) ≤
      (⨆ x ∈ Y', heckeEig (cutT T S) (cutAct T act S) x).comap (qK T act S) := by
    refine iSup₂_le fun x hx => ?_
    intro u hu
    rw [Submodule.mem_comap]
    by_cases hxS : x ∈ S
    · exact (le_iSup₂ (f := fun (z : S) (_ : z ∈ Y') => heckeEig (cutT T S) (cutAct T act S) z) ⟨x, hxS⟩
        (h ⟨x, hxS⟩ hx)) (qK_mem T act S (x := ⟨x, hxS⟩) hu)
    · rw [qK_out T act S hs hxS hu]
      exact Submodule.zero_mem _
  exact key hv
end UpperTheory.GalC.Alg
