-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.mem_degAt_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:02:53.366136+00:00
-- url     : https://prove2.me/submissions/a59d81a4-519d-4987-afc0-fd02e403da58

import Definitions.hex_65.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscPowerMonomialDegreeAtW
import Definitions.hex_15.hex_a4.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_M0LeBwOfIsW
import Theorems.hex_bb.hex_58.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_segE_mem
import Theorems.hex_e9.hex_3c.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_segE_strictMono
import Theorems.hex_21.hex_28.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_segE_surj
import Theorems.hex_53.hex_59.Thm_Formalism_MainNotions_SelectionLemmas_Pf_degAt_segRen
import Theorems.hex_47.hex_b5.Thm_Formalism_MainNotions_SelectionLemmas_Pf_mem_degAt_segRen_off


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {p n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r}
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution {R : Type} [CommRing R] (j : ℤ) {n : ℕ} {bb : Fin (segN X.F j) → ℕ}
    {A : MvPolynomial (Fin (segN X.F j) × Fin n) R} (hA : A ∈ Pol R n bb) (x : ℤ) :
    DegAt x (Function.extend (segE X.F j) bb 0 x) (segRen X.F j R n A) := by
  by_cases hx : x ∈ X.F.letters j
  · obtain ⟨i, rfl⟩ := segE_surj X.F j hx
    rw [(segE_strictMono X.F j).injective.extend_apply]
    exact degAt_segRen X.F j hA i
  · rw [Function.extend_apply' _ _ _ (by
      rintro ⟨i, rfl⟩
      exact hx (segE_mem X.F j i))]
    exact mem_degAt_segRen_off j A x hx
end Formalism.MainNotions.SelectionLemmas.Pf
