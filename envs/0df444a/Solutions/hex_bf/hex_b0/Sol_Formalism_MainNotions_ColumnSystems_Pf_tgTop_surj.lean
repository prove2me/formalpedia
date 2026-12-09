-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.tgTop_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T00:01:36.09534+00:00
-- url     : https://prove2.me/submissions/767c0ced-c415-4847-a254-f8ff9633e3d1

import Definitions.hex_dc.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RestSegCore
import Definitions.hex_60.hex_a9.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TgProdPlaces
import Theorems.hex_58.hex_90.Thm_Formalism_MainNotions_ColumnSystems_Pf_ev_mem
import Theorems.hex_0a.hex_94.Thm_Formalism_MainNotions_ColumnSystems_Pf_mem_dists
import Theorems.hex_f7.hex_30.Thm_Formalism_MainNotions_ColumnSystems_Pf_next_eq
import Theorems.hex_56.hex_57.Thm_Formalism_MainNotions_ColumnSystems_Pf_odd_covered
import Theorems.hex_ef.hex_73.Thm_Formalism_MainNotions_ColumnSystems_Pf_posAdd_cdist
import Theorems.hex_6c.hex_97.Thm_Formalism_MainNotions_ColumnSystems_Pf_rot_bij


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (X : Loc) (h2 : 2 ≤ numSeg X.TT) : Function.Surjective (tgTop X) := by
  rintro ⟨t, ht⟩
  by_cases he : Even t.val
  · obtain ⟨j0, hj0⟩ := List.mem_iff_get.mp ((ev_mem X.TT t).mpr ⟨ht, he⟩)
    obtain ⟨j, hj⟩ := (rot_bij (numSeg X.TT)).2 j0
    refine ⟨⟨j, none⟩, Subtype.ext ?_⟩
    show segNext X.TT j = t
    rw [next_eq, hj]
    exact hj0
  · obtain ⟨j, hj⟩ := odd_covered X.TT h2 t ht he
    have hs := Finset.mem_filter.mp hj
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp (mem_dists.mpr ⟨t, hs, rfl⟩)
    refine ⟨⟨j, some i⟩, Subtype.ext ?_⟩
    show segPos X.TT j i = t
    unfold segPos
    rw [hi, posAdd_cdist]
end Formalism.MainNotions.ColumnSystems.Pf
