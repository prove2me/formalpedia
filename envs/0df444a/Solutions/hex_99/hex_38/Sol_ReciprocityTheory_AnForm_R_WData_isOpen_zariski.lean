-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.WData.isOpen_zariski
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:58:08.241334+00:00
-- url     : https://prove2.me/submissions/ddd9b84f-3355-4a1c-a8f5-22a946348233

import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Definitions.hex_01.hex_44.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_BijOnClosedPointsOfIsIso
import Definitions.hex_e5.hex_6c.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsBasicOpenCover
import Definitions.hex_eb.hex_30.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsClosedOfChartIdeal
import Theorems.hex_9a.hex_af.Thm_ReciprocityTheory_AnForm_R_AffPres_mem_basicOpen_iff_eval
import Theorems.hex_20.hex_a5.Thm_ReciprocityTheory_AnForm_R_AffPres_exists_basicOpen_cover
import Theorems.hex_96.hex_78.Thm_ReciprocityTheory_AnForm_R_WData_coord_of_mem
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open MvPolynomial AlgebraicGeometry CategoryTheory
noncomputable section
variable {K : Type} [Fintype K] [Nonempty K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P D : Ideal (MvPolynomial (Σ k, ι k) ℂ)} {hP : IsMultiHomogIdeal P}
open ReciprocityTheory.AnForm.R.WData
variable (w : WData P D hP)
namespace ReciprocityTheory.AnForm.R.WData
theorem _root_.solution (O : w.W.Opens) : IsOpen {x : w.M | x.1 ∈ O} := by
  have key : {x : w.M | x.1 ∈ O} = ⋃ c : w.Idx, ⋃ g ∈ Classical.choose
      ((w.pres c.1 c.2).exists_basicOpen_cover O),
      w.src c ∩ w.coord c ⁻¹' {z | eval z g ≠ 0} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, exists_prop]
    constructor
    · intro hxO
      obtain ⟨c, hc⟩ := w.cover x
      obtain ⟨g, hg, hxg⟩ := (Classical.choose_spec
        ((w.pres c.1 c.2).exists_basicOpen_cover O) x.1 hc).1 hxO
      refine ⟨c, g, hg, hc, ?_⟩
      rw [w.coord_of_mem c x hc]
      exact ((w.pres c.1 c.2).mem_basicOpen_iff_eval g x.1 hc x.2).1 hxg
    · rintro ⟨c, g, hg, hc, hne⟩
      rw [w.coord_of_mem c x hc] at hne
      exact (Classical.choose_spec ((w.pres c.1 c.2).exists_basicOpen_cover O) x.1 hc).2
        ⟨g, hg, ((w.pres c.1 c.2).mem_basicOpen_iff_eval g x.1 hc x.2).2 hne⟩
  rw [key]
  refine isOpen_iUnion fun c => isOpen_iUnion fun g => isOpen_iUnion fun _ => ?_
  exact TopologicalSpace.isOpen_generateFrom_of_mem
    ⟨c, {z | eval z g ≠ 0}, isOpen_ne_fun (MvPolynomial.continuous_eval g) continuous_const, rfl⟩
end ReciprocityTheory.AnForm.R.WData
