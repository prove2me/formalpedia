-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.WData.t2Space
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:39:16.405592+00:00
-- url     : https://prove2.me/submissions/a72a1d88-435f-4c01-9374-acfe652cda4e

import Definitions.hex_bf.hex_39.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ContinuousOnOfCharts
import Definitions.hex_eb.hex_30.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsClosedOfChartIdeal
import Definitions.hex_20.hex_53.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_WeightedSieveThreeParameter
import Theorems.hex_1c.hex_18.Thm_ReciprocityTheory_AnForm_R_WData_blk_eq
import Theorems.hex_09.hex_7f.Thm_ReciprocityTheory_AnForm_R_WData_continuousOn_coord
import Theorems.hex_3b.hex_eb.Thm_ReciprocityTheory_AnForm_R_WData_continuousOn_fib
import Theorems.hex_64.hex_4a.Thm_ReciprocityTheory_AnForm_R_WData_continuous_blk
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_49.hex_86.Thm_ReciprocityTheory_AnForm_R_WData_fib_eq
import Theorems.hex_44.hex_17.Thm_ReciprocityTheory_AnForm_R_WData_isEmbedding
import Theorems.hex_b4.hex_96.Thm_ReciprocityTheory_AnForm_R_WData_isOpen_alt_bis
import Theorems.hex_05.hex_49.Thm_ReciprocityTheory_AnForm_R_WData_isOpen_overP
import Theorems.hex_ed.hex_7a.Thm_ReciprocityTheory_AnForm_R_WData_lv_self
import Theorems.hex_4f.hex_2b.Thm_ReciprocityTheory_AnForm_R_WData_mem_chartOpen_iff
import Theorems.hex_58.hex_b2.Thm_ReciprocityTheory_AnForm_R_WData_tv_ne_zero_iff
import Theorems.hex_4a.hex_9f.Thm_ReciprocityTheory_AnForm_R_WData_tv_self
import Theorems.hex_a9.hex_4a.Thm_ReciprocityTheory_AnForm_R_blkNorm_ne_zero_iff
import Theorems.hex_32.hex_fe.Thm_ReciprocityTheory_AnForm_R_sep_of_continuousOn
import Theorems.hex_9b.hex_73.Thm_ReciprocityTheory_AnForm_R_vecNorm_ne_zero_iff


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
variable {K : Type} [Fintype K] [Nonempty K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P D : Ideal (MvPolynomial (Σ k, ι k) ℂ)} {hP : IsMultiHomogIdeal P}
namespace ReciprocityTheory.AnForm.R
namespace WData
theorem _root_.solution (w : WData P D hP) : T2Space w.M := by
  refine ⟨fun x y hxy => ?_⟩
  by_cases hcom : ∃ d, x ∈ w.src d ∧ y ∈ w.src d
  · obtain ⟨d, hxd, hyd⟩ := hcom
    have hne : w.coord d x ≠ w.coord d y := by
      intro h
      have h' : (⟨x, hxd⟩ : w.src d) = ⟨y, hyd⟩ := (w.isEmbedding d).injective h
      exact hxy (congrArg Subtype.val h')
    exact sep_of_continuousOn (w.isOpen_alt_bis d) (w.continuousOn_coord d) hxd hyd hne
  push Not at hcom
  obtain ⟨c, hxc⟩ := w.cover x
  obtain ⟨c', hyc'⟩ := w.cover y
  by_cases hblk : ∃ q, w.blk q x ≠ w.blk q y
  · obtain ⟨q, hq⟩ := hblk
    exact sep_of_continuousOn isOpen_univ (w.continuous_blk q).continuousOn trivial trivial hq
  push Not at hblk
  have hy1 : ∀ k, eval (w.coord c' y) (w.lift c' ⟨k, c.1 k⟩) ≠ 0 := by
    intro k
    have h1 : w.blk ⟨k, c.1 k⟩ x ≠ 0 := by
      rw [w.blk_eq _ c x hxc, blkNorm_ne_zero_iff, w.lv_self]
      exact one_ne_zero
    rw [hblk, w.blk_eq _ c' y hyc', blkNorm_ne_zero_iff] at h1
    exact h1
  have hyp : w.π.base y.1 ∈ (chartOpen hP c.1).1 := (w.mem_chartOpen_iff c' y hyc' c.1).mpr hy1
  obtain ⟨j, hyj⟩ : ∃ j, y ∈ w.src ⟨c.1, j⟩ := by
    have h : y.1 ∈ w.π ⁻¹ᵁ (chartOpen hP c.1).1 := hyp
    rw [← w.iSup_pres] at h
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp h
    exact ⟨j, hj⟩
  by_cases hfib : ∃ l, w.fib c.1 l x ≠ w.fib c.1 l y
  · obtain ⟨l, hl⟩ := hfib
    exact sep_of_continuousOn (w.isOpen_overP c.1) (w.continuousOn_fib c.1 l) ⟨c.2, hxc⟩
      ⟨j, hyj⟩ hl
  push Not at hfib
  have h1 : w.fib c.1 j y ≠ 0 := by
    rw [w.fib_eq c.1 j j y hyj, vecNorm_ne_zero_iff, w.tv_self c.1 j y hyj]
    exact one_ne_zero
  rw [← hfib j, w.fib_eq c.1 j c.2 x hxc, vecNorm_ne_zero_iff, w.tv_ne_zero_iff c.1 c.2 j x hxc] at h1
  exact (hcom _ h1 hyj).elim
end WData
end ReciprocityTheory.AnForm.R
