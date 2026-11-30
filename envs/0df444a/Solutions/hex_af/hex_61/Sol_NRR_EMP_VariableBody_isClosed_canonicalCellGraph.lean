-- Prove2me | solution 1 for NRR.EMP.VariableBody.isClosed_canonicalCellGraph
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:47:03.081768+00:00
-- url     : https://prove2.me/submissions/954cda1a-70e3-475f-ad9d-593b61fdb804

import Definitions.hex_b3.hex_89.Def_NRR_EMP_VariableBody_CanonicalCellGraph
import Definitions.hex_24.hex_85.Def_NRR_EMP_VariableBody_ClosedGraph
import Definitions.hex_59.hex_00.Def_NRR_BodySpace_AreaRigidity
import Definitions.hex_5c.hex_0a.Def_NRR_EMP_VariableBody_CanonicalCellContinuity
import Theorems.hex_06.hex_b1.Thm_NRR_ConvexSubbody_eq_of_subset_of_area_eq
import Theorems.hex_35.hex_7c.Thm_NRR_ConvexSubbody_tendsto_area
import Theorems.hex_b6.hex_e8.Thm_NRR_EMP_VariableBody_canonicalCell_area_eq_target
import Theorems.hex_ed.hex_9e.Thm_NRR_EMP_VariableBody_continuous_targetArea
import Theorems.hex_77.hex_c6.Thm_NRR_EMP_VariableBody_isClosed_canonicalCellLowerGraph
import Theorems.hex_f7.hex_59.Thm_NRR_SolidConvexBody_area_pos


set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open Filter Topology
open NRR NRR.EMP NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
namespace NRR.EMP.VariableBody
theorem _root_.solution
    (sites : SiteFamily X n) (hA : 0 < A) (hn : 0 < n)
    (i : Fin n) :
    IsClosed (CanonicalCellGraph (K := K) sites hA hn i) := by
  refine isSeqClosed_iff_isClosed.mp ?_
  intro f a hf hlim
  -- `hf m : (f m).2 = canonicalCell sites hA hn (f m).1 i`.
  -- Step 1: the limit body is contained in the limiting canonical cell (lower-graph closedness).
  have hlower : a ∈ CanonicalCellLowerGraph (K := K) sites hA hn i := by
    refine (isClosed_canonicalCellLowerGraph sites hA hn i).isSeqClosed ?_ hlim
    intro m
    have : (f m).2 = canonicalCell sites hA hn (f m).1 i := hf m
    exact fun y hy => by rw [this] at hy; exact hy
  have hsubset : ((a.2).body : Set Plane) ⊆
      (canonicalCell sites hA hn a.1 i).body := hlower
  -- Step 2: the areas of the cells converge to `a.2.area`.
  have hTsnd : Tendsto (fun m => (f m).2) atTop (𝓝 a.2) :=
    (continuous_snd.tendsto a).comp hlim
  have hT1 : Tendsto (fun m => (f m).2.area) atTop (𝓝 a.2.area) :=
    ConvexSubbody.tendsto_area hTsnd
  -- Each cell area equals the target area of its parent body.
  have hrw : ∀ m, (f m).2.area = targetArea (f m).1.1 n := by
    intro m
    rw [hf m, canonicalCell_area_eq_target]
    rfl
  have hT2 : Tendsto (fun m => (f m).2.area) atTop (𝓝 (targetArea a.1.1 n)) := by
    have hcont : Continuous fun w : BodySpace K A × X => targetArea w.1 n :=
      continuous_targetArea.comp continuous_fst
    have htarget : Tendsto (fun m => targetArea (f m).1.1 n) atTop
        (𝓝 (targetArea a.1.1 n)) :=
      (hcont.tendsto a.1).comp ((continuous_fst.tendsto a).comp hlim)
    exact (tendsto_congr hrw).mpr htarget
  -- Step 3: identify areas and conclude equality via convex-area rigidity.
  have harea_target : a.2.area = targetArea a.1.1 n := tendsto_nhds_unique hT1 hT2
  have hcanon_target : (canonicalCell sites hA hn a.1 i).area = targetArea a.1.1 n := by
    rw [canonicalCell_area_eq_target]; rfl
  have harea : a.2.area = (canonicalCell sites hA hn a.1 i).area := by
    rw [harea_target, hcanon_target]
  have hpos : 0 < (canonicalCell sites hA hn a.1 i).area := by
    rw [hcanon_target, targetArea]
    exact div_pos (BodySpace.area_pos hA a.1.1) (by exact_mod_cast hn)
  show a.2 = canonicalCell sites hA hn a.1 i
  exact ConvexSubbody.eq_of_subset_of_area_eq hsubset harea hpos
end NRR.EMP.VariableBody
