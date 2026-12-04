-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_RPositionAdd_proof_13dc38e435bf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T12:45:46.093567+00:00
-- url     : https://prove2.me/submissions/c02ca086-cbdf-4c1e-b339-8916483fc127

import Mathlib
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_63.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AMixSt
import Definitions.hex_3d.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsWellDefined
import Definitions.hex_83.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PRSlotAdd
import Theorems.hex_30.hex_06.Thm_P2M_GroundTheory_Heights__Heights_Inter_arInt_snoc_tensor_66e94ac2868a
import Theorems.hex_85.hex_50.Thm_P2M_GroundTheory_Heights__Heights_Inter_geoNum_snoc_tensor_2ad64a4ba390
import Theorems.hex_55.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_divSuppArith


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
open Classical
namespace GroundTheory.Heights₂.Heights.Inter
namespace RPositionAdd
theorem _root_.solution (hFF : FibreFiniteStatement) (hInt : PtsIntegrableStatement) :
    RPositionAdd.Statement := by
  intro K _ ι _ I P n L A C B s hI hP hL hA hC hB hs
  let term : HermLine ι → Ideal (MRing ι) → ℝ := fun X W =>
    (multAt (P ⊔ Ideal.span {s}) W : ℝ) *
      (if IsHorizontal W then I W (n + 1) (Fin.snoc L X)
        else (geoNum (n + 1) W (fun j => ((Fin.snoc L X : Fin (n + 1) → HermLine ι) j).a) : ℝ) * Real.log (charOf W))
  have e : ∀ X, recR I P (Fin.snoc L X) B s =
      (∑ᶠ W ∈ divSupp P s, term X W) - arInt P s B (Fin.snoc L X) := fun X => rfl
  have key : ∀ W ∈ divSupp P s, term (A.tensor C) W = term A W + term C W := by
    intro W hW
    simp only [term]
    split_ifs with hh
    · rw [hI W L A C ((divSuppArith K ι P (n + 1) B s W hP hs hW).1 hh) hL hA hC]; ring
    · rw [geoNum_snoc_tensor L A C W]; push_cast; ring
  rw [e, e, e, finsum_mem_congr rfl key, finsum_mem_add_distrib (divSupp_finite P s),
    arInt_snoc_tensor hFF hInt L hP hL hA hC hB hs]
  ring
end RPositionAdd
end GroundTheory.Heights₂.Heights.Inter
