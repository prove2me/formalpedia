-- Prove2me | solution 1 for GlobalTheory.HSShort.Supp.finite_of_finite_pts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T19:06:29.210751+00:00
-- url     : https://prove2.me/submissions/d3cc07e5-491e-4d51-be92-6fbed32b5832

import Mathlib
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_ba.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChowFormZeroSetExtensionFieldIffCommonConeZeroStatement
import Definitions.hex_28.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsetOfForallPtMem
import Definitions.hex_fc.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqIsoSpecComp
import Definitions.hex_3e.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearSectionFiniteInOpenOffBadForm
import Theorems.hex_c8.hex_52.Thm_GlobalTheory_Adelic_subset_of_forall_pt_mem
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HSCore GlobalTheory.HSChoice GlobalTheory.HSShort
noncomputable section
open GlobalTheory GlobalTheory.HSShort GlobalTheory.HSShort.Supp
namespace GlobalTheory.HSShort.Supp
theorem _root_.solution {k : Type} [Field k] (S : LinSys k) (hS : S.IsVariety) (Ω : Type) [Field Ω]
    [Algebra k Ω] [IsAlgClosed Ω] (Z : Set S.Y) (hZ : IsClosed Z)
    (h : {x : S.Pt Ω | ptOf x.1 ∈ Z}.Finite) : Z.Finite := by
  haveI := hS.smooth
  haveI : Smooth S.str := SmoothOfRelativeDimension.smooth S.D S.str
  haveI : JacobsonSpace S.Y := LocallyOfFiniteType.jacobsonSpace S.str
  have hf : (Z ∩ closedPoints S.Y).Finite := by
    refine (h.image fun x => ptOf x.1).subset ?_
    rintro y ⟨hyZ, hy⟩
    by_contra hne
    refine subset_of_forall_pt_mem k S hS Ω {y} hy ∅ isOpen_empty (fun x hx => hne ⟨x, ?_, hx⟩) rfl
    have e : ptOf x.1 = y := hx
    change ptOf x.1 ∈ Z
    rw [e]
    exact hyZ
  have hc : IsClosed (Z ∩ closedPoints S.Y) := by
    rw [← Set.biUnion_of_singleton (Z ∩ closedPoints S.Y)]
    exact hf.isClosed_biUnion fun y hy => hy.2
  rw [← JacobsonSpace.closure_inter_closedPoints hZ, hc.closure_eq]
  exact hf
end GlobalTheory.HSShort.Supp
