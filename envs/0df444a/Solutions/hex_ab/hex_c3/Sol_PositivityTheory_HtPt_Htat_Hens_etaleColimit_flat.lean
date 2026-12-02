-- Prove2me | solution 1 for PositivityTheory.HtPt.Htat.Hens.etaleColimit.flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T16:02:20.303777+00:00
-- url     : https://prove2.me/submissions/91b0b8e7-5b43-44d9-8b54-1d02bbafbcd1

import Mathlib
import Definitions.hex_0e.hex_71.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHensA
import Definitions.hex_aa.hex_61.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHens
import Theorems.hex_09.hex_e1.Thm_PositivityTheory_HtPt_Htat_Hens_etaleColimit_exists_hom_eq_of_of_eq
import Theorems.hex_b1.hex_b7.Thm_PositivityTheory_HtPt_Htat_Hens_etaleColimit_exists_of_finset


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat PositivityTheory.HtPt.Htat.Hens
open CategoryTheory Polynomial IsLocalRing TensorProduct
open PositivityTheory.HtPt.Htat.Hens.etaleColimit
open PointedEtale
variable {R : Type} [CommRing R] {K : Type} [Field K] [Algebra R K]
namespace PositivityTheory.HtPt.Htat.Hens.etaleColimit
theorem _root_.solution : Module.Flat R (etaleColimit R K) := by
  classical
  refine Module.Flat.of_forall_isTrivialRelation fun {l f x} h => ?_
  obtain ⟨X, hX⟩ := exists_of_finset (Finset.univ.image x)
  choose x' hx' using fun i => hX (x i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have h0 : of X (∑ i, f i • x' i) = of X 0 := by
    rw [map_zero, ← h, ← ofAlgHom_apply, map_sum]
    simp only [map_smul, ofAlgHom_apply, hx']
  obtain ⟨Y, g, hg⟩ := exists_hom_eq_of_of_eq h0
  rw [map_zero, map_sum] at hg
  simp only [map_smul] at hg
  obtain ⟨k, a, y, h1, h2⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := R) (M := Y) (f := f)
    (x := fun i => g.alg (x' i)) hg
  refine ⟨k, a, fun j => of Y (y j), fun i => ?_, h2⟩
  rw [← hx', ← of_map g, show g.alg (x' i) = _ from h1 i, ← ofAlgHom_apply, map_sum]
  simp only [map_smul, ofAlgHom_apply]
end PositivityTheory.HtPt.Htat.Hens.etaleColimit
