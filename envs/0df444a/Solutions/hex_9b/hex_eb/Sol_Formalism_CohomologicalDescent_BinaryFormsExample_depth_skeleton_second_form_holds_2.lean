-- Prove2me | solution 2 for Formalism.CohomologicalDescent.BinaryFormsExample.depth_skeleton_second_form_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:05:34.938192+00:00
-- url     : https://prove2.me/submissions/a7d353d7-26a1-4b3e-8c30-1843f33b0c20

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Theorems.hex_53.hex_5a.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_good_part_holds
import Theorems.hex_49.hex_c3.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_iota_injective_holds
import Theorems.hex_cd.hex_51.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_nabla_criterion_holds
import Theorems.hex_2f.hex_37.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_dual_stable_holds
import Theorems.hex_b0.hex_10.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_mem_shapes_holds
import Theorems.hex_78.hex_3b.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_shape_divisibility_field_holds
import Theorems.hex_30.hex_bf.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_unit_clause_holds
import Theorems.hex_39.hex_d0.Thm_Formalism_CohomologicalDescent_Symmetrization_generators_satisfy_gl_relations
import Theorems.hex_23.hex_01.Thm_Formalism_CohomologicalDescent_Symmetrization_lemma_d_skeleton_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.BinaryFormsExample
open Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.BinaryFormsExample
theorem _root_.solution : LemmaDSkeleton2 := by
  intro O K V P q _ _ _ _ _ _ _ _ _ _ S B n w lam2 DelL Mt xi lam l e i' H ν hν v hv hvr hvν
  obtain ⟨z, rfl⟩ := hvr
  obtain ⟨hd1, hd2, hd3⟩ := shape_divisibility_field_holds O K (Fintype.card P) w n q lam2 H.le_w
  have h3b : ∀ z : Tens (Fin q) P S.W n, toSym K (AA K S.EW n S.w z) ∈
      ⨆ τ : {τ // τ ∈ LD.shapes (Fintype.card P) w n lam2}, Mt τ.1 := by
    intro z
    have hg := (good_part_holds K (Fin q) P S.W {τ // τ ∈ shapesAll (Fintype.card P) n lam2} S.EW (generators_satisfy_gl_relations S) n
      (fun τ => Mt τ.1) (fun τ a => (((shapePoly lam2 τ.1).coeff a.val : ℤ) : K))
      (fun τ a z hz => H.eigen τ.1 τ.2 a z hz) (by rw [iSup_subtype]; exact H.decomp) S.w
      {τ | τ.1 ∈ LD.shapes (Fintype.card P) w n lam2}
      (fun τ hτ => by rw [H.scalar]; exact hd3 τ.1 τ.2 hτ)).1 z
    refine (iSup₂_le fun τ hτ => ?_ :
      _ ≤ ⨆ τ : {τ // τ ∈ LD.shapes (Fintype.card P) w n lam2}, Mt τ.1) hg
    exact le_iSup (fun τ : {τ // τ ∈ LD.shapes (Fintype.card P) w n lam2} => Mt τ.1) ⟨τ.1, hτ⟩
  have hmain : (l ^ e * ((LD.Dn (Fintype.card P) w n lam2 : ℤ) : O)) • S.mu n z ∈ S.DeltaN n DelL := by
    have := lemma_d_skeleton_holds O K V P (Fin q) {τ // τ ∈ LD.shapes (Fintype.card P) w n lam2} S n (w : O)
      (NablaL S B DelL) DelL (fun τ => Mt τ.1) (fun τ a => (((shapePoly lam2 τ.1).coeff a.val : ℤ) : K))
      ((DnPoly (Fintype.card P) w n lam2).map (Int.castRingHom O)) xi lam l e i'
      (by rw [H.scalar, map_natCast])
      (dual_stable_holds O K V P (Fin q) S B DelL H.contra H.stable)
      (iota_injective_holds K V P (Fin q) S B H.contra H.generated H.nondeg n)
      (fun τ a z hz => H.eigen τ.1 ((mem_shapes_holds (Fintype.card P) w n q lam2 τ.1).1 τ.2).1 a z hz)
      (fun τ => hd1 τ.1 τ.2) h3b H.dominant H.expL ν hν z hvν
      ((nabla_criterion_holds O K V P (Fin q) S B DelL H.contra n z).1 hv)
    rwa [hd2] at this
  exact ⟨hmain, fun a η hη hD => unit_clause_holds O V _ l _ η e a _ hη hD hmain⟩
end Formalism.CohomologicalDescent.BinaryFormsExample
