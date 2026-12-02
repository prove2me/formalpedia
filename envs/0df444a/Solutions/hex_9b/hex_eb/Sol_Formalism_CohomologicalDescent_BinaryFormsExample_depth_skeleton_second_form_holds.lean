-- Prove2me | solution 1 for Formalism.CohomologicalDescent.BinaryFormsExample.depth_skeleton_second_form_holds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T07:32:11.938441+00:00
-- url     : https://prove2.me/submissions/13f38420-114d-4f96-92ef-f9eb1419242e

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Theorems.hex_49.hex_c3.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_iota_injective_holds
import Theorems.hex_2f.hex_37.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_dual_stable_holds
import Theorems.hex_cd.hex_51.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_nabla_criterion_holds
import Theorems.hex_53.hex_5a.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_good_part_holds
import Theorems.hex_78.hex_3b.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_shape_divisibility_field_holds
import Theorems.hex_30.hex_bf.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_unit_clause_holds
import Theorems.hex_b0.hex_10.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_mem_shapes_holds
import Theorems.hex_23.hex_01.Thm_Formalism_CohomologicalDescent_Symmetrization_lemma_d_skeleton_holds
import Theorems.hex_39.hex_d0.Thm_Formalism_CohomologicalDescent_Symmetrization_generators_satisfy_gl_relations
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

theorem solution : LemmaDSkeleton2 := by
  intro O K V P q _ _ _ _ _ _ _ _ _ _ S B n w lam2 DelL Mt xi lam l e i' hIn ν hν v hvdual hvrange hvwt
  obtain ⟨z, rfl⟩ := hvrange
  have hSDF := shape_divisibility_field_holds O K (Fintype.card P) w n q lam2 hIn.le_w
  set good := LD.shapes (Fintype.card P) w n lam2 with hgood
  have hsub : ∀ τ ∈ good, τ ∈ shapesAll (Fintype.card P) n lam2 :=
    fun τ hτ => ((mem_shapes_holds (Fintype.card P) w n q lam2 τ).mp hτ).1
  have hw : S.w = algebraMap O K (w : O) := by rw [hIn.scalar, map_natCast]
  have hAA : ∀ z : Tens (Fin q) P S.W n,
      toSym K (AA K S.EW n S.w z) ∈ ⨆ τ : ↥good, Mt τ.1 := by
    intro z
    have hGP := good_part_holds K (Fin q) P S.W ↥(shapesAll (Fintype.card P) n lam2)
      S.EW (Symmetrization.generators_satisfy_gl_relations S) n (fun τ => Mt τ.1)
      (fun τ a => (((shapePoly lam2 τ.1).coeff a.val : ℤ) : K))
      (fun τ a z h => hIn.eigen τ.1 τ.2 a z h)
      (by rw [← hIn.decomp, iSup_subtype'])
      S.w {τ | τ.1 ∈ good}
      (fun τ hτ => by rw [hIn.scalar]; exact hSDF.2.2 τ.1 τ.2 hτ)
    have h1 := hGP.1 z
    have hle : (⨆ τ ∈ {τ : ↥(shapesAll (Fintype.card P) n lam2) | τ.1 ∈ good}, Mt τ.1) ≤
        ⨆ τ : ↥good, Mt τ.1 :=
      iSup₂_le fun τ hτ => le_iSup_of_le ⟨τ.1, hτ⟩ le_rfl
    exact hle h1
  have hmain := Symmetrization.lemma_d_skeleton_holds O K V P (Fin q) ↥good S n
    (w : O) (NablaL S B DelL) DelL (fun τ => Mt τ.1)
    (fun τ a => (((shapePoly lam2 τ.1).coeff a.val : ℤ) : K))
    ((DnPoly (Fintype.card P) w n lam2).map (Int.castRingHom O)) xi lam l e i'
    hw
    (dual_stable_holds O K V P (Fin q) S B DelL hIn.contra hIn.stable)
    (iota_injective_holds K V P (Fin q) S B hIn.contra hIn.generated hIn.nondeg n)
    (fun τ a z h => hIn.eigen τ.1 (hsub τ.1 τ.2) a z h)
    (fun τ => hSDF.1 τ.1 τ.2)
    hAA hIn.dominant hIn.expL ν hν z hvwt
    ((nabla_criterion_holds O K V P (Fin q) S B DelL hIn.contra n z).mp hvdual)
  rw [hSDF.2.1] at hmain
  exact ⟨hmain, fun a η hη hD => unit_clause_holds O V (S.DeltaN n DelL) l _ η e a _ hη hD hmain⟩

