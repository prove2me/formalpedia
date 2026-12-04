-- Prove2me | solution 1 for UpperTheory.glRelations_hasUniversalProperty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:04:29.05686+00:00
-- url     : https://prove2.me/submissions/725f0537-8882-4cdf-a499-4158ab22008c

import Definitions.hex_3e.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CuspidalFiniteness_HasUnivOfStep
import Definitions.hex_cf.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_CenterEnvelopingGLLeAdjoinQuantumDet
import Definitions.hex_8d.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_GlRelationsHasUniversalProperty
import Theorems.hex_dc.hex_58.Thm_GroundTheory_Automorphic_HarishChandra_U_induction
import Theorems.hex_a4.hex_ba.Thm_GroundTheory_Automorphic_HarishChandra_e_mul_sub_mul
import Theorems.hex_6d.hex_1f.Thm_P2M_GroundTheory_Automorphic_HarishChandra___eq_sum_e_072213ad0100
import Theorems.hex_6e.hex_4e.Thm_UpperTheory_center_envelopingGL_le_adjoin_quantumDet


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Automorphic.HarishChandra
attribute [local instance 100] LieRing.ofAssociativeRing
open UpperTheory.V.Af.CuspFin UpperTheory.V.Af.CuspFin.One
namespace UpperTheory
theorem _root_.solution :
    ∀ n : ℕ, UpperTheory.V.Af.CuspFin.HasUniv Unit n := by
  intro n
  refine ⟨U n, inferInstance, inferInstance, fun _ i j => e (i, j), ⟨fun _ => ?_, fun v v' h => (h rfl).elim⟩,
    ?_, fun A _ _ E' hE => ?_, ?_⟩
  · intro i j k l
    rw [e_mul_sub_mul]
  · refine eq_top_iff.2 fun u hu => ?_
    clear hu
    induction u using U.induction with
    | halg r => exact Subalgebra.algebraMap_mem _ r
    | hι X =>
      rw [ι_eq_sum_e]
      refine Subalgebra.sum_mem _ fun a _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin ?_) _
      exact ⟨(), a.1, a.2, rfl⟩
    | hmul a b ha hb => exact Subalgebra.mul_mem _ ha hb
    | hadd a b ha hb => exact Subalgebra.add_mem _ ha hb
  · refine ⟨UniversalEnvelopingAlgebra.lift ℂ (lie (E' ()) (hE.1 ())), fun v i j => ?_⟩
    rw [e, UniversalEnvelopingAlgebra.lift_ι_apply]
    exact lin_E (E' ()) (i, j)
  · refine (UpperTheory.center_envelopingGL_le_adjoin_quantumDet n).trans (Algebra.adjoin_mono ?_)
    rintro _ ⟨u, rfl⟩
    exact ⟨(), u, rfl⟩
end UpperTheory
