-- Prove2me | solution 1 for UpperTheory.GalC.Alg.finrank_sum_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:19:27.504862+00:00
-- url     : https://prove2.me/submissions/5e07a2cf-15fb-4774-a932-e87fac39fa3f

import Definitions.hex_dc.hex_76.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_ActEqZeroOfQK
import Definitions.hex_d9.hex_56.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_LengthLeOfSpan
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalC UpperTheory.GalC.Alg
open Formalism.BasicNotions TensorProduct
variable {O X M : Type} [CommRing O] [IsDomain O] [AddCommGroup M] [Module O M]
  (T : Subalgebra O (X → O)) (act : T →ₐ[O] Module.End O M) (S : Set X)
  [Fintype X] (hs : ∀ x y : X, x ≠ y → ∃ f ∈ T, (f : X → O) x ≠ (f : X → O) y)
omit [Fintype X]
namespace UpperTheory.GalC.Alg
theorem _root_.solution [Module.Finite O M] (Z : Finset X) :
    Module.finrank (FractionRing O) ↥(⨆ x ∈ (Z : Set X), heckeEig T act x) ≤ ∑ x ∈ Z, heckeMult T act x := by
  classical
  unfold heckeMult
  refine Finset.induction_on Z (by simp) ?_
  intro a s ha ih
  rw [Finset.coe_insert, iSup_insert, Finset.sum_insert ha]
  exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ih _)
end UpperTheory.GalC.Alg
