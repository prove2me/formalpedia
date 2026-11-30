-- Prove2me | solution 1 for UpperTheory.GalC.Alg.decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:36:47.083484+00:00
-- url     : https://prove2.me/submissions/e28a802e-6de9-4e3f-bacf-f9a8877eb168

import Definitions.hex_dc.hex_76.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_ActEqZeroOfQK
import Definitions.hex_d9.hex_56.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_LengthLeOfSpan
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_20.hex_81.Thm_UpperTheory_GalC_Alg_exists_sep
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
include hs
namespace UpperTheory.GalC.Alg
theorem _root_.solution : ∃ (f : X → T) (d : O), d ≠ 0 ∧ (∀ x y, y ≠ x → (f x : X → O) y = 0) ∧
    ∀ v : FractionRing O ⊗[O] M, d • v = ∑ x, (act (f x)).baseChange (FractionRing O) v := by
  classical
  choose f hf0 hf1 using exists_sep T hs
  set d : O := ∏ x, (f x : X → O) x with hd
  let g : X → T := fun x => (∏ y ∈ Finset.univ.erase x, (f y : X → O) y) • f x
  have hg0 : ∀ x y, y ≠ x → (g x : X → O) y = 0 := by
    intro x y hyx
    simp [g, hf1 x y hyx]
  have hsum : (∑ x, g x) = d • (1 : T) := by
    apply Subtype.ext
    funext z
    simp only [AddSubmonoidClass.coe_finset_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
      OneMemClass.coe_one, Pi.one_apply, mul_one]
    rw [Finset.sum_eq_single z]
    · simp only [g, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
      rw [hd, Finset.prod_erase_mul _ _ (Finset.mem_univ z)]
    · intro x _ hxz
      exact hg0 x z (Ne.symm hxz)
    · intro h
      exact absurd (Finset.mem_univ z) h
  refine ⟨g, d, ?_, hg0, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun x _ => hf0 x
  · intro v
    have hlin : ∀ s : Finset X, ∑ x ∈ s, (act (g x)).baseChange (FractionRing O) v =
        (act (∑ x ∈ s, g x)).baseChange (FractionRing O) v := by
      intro s
      refine Finset.induction_on s (by simp) ?_
      intro a s ha ih
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, map_add, LinearMap.baseChange_add, LinearMap.add_apply]
    rw [hlin, hsum, map_smul, map_one, LinearMap.baseChange_smul, LinearMap.smul_apply]
    simp
end UpperTheory.GalC.Alg
