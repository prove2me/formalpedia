-- Prove2me | solution 1 for UpperTheory.GalC.Alg.qK_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:46:11.836429+00:00
-- url     : https://prove2.me/submissions/39edacc9-c80b-4dcd-b0c8-acfa288b15f4

import Definitions.hex_dc.hex_76.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_ActEqZeroOfQK
import Definitions.hex_d9.hex_56.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_LengthLeOfSpan
import Theorems.hex_90.hex_b7.Thm_UpperTheory_GalC_Alg_decomp
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_eb.hex_43.Thm_UpperTheory_GalC_Alg_act_eq_zero_of_qK
import Theorems.hex_6c.hex_c3.Thm_UpperTheory_GalC_Alg_qK_out
import Theorems.hex_bd.hex_3a.Thm_UpperTheory_GalC_Alg_sep_mem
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
theorem _root_.solution {v : FractionRing O ⊗[O] M} : qK T act S v = 0 ↔ v ∈ ⨆ x ∈ Sᶜ, heckeEig T act x := by
  constructor
  · intro hv
    obtain ⟨g, d, hd, hg0, hdec⟩ := decomp T act hs
    have hdv : (algebraMap O (FractionRing O) d) • v ∈ ⨆ x ∈ Sᶜ, heckeEig T act x := by
      rw [algebraMap_smul, hdec v]
      refine Submodule.sum_mem _ fun x _ => ?_
      by_cases hx : x ∈ S
      · rw [act_eq_zero_of_qK T act S hv (g x) (fun y hy => hg0 x y (fun h => hy (by rw [h]; exact hx)))]
        exact Submodule.zero_mem _
      · exact (le_iSup₂ (f := fun x (_ : x ∈ Sᶜ) => heckeEig T act x) x hx) (sep_mem T act (hg0 x) v)
    have hd' : algebraMap O (FractionRing O) d ≠ 0 := by
      simpa using (IsFractionRing.injective O (FractionRing O)).ne hd
    have := Submodule.smul_mem _ (algebraMap O (FractionRing O) d)⁻¹ hdv
    rwa [smul_smul, inv_mul_cancel₀ hd', one_smul] at this
  · intro hv
    refine (iSup₂_le (fun x hx => ?_) : (⨆ x ∈ Sᶜ, heckeEig T act x) ≤ LinearMap.ker (qK T act S)) hv
    intro u hu
    exact qK_out T act S hs hx hu
end UpperTheory.GalC.Alg
