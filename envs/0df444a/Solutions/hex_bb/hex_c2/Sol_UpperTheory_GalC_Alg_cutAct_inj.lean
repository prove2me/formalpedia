-- Prove2me | solution 1 for UpperTheory.GalC.Alg.cutAct_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:31:44.912085+00:00
-- url     : https://prove2.me/submissions/dc2660dd-ad55-46c7-85ce-2f03dd67b799

import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_dc.hex_76.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_ActEqZeroOfQK
import Theorems.hex_e5.hex_25.Thm_UpperTheory_GalC_Alg_cutAct_mk
import Theorems.hex_20.hex_81.Thm_UpperTheory_GalC_Alg_exists_sep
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
variable [Fintype X] (hs : ∀ x y : X, x ≠ y → ∃ f ∈ T, (f : X → O) x ≠ (f : X → O) y)
include hs
namespace UpperTheory.GalC.Alg
theorem _root_.solution (hi : Function.Injective act) : Function.Injective (cutAct T act S) := by
  rw [injective_iff_map_eq_zero]
  intro b hb
  obtain ⟨g, rfl⟩ := resT_surj T S b
  refine Subtype.ext (funext fun x => ?_)
  obtain ⟨f, h0, h1⟩ := exists_sep T hs x.1
  have z : act (f * g) = act 0 := LinearMap.ext fun m => by
    have := cutAct_mk T act S g m
    rw [hb, LinearMap.zero_apply, eq_comm, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_outM] at this
    rw [map_mul, Module.End.mul_apply, this f fun y hy => h1 y fun e => hy (e ▸ x.2), map_zero, LinearMap.zero_apply]
  have := congrArg (fun t : T => (t : X → O) x.1) (hi z)
  simp only [MulMemClass.coe_mul, Pi.mul_apply, ZeroMemClass.coe_zero, Pi.zero_apply] at this
  exact (mul_eq_zero.1 this).resolve_left h0
end UpperTheory.GalC.Alg
