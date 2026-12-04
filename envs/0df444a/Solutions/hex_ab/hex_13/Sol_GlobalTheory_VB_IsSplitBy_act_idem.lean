-- Prove2me | solution 1 for GlobalTheory.VB.IsSplitBy.act_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T08:49:00.400836+00:00
-- url     : https://prove2.me/submissions/cd4b116a-fcb7-4819-af0f-e120b121c634

import Mathlib
import Definitions.hex_e8.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToBidualNaturalityDualSheafTranspose
import Definitions.hex_33.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsQuasicoherentEigenQuot
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_6f.hex_9a.Thm_GlobalTheory_Cartier_val_res
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_c6.hex_de.Thm_GlobalTheory_Twist_exists_sec_of_cover
import Theorems.hex_94.hex_30.Thm_GlobalTheory_Twist_sec_ext_of_cover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (resG_resG resG_self val_res homOfLinear homOfLinear_app isoOfLinear toMod fun_ext_of_cover exists_fun_of_cover)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM sec_ext_of_cover exists_sec_of_cover germ_resM)
open GlobalTheory.QCoh (IsFiniteQC appLinear appLinear_apply stalkLinear freeModule)
open GlobalTheory GlobalTheory.VB
open scoped TensorProduct
variable {X Y : Scheme.{0}} {F G H : X.Modules} {U V W : X.Opens}
variable {O : Type} [CommRing O] {k : Type} [Field k] {ι : Type}
variable {σ : ι → (O →+* k)}
variable [Algebra k Γ(X, ⊤)] (ρ : O →+* End F)
open GlobalTheory.VB.IsSplitBy
variable [DecidableEq ι] (h : IsSplitBy σ)
namespace GlobalTheory.VB.IsSplitBy
theorem _root_.solution (j : ι) (a : O) : act ρ a ≫ act (tensorAct k ρ) (h.idem j) =
    scal X (σ j) a • act (tensorAct k ρ) (h.idem j) := by
  rw [← h.idem_act ρ j a]
  have := congrArg (tensorAct k ρ) (mul_comm (h.idem j) ((1 : k) ⊗ₜ[ℤ] a))
  rw [map_mul, map_mul] at this
  change act (tensorAct k ρ) _ ≫ _ = _ ≫ act (tensorAct k ρ) _ at this
  rwa [act_tensorAct_tmul, map_one, one_smul] at this
end GlobalTheory.VB.IsSplitBy
