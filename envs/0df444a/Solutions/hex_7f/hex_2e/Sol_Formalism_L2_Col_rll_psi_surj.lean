-- Prove2me | solution 1 for Formalism.L2.Col.rll_psi_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:42:01.471802+00:00
-- url     : https://prove2.me/submissions/4f61d91a-72c6-450f-93b6-cda82757b4b4

import Definitions.hex_f5.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelLocK
import Definitions.hex_58.hex_a8.Def_Formalism_LocalToGlobal_Columns_RecLevelLocF
import Theorems.hex_fc.hex_3d.Thm_Formalism_L2_Col_rll_rho_incl_mul
import Theorems.hex_84.hex_a0.Thm_Formalism_L2_Col_rll_rho_one
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a5.hex_c2.Thm_Formalism_L2_Col_BasePi_star_ne_zero
import Theorems.hex_6e.hex_a2.Thm_Formalism_L2_Col_rll_dualV_eq
import Theorems.hex_f7.hex_31.Thm_Formalism_L2_Col_rll_incl_int
import Theorems.hex_44.hex_8f.Thm_Formalism_L2_Col_rll_mem_loc_dLat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
open Formalism.UG Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] {ST : Finset (Pl E)} {π : 𝓞 E} (v : HeightOneSpectrum (𝓞 F))
local notation "Rv" => E ⊗[F] v.adicCompletion F
local notation "ιv" => inclE (F := F) (E := E) (v.adicCompletion F)
local notation "𝒪v" => Formalism.BasicNotions.intV E v
local notation "pE" => algebraMap (𝓞 E) E π
variable (h : BasePi ST π)
include h
namespace Formalism.L2.Col
theorem _root_.solution {P : Pl E} (hov : IsOver v P) : Function.Surjective (rll_psi hc n v h P) := by
  intro c
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
  have e0 : ιv (star pE) * ιv ((star pE)⁻¹ * algebraMap (𝓞 E) E r) = ιv (algebraMap (𝓞 E) E r) * ((1 : 𝒪v) : Rv) := by
    rw [← map_mul, mul_inv_cancel_left₀ h.star_ne_zero]
    exact (mul_one _).symm
  have hm : (Pi.single (lastIdx n) (ιv ((star pE)⁻¹ * algebraMap (𝓞 E) E r)) : Fin n → Rv) ∈ baseDualV hc n ST v := by
    rw [rll_dualV_eq hc n v h, rll_mem_loc_dLat n v _ h.star_ne_zero]
    refine ⟨fun i hi => by rw [Pi.single_eq_of_ne hi]; exact zero_mem _, ?_⟩
    rw [Pi.single_eq_same, e0]
    exact mul_mem (rll_incl_int v r) (one_mem _)
  refine ⟨⟨_, hm⟩, ?_⟩
  have e1 : (⟨_, rll_last_mem hc n v h ⟨_, hm⟩⟩ : 𝒪v) =
      ⟨ιv (algebraMap (𝓞 E) E r) * ((1 : 𝒪v) : Rv), mul_mem (rll_incl_int v r) (one_mem _)⟩ := by
    apply Subtype.ext
    show ιv (star pE) * (Pi.single (lastIdx n) (ιv ((star pE)⁻¹ * algebraMap (𝓞 E) E r)) : Fin n → Rv) (lastIdx n) = _
    rw [Pi.single_eq_same, e0]
  show rll_rho v P _ = _
  rw [e1, rll_rho_incl_mul, rll_rho_one v hov, mul_one]
end Formalism.L2.Col
