-- Prove2me | solution 1 for Formalism.L2.Col.fLoc_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:59:38.509196+00:00
-- url     : https://prove2.me/submissions/e581baae-8a46-461b-ac77-85877afeeedb

import Definitions.hex_f5.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelLocK
import Definitions.hex_58.hex_a8.Def_Formalism_LocalToGlobal_Columns_RecLevelLocF
import Theorems.hex_f2.hex_a6.Thm_Formalism_L2_Col_rll_fLoc_eq_zero
import Theorems.hex_d9.hex_e8.Thm_Formalism_L2_Col_rll_coprime_v
import Theorems.hex_fb.hex_c5.Thm_Formalism_L2_Col_rll_pv_not_unit
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0d.hex_bb.Thm_Formalism_L2_Col_BasePi_coe_ne_zero
import Theorems.hex_a5.hex_c2.Thm_Formalism_L2_Col_BasePi_star_ne_zero
import Theorems.hex_f3.hex_07.Thm_Formalism_L2_Col_rll_baseKer_eq
import Theorems.hex_6e.hex_a2.Thm_Formalism_L2_Col_rll_dualV_eq
import Theorems.hex_f7.hex_31.Thm_Formalism_L2_Col_rll_incl_int
import Theorems.hex_44.hex_8f.Thm_Formalism_L2_Col_rll_mem_loc_dLat
import Theorems.hex_a7.hex_1e.Thm_Formalism_L2_Col_rll_single_mem_Sh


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
theorem _root_.solution (hv : v ∈ plUnder F ST) : fLoc hc n ST v ≠ 0 := by
  intro h0
  obtain ⟨P, hP, hov⟩ := hv
  have hm : (Pi.single (lastIdx n) 1 : Fin n → Rv) ∈ baseDualV hc n ST v := by
    rw [rll_dualV_eq hc n v h]; exact rll_single_mem_Sh n v h _
  have h1 : fLoc hc n ST v ⟨_, hm⟩ = 0 := by rw [h0]; rfl
  rw [rll_fLoc_eq_zero, rll_baseKer_eq n h, rll_mem_loc_dLat n v _ (div_ne_zero h.star_ne_zero h.coe_ne_zero)] at h1
  have h2 : ιv (star pE / pE) * (Pi.single (lastIdx n) 1 : Fin n → Rv) (lastIdx n) ∈ 𝒪v := h1.2
  rw [Pi.single_eq_same, mul_one] at h2
  obtain ⟨a, b, hab⟩ := rll_coprime_v v h
  have e1 : ιv (star pE) = ιv pE * ιv (star pE / pE) := by
    rw [← map_mul, mul_div_cancel₀ _ h.coe_ne_zero]
  refine rll_pv_not_unit v h hP hov (ιv (algebraMap (𝓞 E) E a) + ιv (algebraMap (𝓞 E) E b) * ιv (star pE / pE))
    (add_mem (rll_incl_int v a) (mul_mem (rll_incl_int v b) h2)) ?_
  rw [← hab]
  conv_rhs => rw [e1]
  ring
end Formalism.L2.Col
