-- Prove2me | solution 1 for Formalism.L2.Col.rll_sub_mem_Ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:28:02.425513+00:00
-- url     : https://prove2.me/submissions/33cc8d42-c48a-4681-9602-88de4ba1bc26

import Definitions.hex_68.hex_7f.Def_Formalism_LocalToGlobal_Columns_RecLevelLocT
import Definitions.hex_f5.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelLocK
import Theorems.hex_f7.hex_31.Thm_Formalism_L2_Col_rll_incl_int
import Theorems.hex_ab.hex_48.Thm_Formalism_L2_Col_rll_cp_mul
import Theorems.hex_e2.hex_29.Thm_Formalism_L2_Col_rll_maps_Sh
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0d.hex_bb.Thm_Formalism_L2_Col_BasePi_coe_ne_zero
import Theorems.hex_a5.hex_c2.Thm_Formalism_L2_Col_BasePi_star_ne_zero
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
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] {ST : Finset (Pl E)} (π : 𝓞 E) (v : HeightOneSpectrum (𝓞 F))
local notation "Rv" => E ⊗[F] v.adicCompletion F
local notation "ιv" => inclE (F := F) (E := E) (v.adicCompletion F)
local notation "𝒪v" => Formalism.BasicNotions.intV E v
local notation "pE" => algebraMap (𝓞 E) E π
variable {π}
variable (h : BasePi ST π)
include h
namespace Formalism.L2.Col
theorem _root_.solution {g : GL (Fin n) Rv} (hg : rowLocalCondition n π v g)
    (hcol : ∀ i, i ≠ lastIdx n → ∃ s ∈ 𝒪v, (g : Matrix (Fin n) (Fin n) Rv) i (lastIdx n) = ιv (star pE) * s)
    (z : Fin n → Rv) (hz : z ∈ Formalism.L2.Herm.locL v (rll_dLat n (star pE))) :
    (g : Matrix (Fin n) (Fin n) Rv) *ᵥ z - z ∈ Formalism.L2.Herm.locL v (rll_dLat n (star pE / pE)) := by
  have hgz := rll_maps_Sh n v h hg.1 hcol z hz
  rw [rll_mem_loc_dLat n v _ h.star_ne_zero] at hz hgz
  rw [rll_mem_loc_dLat n v _ (div_ne_zero h.star_ne_zero h.coe_ne_zero)]
  refine ⟨fun i hi => sub_mem (hgz.1 i hi) (hz.1 i hi), ?_⟩
  have e : (g : Matrix (Fin n) (Fin n) Rv) *ᵥ z - z = ((g : Matrix (Fin n) (Fin n) Rv) - 1) *ᵥ z := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  rw [e]
  show ιv (star pE / pE) * ∑ j, ((g : Matrix (Fin n) (Fin n) Rv) (lastIdx n) j - (1 : Matrix (Fin n) (Fin n) Rv) (lastIdx n) j) * z j ∈ 𝒪v
  rw [Finset.mul_sum]
  refine sum_mem fun j _ => ?_
  obtain ⟨s, hs, e1⟩ := hg.2 j
  rw [e1, mul_assoc, rll_cp_mul v h]
  by_cases hj : j = lastIdx n
  · subst hj
    rw [mul_left_comm]; exact mul_mem hs hz.2
  · exact mul_mem (rll_incl_int v (cO E π)) (mul_mem hs (hz.1 j hj))
end Formalism.L2.Col
