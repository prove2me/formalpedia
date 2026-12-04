-- Prove2me | solution 1 for Formalism.L2.Col.rll_Row_of_maps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:44:17.701427+00:00
-- url     : https://prove2.me/submissions/ee54c5e4-9a38-4744-a1dd-dacb0827f1e2

import Definitions.hex_68.hex_7f.Def_Formalism_LocalToGlobal_Columns_RecLevelLocT
import Definitions.hex_f5.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelLocK
import Theorems.hex_f7.hex_31.Thm_Formalism_L2_Col_rll_incl_int
import Theorems.hex_44.hex_20.Thm_Formalism_L2_Col_rll_mulVec_single
import Theorems.hex_0a.hex_15.Thm_Formalism_L2_Col_rll_pinv_mul
import Theorems.hex_ab.hex_48.Thm_Formalism_L2_Col_rll_cp_mul
import Theorems.hex_a7.hex_1e.Thm_Formalism_L2_Col_rll_single_mem_Sh
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0d.hex_bb.Thm_Formalism_L2_Col_BasePi_coe_ne_zero
import Theorems.hex_a5.hex_c2.Thm_Formalism_L2_Col_BasePi_star_ne_zero
import Theorems.hex_44.hex_8f.Thm_Formalism_L2_Col_rll_mem_loc_dLat
import Theorems.hex_6c.hex_ee.Thm_Formalism_UG_P_afsplit_one_mem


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
theorem _root_.solution {g : GL (Fin n) Rv}
    (H1 : ∀ z ∈ Formalism.L2.Herm.locL v (rll_dLat n pE⁻¹), (g : Matrix (Fin n) (Fin n) Rv) *ᵥ z ∈ Formalism.L2.Herm.locL v (rll_dLat n pE⁻¹))
    (H2 : ∀ z ∈ Formalism.L2.Herm.locL v (rll_dLat n (star pE)),
      (g : Matrix (Fin n) (Fin n) Rv) *ᵥ z ∈ Formalism.L2.Herm.locL v (rll_dLat n (star pE)))
    (H3 : ∀ z ∈ Formalism.L2.Herm.locL v (rll_dLat n (star pE)),
      (g : Matrix (Fin n) (Fin n) Rv) *ᵥ z - z ∈ Formalism.L2.Herm.locL v (rll_dLat n (star pE / pE))) :
    rowLocalCondition n π v g := by
  have hint : ∀ i j, (g : Matrix (Fin n) (Fin n) Rv) i j ∈ 𝒪v := by
    intro i j
    by_cases hi : i = lastIdx n
    · subst hi
      have hz : (Pi.single j (ιv pE) : Fin n → Rv) ∈ Formalism.L2.Herm.locL v (rll_dLat n pE⁻¹) := by
        rw [rll_mem_loc_dLat n v _ (inv_ne_zero h.coe_ne_zero)]
        refine ⟨fun i _ => ?_, ?_⟩
        · by_cases hi : i = j
          · subst hi; rw [Pi.single_eq_same]; exact rll_incl_int v π
          · rw [Pi.single_eq_of_ne hi]; exact zero_mem _
        · by_cases hj : lastIdx n = j
          · subst hj
            rw [Pi.single_eq_same, ← map_mul, inv_mul_cancel₀ h.coe_ne_zero, map_one]; exact one_mem _
          · rw [Pi.single_eq_of_ne hj, mul_zero]; exact zero_mem _
      have h1 := H1 _ hz
      rw [rll_mem_loc_dLat n v _ (inv_ne_zero h.coe_ne_zero)] at h1
      have h2 := h1.2
      rwa [rll_mulVec_single, mul_comm _ (ιv pE), rll_pinv_mul v h] at h2
    · have h1 := H2 _ (rll_single_mem_Sh n v h j)
      rw [rll_mem_loc_dLat n v _ h.star_ne_zero] at h1
      have h2 := h1.1 i hi
      rwa [rll_mulVec_single, mul_one] at h2
  refine ⟨hint, fun j => ?_⟩
  obtain ⟨a, b, hab⟩ := h.cop
  have hab' : ιv (algebraMap (𝓞 E) E a) * ιv pE + ιv (algebraMap (𝓞 E) E b) * ιv (star pE) = 1 := by
    rw [← algebraMap_cO, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add, hab, map_one, map_one]
  have h1 := H3 _ (rll_single_mem_Sh n v h j)
  rw [rll_mem_loc_dLat n v _ (div_ne_zero h.star_ne_zero h.coe_ne_zero)] at h1
  have h2 := h1.2
  rw [Pi.sub_apply, rll_mulVec_single, mul_one] at h2
  have e0 : (Pi.single j 1 : Fin n → Rv) (lastIdx n) = (1 : Matrix (Fin n) (Fin n) Rv) (lastIdx n) j := by
    rw [Matrix.one_apply, Pi.single_apply]
  rw [e0] at h2
  set d := (g : Matrix (Fin n) (Fin n) Rv) (lastIdx n) j - (1 : Matrix (Fin n) (Fin n) Rv) (lastIdx n) j with hd
  have hdi : d ∈ 𝒪v := sub_mem (hint _ _) (afsplit_one_mem _ _ _)
  have e1 : ιv (star pE) * d = ιv pE * (ιv (star pE / pE) * d) := by
    rw [mul_left_comm, rll_cp_mul v h]
  refine ⟨ιv (algebraMap (𝓞 E) E a) * d + ιv (algebraMap (𝓞 E) E b) * (ιv (star pE / pE) * d),
    add_mem (mul_mem (rll_incl_int v a) hdi) (mul_mem (rll_incl_int v b) h2), ?_⟩
  calc d = (ιv (algebraMap (𝓞 E) E a) * ιv pE + ιv (algebraMap (𝓞 E) E b) * ιv (star pE)) * d := by rw [hab', one_mul]
    _ = ιv (algebraMap (𝓞 E) E a) * ιv pE * d + ιv (algebraMap (𝓞 E) E b) * (ιv (star pE) * d) := by ring
    _ = _ := by rw [e1]; ring
end Formalism.L2.Col
