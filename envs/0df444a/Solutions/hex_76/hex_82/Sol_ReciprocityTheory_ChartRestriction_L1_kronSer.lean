-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.L1.kronSer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:32:57.465377+00:00
-- url     : https://prove2.me/submissions/85003b41-4955-4656-997c-b1ef229a5e3d

import Mathlib
import Definitions.hex_64.hex_f7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModDefs
import Definitions.hex_36.hex_9a.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModBasic
import Definitions.hex_56.hex_6d.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_CoeffRescaleExpandOfNotDvd
import Definitions.hex_d9.hex_de.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModFrobSer
import Definitions.hex_59.hex_8c.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModKronSer
import Theorems.hex_24.hex_e0.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_trans
import Theorems.hex_d9.hex_d0.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_mul
import Theorems.hex_e2.hex_89.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_prod
import Theorems.hex_60.hex_1b.Thm_ReciprocityTheory_ChartRestriction_L1_Tm_prime
import Theorems.hex_1c.hex_7c.Thm_ReciprocityTheory_ChartRestriction_L1_Tm_prime_notMem
import Theorems.hex_e4.hex_7d.Thm_ReciprocityTheory_ChartRestriction_L1_Tm_prime_inj
import Theorems.hex_b3.hex_94.Thm_ReciprocityTheory_ChartRestriction_L1_facSer_Cg_a
import Theorems.hex_37.hex_57.Thm_ReciprocityTheory_ChartRestriction_L1_facSer_Cg_b
import Theorems.hex_eb.hex_1b.Thm_ReciprocityTheory_ChartRestriction_L1_pow_Cg
import Theorems.hex_51.hex_a4.Thm_ReciprocityTheory_ChartRestriction_L1_CoeffIn_mul
import Theorems.hex_fa.hex_72.Thm_ReciprocityTheory_ChartRestriction_L1_CoeffIn_prod
import Theorems.hex_34.hex_dd.Thm_ReciprocityTheory_ChartRestriction_L1_CoeffIn_xp
import Theorems.hex_65.hex_52.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_mul
import Theorems.hex_0f.hex_9e.Thm_ReciprocityTheory_ChartRestriction_L1_LowUnit_mul
import Theorems.hex_42.hex_c3.Thm_ReciprocityTheory_ChartRestriction_L1_LowUnit_prod
import Theorems.hex_72.hex_a1.Thm_ReciprocityTheory_ChartRestriction_L1_xp_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical UpperHalfPlane MatrixGroups CongruenceSubgroup Manifold
open ModularForm EisensteinSeries ModularFormClass UpperHalfPlane Formalism.L2.Th1.CM
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
namespace ReciprocityTheory.ChartRestriction.L1
theorem _root_.solution {p : ℕ} (hp : p.Prime) :
    ∃ w : PowerSeries ℂ, CoeffIn (Rm p) w ∧
      prodSer p + xp p ((aC * dC ^ p - aC ^ p * dC) ^ 2) = PowerSeries.C (1 - zetaC p) * w := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hprod : prodSer p = facSer p (p, 0, 1) * ∏ b ∈ Finset.range p, facSer p (1, b, p) := by
    rw [prodSer, Tm_prime hp, Finset.prod_insert (Tm_prime_notMem hp),
      Finset.prod_image (fun b _ b' _ h => Tm_prime_inj p h)]
  have hB : Cg p (∏ b ∈ Finset.range p, facSer p (1, b, p))
      (∏ _b ∈ Finset.range p, (xp p aC * dC - aC * xp p dC)) :=
    Cg.prod _ _ _ fun b _ => facSer_Cg_b hp b
  rw [Finset.prod_const, Finset.card_range] at hB
  have hC := (facSer_Cg_a hp).mul (hB.trans (pow_Cg hp))
  rw [← hprod] at hC
  obtain ⟨-, w, hw, hwe⟩ := hC
  refine ⟨w, hw, ?_⟩
  rw [hwe, xp_pow hp0]
  ring
end ReciprocityTheory.ChartRestriction.L1
