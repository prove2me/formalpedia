-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.L1.facSer_Cg_a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T17:10:31.754668+00:00
-- url     : https://prove2.me/submissions/ec7bdbaa-7ff6-4331-afa7-e7482541552f

import Mathlib
import Definitions.hex_64.hex_f7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModDefs
import Definitions.hex_36.hex_9a.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModBasic
import Definitions.hex_56.hex_6d.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_CoeffRescaleExpandOfNotDvd
import Definitions.hex_d9.hex_de.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModFrobSer
import Definitions.hex_59.hex_8c.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModKronSer
import Theorems.hex_30.hex_ee.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_refl
import Theorems.hex_d9.hex_d0.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_mul
import Theorems.hex_8b.hex_ff.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_sub
import Theorems.hex_9e.hex_9d.Thm_ReciprocityTheory_ChartRestriction_L1_ks_coeffIn_aC
import Theorems.hex_a9.hex_50.Thm_ReciprocityTheory_ChartRestriction_L1_ks_coeffIn_dC
import Theorems.hex_55.hex_53.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_xp_map_int
import Theorems.hex_a6.hex_82.Thm_ReciprocityTheory_ChartRestriction_L1_ks_xp_xp
import Theorems.hex_51.hex_a4.Thm_ReciprocityTheory_ChartRestriction_L1_CoeffIn_mul
import Theorems.hex_8c.hex_23.Thm_ReciprocityTheory_ChartRestriction_L1_CoeffIn_sub
import Theorems.hex_ce.hex_81.Thm_ReciprocityTheory_ChartRestriction_L1_CoeffIn_sub1
import Theorems.hex_34.hex_dd.Thm_ReciprocityTheory_ChartRestriction_L1_CoeffIn_xp
import Theorems.hex_65.hex_52.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_mul
import Theorems.hex_d2.hex_9a.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_sub
import Theorems.hex_0f.hex_9e.Thm_ReciprocityTheory_ChartRestriction_L1_LowUnit_mul
import Theorems.hex_2f.hex_ad.Thm_ReciprocityTheory_ChartRestriction_L1_xp_mul
import Theorems.hex_6c.hex_3a.Thm_ReciprocityTheory_ChartRestriction_L1_xp_sub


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
    Cg p (facSer p (p, 0, 1)) (xp p (aC * dC ^ p - aC ^ p * dC)) := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hsub : ∀ f : PowerSeries ℂ,
      sub1 (zetaC ((p, 0, 1) : ℕ × ℕ × ℕ).2.2 ^ ((p, 0, 1) : ℕ × ℕ × ℕ).2.1)
        (((p, 0, 1) : ℕ × ℕ × ℕ).1 ^ 2) f = xp p (xp p f) := by
    intro f
    simp only [sub1, pow_zero, PowerSeries.rescale_one, RingHom.id_apply]
    exact ks_xp_xp hp0 f
  have hfac : facSer p (p, 0, 1) = xp p (aC * xp p dC - xp p aC * dC) := by
    rw [facSer, hsub, hsub, xp_sub, xp_mul hp0, xp_mul hp0]
  rw [hfac]
  have hd : Cg p (xp p dC) (dC ^ p) := Cg.xp_map_int hp dZ
  have ha : Cg p (xp p aC) (aC ^ p) := Cg.xp_map_int hp aZ
  exact (((Cg.refl (ks_coeffIn_aC _)).mul hd).sub (ha.mul (Cg.refl (ks_coeffIn_dC _)))).xp p
end ReciprocityTheory.ChartRestriction.L1
