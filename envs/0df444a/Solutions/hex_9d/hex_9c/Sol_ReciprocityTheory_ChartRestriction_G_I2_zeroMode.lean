-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.zeroMode
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T12:45:31.160289+00:00
-- url     : https://prove2.me/submissions/cef4f51c-c94b-4619-97c7-023bfcba71e7

import Definitions.hex_d7.hex_06.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ShortVectorBoundLeKappa
import Definitions.hex_bb.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TofUMapSqSmul
import Definitions.hex_e1.hex_53.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ZmNorm
import Definitions.hex_cd.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ZmMem
import Definitions.hex_e1.hex_c9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_L2NonnegGT
import Theorems.hex_01.hex_60.Thm_ReciprocityTheory_ChartRestriction_G_I2_ZM_Ib_det_ne
import Theorems.hex_9d.hex_cf.Thm_ReciprocityTheory_ChartRestriction_G_I2_ZM_Ib_mem
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_b6.hex_b4.Thm_ReciprocityTheory_ChartRestriction_G_I2_zm_mem
import Theorems.hex_c2.hex_3d.Thm_ReciprocityTheory_ChartRestriction_G_I2_zm_norm
import Theorems.hex_da.hex_bc.Thm_ReciprocityTheory_ChartRestriction_G_I2_zm_pt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField Complex MeasureTheory
noncomputable section
variable {E : Type} [Field E] [NumberField E]
namespace ReciprocityTheory.ChartRestriction.G.I2
theorem _root_.solution [IsCMField E] {X : PT E} {DF : ℕ} {P : Par X DF} {I : Submodule ℤ (Vsp X.dim)}
    (hI : IsSplit P I) (hP : Ext.PackingCount) {s : (Fin 1 → Vsp X.dim) → ℂ} (hs : s ∈ X.Sec 1 1) :
    ∃ β ∈ (Col.YB hI hP 1).Sec 1,
      (∀ w : Vsp X.dim, ∀ T M : ℝ, (∀ F : Finset (Vsp X.dim), (∀ y ∈ F, ∃ x ∈ X.L, y = uMap I x) →
          ∑ y ∈ F, Real.exp (-Real.pi * ‖uMap I w - y‖ ^ 2) ≤ T) →
        (∀ t, (Col.YB hI hP 1).ptN2 1 β t ≤ M) →
        Real.sqrt (X.ptN2 1 s fun _ => w) ≤ Real.sqrt M * T) ∧
      ∃ a : Fin (Module.finrank ℝ (IR I)) → IR I, (∀ i, (a i : Vsp X.dim) ∈ I) ∧
        (Col.ob (IR I)).toBasis.det a ≠ 0 ∧
        |(Col.ob (IR I)).toBasis.det a| * (2 : ℝ) ^ (-(Module.finrank ℝ (IR I) : ℝ) / 2) *
          (Col.YB hI hP 1).l2 1 β ≤ X.l2 1 s :=
  ⟨ZM.zmB hI s, zm_mem hI hP hs, fun w T M hT hM => zm_pt hI hP hs w T M hT hM, ZM.Ib hI,
    ZM.Ib_mem hI, ZM.Ib_det_ne hI, zm_norm hI hP hs⟩
end ReciprocityTheory.ChartRestriction.G.I2
