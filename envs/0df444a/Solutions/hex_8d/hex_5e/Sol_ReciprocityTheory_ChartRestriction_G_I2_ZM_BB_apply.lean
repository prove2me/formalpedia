-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.ZM.BB_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T12:25:58.306066+00:00
-- url     : https://prove2.me/submissions/f45c335d-2bee-4b73-9dcd-3be33ea53122

import Definitions.hex_cf.hex_27.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_FibreParseval
import Definitions.hex_de.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TopLeSpanBf
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField MeasureTheory Col
noncomputable section
variable {E : Type} [Field E] [NumberField E]
open ReciprocityTheory.ChartRestriction.G.I2.ZM
variable [IsCMField E] {X : PT E} {DF : ℕ} {P : Par X DF} {I : Submodule ℤ (Vsp X.dim)}
namespace ReciprocityTheory.ChartRestriction.G.I2.ZM
theorem _root_.solution (hI : IsSplit P I) (hP : Ext.PackingCount) (k) : BB hI hP k = Bf hI hP k := Module.Basis.mk_apply _ _ _
end ReciprocityTheory.ChartRestriction.G.I2.ZM
