-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Col.Tc_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T11:29:44.31724+00:00
-- url     : https://prove2.me/submissions/9ed08ccb-5145-4497-b33e-6dbbfd86b4d4

import Definitions.hex_8a.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_QuotientTorusMinimumBound
import Definitions.hex_71.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TranslationZeroModeLift
import Theorems.hex_7d.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Uh_add
import Theorems.hex_2b.hex_f1.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Uh_shift
import Theorems.hex_e2.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Tc_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open Complex NumberField
open scoped InnerProductSpace
noncomputable section
open ReciprocityTheory.ChartRestriction.G.I2.Col
variable {E : Type} [Field E] [NumberField E]
variable {X : PT E} {I : Submodule ℤ (Vsp X.dim)} {DF : ℕ} {P : Par X DF} (hI : IsSplit P I)
  (hP : Ext.PackingCount) (q : ℕ) {β : EuclideanSpace ℂ (Fin (gB (IR I))) → ℂ}
  (hβ : β ∈ (YB hI hP q).Sec q)
include hI hβ
namespace ReciprocityTheory.ChartRestriction.G.I2.Col
theorem _root_.solution (c : Qc X I) (γ0 : X.L) (v : Vsp X.dim) :
    Tc X I q β c (v + (γ0 : Vsp X.dim)) = (X.eps (γ0 : Vsp X.dim) : ℂ) ^ q *
      cexp (q * Real.pi * Hf v (γ0 : Vsp X.dim) + q * Real.pi * Hf (γ0 : Vsp X.dim) γ0 / 2) *
        Tc X I q β (c - Submodule.Quotient.mk γ0) v := by
  have hc : c - Submodule.Quotient.mk γ0 = Submodule.Quotient.mk (Quotient.out c - γ0) := by
    rw [Submodule.Quotient.mk_sub]
    congr 1
    exact (Quotient.out_eq c).symm
  rw [hc, Tc_mk hI hP q hβ]
  unfold Tc Tm
  have e : ((Quotient.out c : X.L) : Vsp X.dim) =
      (γ0 : Vsp X.dim) + ((Quotient.out c - γ0 : X.L) : Vsp X.dim) := by
    simp
  rw [e, ← Uh_add X q γ0.2 (Quotient.out c - γ0).2, Uh_shift]
end ReciprocityTheory.ChartRestriction.G.I2.Col
