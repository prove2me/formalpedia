-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Col.term_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T12:07:18.950554+00:00
-- url     : https://prove2.me/submissions/fa136781-e0eb-4726-a9e2-0eed3f7e91d4

import Definitions.hex_63.hex_71.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ThresholdGeDimension
import Definitions.hex_d4.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ContinuousPointNormSqQuotient
import Theorems.hex_12.hex_84.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_YB_lat
import Theorems.hex_95.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_hK_of
import Theorems.hex_dd.hex_d9.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_uQ_mk
import Theorems.hex_e7.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_uc_add
import Theorems.hex_e8.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_I2_lemS_periodic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open Complex NumberField MeasureTheory
open scoped InnerProductSpace ENNReal Pointwise
noncomputable section
open ReciprocityTheory.ChartRestriction.G.I2.Col
variable {E : Type} [Field E] [NumberField E]
variable {X : PT E} {I : Submodule ℤ (Vsp X.dim)} {DF : ℕ} {P : Par X DF} (hI : IsSplit P I)
  (hP : Ext.PackingCount) (β : EuclideanSpace ℂ (Fin (gB (IR I))) → ℂ)
variable {β} (hβ : β ∈ (YB hI hP P.q).Sec P.q)
include hβ
namespace ReciprocityTheory.ChartRestriction.G.I2.Col
theorem _root_.solution (γ : X.L) (c : Qc X I) (v : Vsp X.dim) :
    wc X I P.q c (v + γ) * (YB hI hP P.q).ptN2 P.q β
        (wmap (IR I) (v + γ - ((Quotient.out c : X.L) : Vsp X.dim))) =
      wc X I P.q (c - Submodule.Quotient.mk γ) v * (YB hI hP P.q).ptN2 P.q β
        (wmap (IR I) (v - ((Quotient.out (c - Submodule.Quotient.mk γ) : X.L) : Vsp X.dim))) := by
  have hK := hK_of hI
  congr 1
  · simp only [wc, map_sub, uQ_mk, uc_add]
    congr 3; abel
  · set c' := c - Submodule.Quotient.mk γ
    have hcl : (Quotient.out c' : X.L) - ((Quotient.out c : X.L) - γ) ∈ NIp X I := by
      rw [← Submodule.Quotient.eq]
      rw [Submodule.Quotient.mk_sub]
      change Submodule.Quotient.mk (Quotient.out c') = Submodule.Quotient.mk (Quotient.out c) - _
      rw [show (Submodule.Quotient.mk (Quotient.out c') : Qc X I) = c' from Quotient.out_eq' c',
        show (Submodule.Quotient.mk (Quotient.out c) : Qc X I) = c from Quotient.out_eq' c]
    set d : Vsp X.dim := (((Quotient.out c' : X.L) - ((Quotient.out c : X.L) - γ) : X.L) : Vsp X.dim)
    have hd : d ∈ Ip X I := hcl
    have hlat : -wmap (IR I) d ∈ lat (YB hI hP P.q).b :=
      (YB_lat hI hP P.q).2 (neg_mem (wmap_mem_GB hd))
    have e : wmap (IR I) (v - ((Quotient.out c' : X.L) : Vsp X.dim)) =
        -wmap (IR I) d + wmap (IR I) (v + γ - ((Quotient.out c : X.L) : Vsp X.dim)) := by
      rw [← map_neg, ← map_add]; congr 1; simp only [d, Submodule.coe_sub]; abel
    rw [e, lemS_periodic _ _ hβ hlat]
end ReciprocityTheory.ChartRestriction.G.I2.Col
