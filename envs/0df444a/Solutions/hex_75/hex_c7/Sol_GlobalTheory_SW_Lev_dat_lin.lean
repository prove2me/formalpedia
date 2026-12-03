-- Prove2me | solution 1 for GlobalTheory.SW.Lev.dat_lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:31:42.915829+00:00
-- url     : https://prove2.me/submissions/6ab7f583-8a65-4300-87e3-dff4acd78ef2

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_08.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsIntMulIntegral
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Theorems.hex_c5.hex_28.Thm_GlobalTheory_SW_Lev_lin_apply
import Theorems.hex_a9.hex_cd.Thm_GlobalTheory_SW_Lev_cong_lin_iff
import Theorems.hex_34.hex_84.Thm_GlobalTheory_SW_Lev_red_lin_iff
import Theorems.hex_50.hex_1d.Thm_GlobalTheory_SW_Lev_dat_pos
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (omegaStd)
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.Lev
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
variable (D : Level X)
variable {D}
variable {n : ℕ} (hn : r ≤ n)
namespace GlobalTheory.SW.Lev
theorem _root_.solution {γ : GL (Fin r) E} {k : D.J} (h : D.Red (fun i => lin γ (D.β i)) k)
    (y : Matrix (Fin n) (Fin r) E) :
    D.dat hn (y * (γ : Matrix (Fin r) (Fin r) E)ᵀ) = (D.lam k : ℂˣ) * D.dat hn y := by
  have e (j) : (y * (γ : Matrix (Fin r) (Fin r) E)ᵀ) j = lin γ (y j) := by
    funext i; simp [lin_apply, Matrix.mul_apply, mulVec, dotProduct, mul_comm]
  have e0 (j) : Cong X D.𝔪 (lin γ (y j)) 0 ↔ Cong X D.𝔪 (y j) 0 := by
    rw [← cong_lin_iff h (u := y j), map_zero]
  by_cases H : (∃ k : D.J, D.Red (fun i => y (Fin.castLE hn i)) k) ∧
      ∀ k : Fin n, r ≤ (k : ℕ) → Cong X D.𝔪 (y k) 0
  · obtain ⟨⟨l, hl⟩, H⟩ := H
    rw [dat_pos hn hl H, dat_pos hn (k := k * l), map_mul, Units.val_mul]
    · simp only [e]; exact (red_lin_iff h).2 hl
    · intro j hj; rw [e, e0]; exact H j hj
  · rw [Level.dat, Level.dat, dif_neg H, dif_neg, mul_zero]
    rintro ⟨⟨l, hl⟩, H'⟩
    refine H ⟨⟨k⁻¹ * l, (red_lin_iff h).1 ?_⟩, fun j hj => ?_⟩
    · simpa [e] using hl
    · rw [← e0, ← e]; exact H' j hj
end GlobalTheory.SW.Lev
