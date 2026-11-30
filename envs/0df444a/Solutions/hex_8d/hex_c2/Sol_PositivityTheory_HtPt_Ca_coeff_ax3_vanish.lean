-- Prove2me | solution 1 for PositivityTheory.HtPt.Ca.coeff_ax3_vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:38:21.607281+00:00
-- url     : https://prove2.me/submissions/4c01a57c-5f1e-4855-8fb8-5af2fc9f447d

import Definitions.hex_10.hex_27.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Comp1IdentityLeft
import Definitions.hex_af.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CanonA
import Definitions.hex_e9.hex_d0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_BilinearPartAx3
import Theorems.hex_c3.hex_4c.Thm_PositivityTheory_HtPt_Ca_Z_pt
import Theorems.hex_8b.hex_87.Thm_PositivityTheory_HtPt_Ca_eval3_axiom_one
import Theorems.hex_0f.hex_21.Thm_PositivityTheory_HtPt_Ca_eval3_axiom_two
import Theorems.hex_22.hex_a8.Thm_PositivityTheory_HtPt_Ca_eval3_axiom_zero
import Theorems.hex_e3.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_TB_Canon_coeff_kill


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ca
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
variable {R : Type} [CommRing R] {d : ℕ}
open ReciprocityTheory.ChartRestriction.G.TB.Canon
namespace PositivityTheory.HtPt.Ca
theorem _root_.solution {f : PS R 3 d} (hf : Ax3 f) (D : Fin 3 × Fin d →₀ ℕ) (hD : D ≠ 0) (k : Fin 3)
    (hk : ∀ b, D (k, b) = 0) : coeff D f = 0 := by
  obtain ⟨h0, h1, h2⟩ := hf
  have h := coeff_kill k f D
  rw [if_pos hk, sb_apply] at h
  rw [← h]
  convert (show coeff D (1 : PS R 3 d) = 0 by rw [coeff_one, if_neg hD]) using 2
  fin_cases k
  · convert eval3_axiom_zero h0 (Z_pt (R := R) (d := d) (n := 3) 1) (Z_pt 2) using 2
    funext j
    fin_cases j <;> simp [Function.update, gen]
  · convert eval3_axiom_one h1 (Z_pt (R := R) (d := d) (n := 3) 0) (Z_pt 2) using 2
    funext j
    fin_cases j <;> simp [Function.update, gen]
  · convert eval3_axiom_two h2 (Z_pt (R := R) (d := d) (n := 3) 0) (Z_pt 1) using 2
    funext j
    fin_cases j <;> simp [Function.update, gen]
end PositivityTheory.HtPt.Ca
