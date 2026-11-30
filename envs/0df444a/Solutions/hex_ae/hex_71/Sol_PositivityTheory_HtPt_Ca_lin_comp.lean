-- Prove2me | solution 1 for PositivityTheory.HtPt.Ca.lin_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:17:29.146156+00:00
-- url     : https://prove2.me/submissions/919d11e0-3b96-4f26-a18a-66d1f1e6a4de

import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_21.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChgPfTP
import Definitions.hex_74.hex_fe.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GermCompOneAssocOfConstantCoeffZero
import Theorems.hex_e6.hex_91.Thm_PositivityTheory_HtPt_Ca_Z_ptPow
import Theorems.hex_c4.hex_0e.Thm_PositivityTheory_HtPt_Ca_germCompOne_assoc_of_constantCoeff_zero
import Theorems.hex_3d.hex_a3.Thm_PositivityTheory_HtPt_Ca_lin_comp1
import Theorems.hex_c8.hex_77.Thm_PositivityTheory_HtPt_Ca_lin_ptPow
import Theorems.hex_ca.hex_e5.Thm_GlobalTheory_CompanionTheory_Ar_Conj_lin_pt_eq_one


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
namespace PositivityTheory.HtPt.Ca
theorem _root_.solution : ∀ (R : Type) [CommRing R] (d : ℕ) (φ ψ : Pt R 1 d), (∀ i, constantCoeff (φ i) = 0) → (∀ i, constantCoeff (ψ i) = 0) → lin (comp1 φ ψ) 1 = lin φ 1 * lin ψ 1 ∧ lin (pt R (n := 1) d 0) 1 = 1 ∧ ∀ p : ℕ, 1 ≤ p → lin (comp1 φ (ptPow R d p 0)) p = lin φ 1 ∧ lin (comp1 φ (comp1 ψ (ptPow R d p 0))) p = lin φ 1 * lin ψ 1 :=
  fun _ _ _ φ _ _ hψ => ⟨lin_comp1 φ hψ, lin_pt_eq_one, fun _ hp => ⟨lin_ptPow φ hp, by
    rw [← germCompOne_assoc_of_constantCoeff_zero φ hψ (Z_ptPow hp 0), lin_ptPow _ hp, lin_comp1 φ hψ]⟩⟩
end PositivityTheory.HtPt.Ca
