-- Prove2me | solution 1 for Formalism.ExponentWindows.G.filtration_regular_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T09:40:43.806163+00:00
-- url     : https://prove2.me/submissions/a920446b-1b63-4f20-ba28-b51193fad2c9

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Theorems.hex_a9.hex_d9.Thm_Formalism_ExponentWindows_G_PT_xi_mono
import Theorems.hex_58.hex_78.Thm_Formalism_ExponentWindows_G_PT_cf_smul_cst
import Theorems.hex_38.hex_46.Thm_Formalism_ExponentWindows_G_PT_coeffs_zero
import Theorems.hex_c3.hex_1a.Thm_Formalism_ExponentWindows_G_PT_tp_smul_tw
import Theorems.hex_9c.hex_8a.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_cf_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
open PT
namespace Formalism.ExponentWindows.G
theorem _root_.solution : FlRegOf := by
  intro O _ B n V _ _ L c ell Λ r S LL _ _ Ks _ _ Δ D _ _ R ϖ H od lam hΛ hb hFl hod hloc hli hC
    s hs y hy
  obtain ⟨ε, hε⟩ := hb s hs

  have hL : Λ = B.p s ^ H s * ∏ s' ∈ (Finset.range ell).erase s, B.p s' ^ H s' := by
    rw [hΛ, Finset.mul_prod_erase (Finset.range ell) (fun s' => B.p s' ^ H s')
      (Finset.mem_range.2 hs)]
    rfl
  have hdiv : ∃ w : PowerSeries (Ks s), R.ρ s Λ = PowerSeries.X ^ H s * w := by
    refine ⟨(ε : PowerSeries (Ks s)) ^ H s *
      R.ρ s (∏ s' ∈ (Finset.range ell).erase s, B.p s' ^ H s'), ?_⟩
    rw [congrArg (R.ρ s) hL, map_mul, map_pow, hε]
    ring
  obtain ⟨w, hw⟩ := hdiv
  have h1 : R.pr s (S.locL s y) ∈ Xi (Ks s) (Tw (LL := LL) (D := D) 0) :=
    xi_mono (fun i => by
      have := hod s hs
      simp only [Tw]
      split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | omega)
      ((hFl s hs _).1 hy)
  have h2 := tp_smul_tw (H s) w 0 h1
  rw [← hw, ← R.pr_smul, hloc s hs y] at h2
  have h3 : ∀ k, PowerSeries.X ^ H s ∣ R.ρ s (y k) := by
    intro k
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    have h4 := h2 (m : ℤ)
    rw [cf_sum] at h4
    simp only [cf_smul_cst, Tw] at h4
    rw [if_neg (by omega), Submodule.baseChange_bot, Submodule.mem_bot] at h4
    have h5 := coeffs_zero lam hli _ h4 k
    rwa [HahnSeries.ofPowerSeries_apply_coeff] at h5
  choose N z hz using fun k => hC s hs (H s) (y k) (h3 k)
  refine ⟨Finset.univ.sup N, fun k => PowerSeries.C (ϖ ^ (Finset.univ.sup N - N k)) * z k, ?_⟩
  funext k
  have hle : N k ≤ Finset.univ.sup N := Finset.le_sup (Finset.mem_univ k)
  simp only [Pi.smul_apply, smul_eq_mul]
  have : ϖ ^ Finset.univ.sup N = ϖ ^ (Finset.univ.sup N - N k) * ϖ ^ N k := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [this, map_mul, mul_assoc, hz k]
  ring
end Formalism.ExponentWindows.G
