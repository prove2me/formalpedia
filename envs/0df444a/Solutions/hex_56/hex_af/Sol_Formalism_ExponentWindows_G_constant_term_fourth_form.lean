-- Prove2me | solution 1 for Formalism.ExponentWindows.G.constant_term_fourth_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T08:46:44.629057+00:00
-- url     : https://prove2.me/submissions/ff0beb5f-29d0-4221-a44c-62703c3b24d4

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Theorems.hex_a6.hex_4c.Thm_Formalism_ExponentWindows_G_graded_fourth_estimate
import Theorems.hex_37.hex_bc.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_pr_dv
import Theorems.hex_aa.hex_46.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_pr_PP
import Theorems.hex_fb.hex_01.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_fil_mono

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
namespace Formalism.ExponentWindows.G
theorem _root_.solution : KillingPolynomialLeadingUnit := by
  intro O _ B n V _ _ L c ell Λ r S LL _ _ Ks _ _ Δ D _ _ R u ℓ E g JS hb hu hE hK hA hJ s hs e he
  obtain ⟨d, hdD, hd⟩ := he
  obtain ⟨d0, hd0⟩ := (R.mem_Dc s hs d).mp hdD
  have hsE : s ≤ E := by omega
  have h1 : B.p s ^ g • (e - d) ∈ S.Nl s := by
    first
      | exact hd
      | (simp only [Formalism.ExponentWindows.E.dv, Submodule.mem_comap, LinearMap.lsmul_apply] at hd
         exact hd)
  rw [R.mem_Nl s hs, pr_dv R hb s hs g (fun i => R.Fil s (-i)) (fil_mono (hA s hs)),
    map_sub, hd0 s hs] at h1
  obtain ⟨d', hd'⟩ := graded_fourth_estimate LL (Ks s) Δ D (R.lev s) ℓ s E (hK s hs).1 (hK s hs).2 hsE
    (g : ℤ) (R.Fil s) JS (by positivity) (hJ s hs) (R.pr s e) d0 (R.pr_inv s hs e) h1
  obtain ⟨e0, he0⟩ := R.const d'
  refine ⟨e0, (R.mem_Dc s hs e0).mpr ⟨_, he0⟩, ?_⟩
  rw [R.mem_Nl s hs, map_sub, he0 s hs, pr_PP R u hu s hs ℓ E JS e]
  exact hd'
end Formalism.ExponentWindows.G
