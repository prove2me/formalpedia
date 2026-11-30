-- Prove2me | solution 1 for Formalism.ExponentWindows.G.constant_term_second_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T09:26:00.920204+00:00
-- url     : https://prove2.me/submissions/2d49d681-5a5d-48ac-8b85-3acaec5fa404

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Theorems.hex_18.hex_0a.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_nbK_mono
import Theorems.hex_20.hex_16.Thm_Formalism_ExponentWindows_G_graded_fourth_second_estimate
import Theorems.hex_37.hex_bc.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_pr_dv
import Theorems.hex_aa.hex_46.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_pr_PP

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
theorem _root_.solution : KillingPolynomialValuationBound := by
  intro O _ B n V _ _ L c ell Λ r S LL _ _ Ks _ _ Δ D _ _ R u ℓ E g JS hb hu hE hK hW s hs e he
  obtain ⟨d, hdD, hd⟩ := he
  obtain ⟨d0, hd0⟩ := (R.mem_Dc s hs d).mp hdD
  have hsE : s ≤ E := by omega
  have h1 : B.p s ^ g • (e - d) ∈ S.Nb s := by
    first
      | exact hd
      | (simp only [Formalism.ExponentWindows.E.dv, Submodule.mem_comap, LinearMap.lsmul_apply] at hd
         exact hd)
  rw [R.mem_Nb s hs, pr_dv R hb s hs g
    (NbK (R.kind s) (R.b s) (UOf (R.kind s) (R.b s) R.η (R.Fil s)))
    (nbK_mono (R.kind s) (R.b s) (by positivity) _), map_sub, hd0 s hs] at h1
  have key := graded_fourth_second_estimate LL (Ks s) Δ D (R.lev s) ℓ s E (hK s hs) hsE (R.kind s) (g : ℤ)
    (R.b s) (UOf (R.kind s) (R.b s) R.η (R.Fil s)) JS (by positivity)
    (fun h => by exact_mod_cast (hW s hs).1 h) (hW s hs).2 (R.pr s e) d0 h1
  obtain ⟨e0, he0⟩ := R.const ((PPoly (R.lev s).u ℓ E JS).eval 1 • d0)
  refine ⟨e0, (R.mem_Dc s hs e0).mpr ⟨_, he0⟩, ?_⟩
  rw [R.mem_Nb s hs, map_sub, he0 s hs, pr_PP R u hu s hs ℓ E JS e]
  exact key
end Formalism.ExponentWindows.G
