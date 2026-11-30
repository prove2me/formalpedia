-- Prove2me | solution 1 for GlobalTheory.LvT.LocF.incf_fin_dn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:56:38.777518+00:00
-- url     : https://prove2.me/submissions/0628e11f-83a8-43b5-abb5-e7eae827fa84

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_6b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimeIncidenceFiniteFibresStable
import Theorems.hex_18.hex_ed.Thm_GlobalTheory_LvT_LocF_incf_f_q
import Theorems.hex_ad.hex_3b.Thm_GlobalTheory_LvT_LocF_incf_q_mem
import Theorems.hex_ac.hex_3a.Thm_GlobalTheory_LvT_LocF_incf_ext
import Theorems.hex_91.hex_f7.Thm_GlobalTheory_LvT_LocF_incf_reps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT
open Formalism.BasicNotions Classical NumberField
open GlobalTheory.LvT.LocF
variable {q : ℕ} {F : Type} [Field F] {Lc : LocF q F} {n : ℕ}
namespace GlobalTheory.LvT.LocF
theorem _root_.solution [Finite F] (p : PP Lc n) : {p₀ : PP Lc n | p₀.Inc p}.Finite := by
  rcases Set.eq_empty_or_nonempty {p₀ : PP Lc n | p₀.Inc p} with h | ⟨r, -, -, -, hr, -⟩
  · rw [h]; exact Set.finite_empty
  obtain ⟨S, hS, hSL, hrep⟩ := incf_reps r.1.L r.2.lat
  haveI := hS.to_subtype
  refine Set.Finite.of_finite_image (f := fun (a : PP Lc n) (s : S) => a.1.f s) (Set.toFinite _) ?_
  rintro a ⟨-, -, -, ha, -⟩ b ⟨-, -, -, hb, -⟩ hab
  have ha' : a.1.L = r.1.L := SetLike.coe_injective (ha.symm.trans hr)
  have hb' : b.1.L = r.1.L := SetLike.coe_injective (hb.symm.trans hr)
  refine incf_ext a b (fun x => by rw [ha', hb']) fun x hx => ?_
  obtain ⟨s, hs, l, hl, rfl⟩ := hrep x (ha' ▸ hx)
  have h1 := hSL s hs
  rw [a.2.add _ (ha' ▸ h1) _ (incf_q_mem _ (ha' ▸ hl)), b.2.add _ (hb' ▸ h1) _ (incf_q_mem _ (hb' ▸ hl)),
    incf_f_q a (ha' ▸ hl), incf_f_q b (hb' ▸ hl)]
  exact congrArg (· + 0) (congrFun hab ⟨s, hs⟩)
end GlobalTheory.LvT.LocF
