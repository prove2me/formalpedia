-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.InjRL.inRR_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:14:29.852345+00:00
-- url     : https://prove2.me/submissions/dbb4162b-780a-42ea-acbf-19c97d5acfce

import Mathlib
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
import Definitions.hex_98.hex_2b.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_WtProj
import Definitions.hex_31.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveRestrictionOfBdsqVanish
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InjRL
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
namespace GlobalTheory.CompanionTheory.InjRL
theorem _root_.solution {n : ℕ} {lev : Fin n → ℕ} (hm : Monotone lev) (l m k : Lt n) (hl : inRR lev l) (hm' : inRR lev m)
    (e : l.2.1.2 = m.2.1.1) (e1 : k.1 = xor l.1 m.1) (e2 : k.2.1 = (l.2.1.1, m.2.1.2)) : inRR lev k := by
  have m1 : lev l.2.1.1 ≤ lev l.2.1.2 := hm l.2.2.le
  have m2 : lev m.2.1.1 ≤ lev m.2.1.2 := hm m.2.2.le
  have m3 : lev l.2.1.2 = lev m.2.1.1 := congrArg lev e
  have k1 : k.2.1.1 = l.2.1.1 := (Prod.ext_iff.1 e2).1
  have k2 : k.2.1.2 = m.2.1.2 := (Prod.ext_iff.1 e2).2
  rcases hl with hl | hl
  · rcases hm' with hm' | hm'
    · left; rw [e1, hl, hm']; rfl
    · right; show lev k.2.1.1 < lev k.2.1.2; rw [k1, k2]; omega
  · right
    show lev k.2.1.1 < lev k.2.1.2
    rw [k1, k2]
    rcases hm' with hm' | hm' <;> omega
end GlobalTheory.CompanionTheory.InjRL
