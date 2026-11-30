-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.wPart_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:33:26.569596+00:00
-- url     : https://prove2.me/submissions/700ff1b8-d9e6-48c0-85d8-8b6976d1db10

import Definitions.hex_86.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TopDensityNGeSixteen
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_66.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_fd.hex_c8.Def_Formalism_SharpRestriction_GlobalSchurBounds_FrameCodeOfAdditive
import Theorems.hex_08.hex_49.Thm_Formalism_MainNotions_Lnk_place_over
import Theorems.hex_13.hex_2b.Thm_Formalism_MainNotions_Lnk_plGG_partner
import Theorems.hex_3d.hex_cc.Thm_Formalism_MainNotions_Lnk_frob_pow_mem
import Theorems.hex_e2.hex_81.Thm_Formalism_MainNotions_Lnk_wAt_eq
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_49.hex_12.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_rho_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.LHost Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions.ZetaZeroFreeRegion Formalism.MainNotions.ZetaZeroFreeRegion.Br
variable {D : D7} (L : SizeData₂ D)
variable {L}
namespace Formalism.MainNotions.Lnk
theorem _root_.solution {X : G.Inst D L} {K : G.Consts} (hF : ∀ w, G.ParametersFill X K w) {p : ℕ} (h : ZetaZeroFreeRegion.InertK D p)
    {j : ℕ} (hj : j ∈ SizeData₂.lifts D) (t : D.host.TT) {i : ℕ} (hi : Odd i) :
    L.wPart j t p i = LocalQuadraticParts.wAt D j (rho D (D.R.tau1 (t : D.R.A)) (frob D p ^ i)) := by
  obtain ⟨w0, hw0⟩ := place_over D p h.1
  obtain ⟨f1, f2, -⟩ := hF w0
  have hj' := Finset.mem_Icc.mp hj
  have hγ : rho D (D.R.tau1 (t : D.R.A)) (frob D p ^ i) ∈ D.R.Psi :=
    rho_mem D (t : D.R.A) ((frob_pow_mem D h i).2 hi)
  have f2' := f2 j t i
  rw [hw0] at f2'
  rw [f2', wAt_eq D j hj'.1 hj'.2 _ hγ]
  refine f1 j hj _ _ ?_
  rw [Equiv.apply_symm_apply]
  exact (plGG_partner D h _ hi).symm
end Formalism.MainNotions.Lnk
