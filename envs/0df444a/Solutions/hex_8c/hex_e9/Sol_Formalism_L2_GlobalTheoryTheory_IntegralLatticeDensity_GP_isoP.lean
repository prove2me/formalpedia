-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.GP.isoP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:33:42.276814+00:00
-- url     : https://prove2.me/submissions/8d95e534-b0fe-4598-90e4-6a2ef9025673

import Mathlib
import Definitions.hex_21.hex_a7.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PUnitBasis
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_4e.hex_28.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageAtSplitPrime
import Theorems.hex_93.hex_3f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_GP_plat
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_ce.hex_09.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_Herm4_iso
import Theorems.hex_e6.hex_f9.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_iso
import Theorems.hex_56.hex_00.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_Test_plat
import Theorems.hex_50.hex_78.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_G0_card_eq
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_cc.hex_87.Thm_Formalism_L2_Th1_F_EvenThetaIsogeny_card_eq
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.GP
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.FrobeniusOrbits Classical
variable (D : D7)
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.GP
theorem _root_.solution (p : ℕ) (hp : p.Prime) (hpd : ¬ p ∣ D.host.d) : ∃ γ : IsoK D, γ.AtP p := by
  obtain ⟨g, hg, s, hcop, h1, h2⟩ := (plat D p hp hpd).iso (ι := D.what₂.Tau) (G0.card_eq D)
  refine ⟨⟨g, fun x y => ?_⟩, fun x hx => ⟨s, hcop, fun w => h1 x hx w⟩, fun v hv => ⟨s, hcop, fun a => ?_⟩⟩
  · have h3 : (∑ a, Algebra.trace D.host.K D.host.E (x a * D.host.conj (y a))) = ∑ w, g x w * G0.cK D (g y w) :=
      (hg x y).symm
    rw [h3, map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_mul]
    rfl
  · have := h2 v hv a
    rw [Algebra.smul_def, map_natCast] at this
    exact this
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.GP
