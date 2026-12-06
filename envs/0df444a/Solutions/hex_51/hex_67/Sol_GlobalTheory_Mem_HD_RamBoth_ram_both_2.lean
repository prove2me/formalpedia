-- Prove2me | solution 2 for GlobalTheory.Mem.HD.RamBoth.ram_both
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T19:47:55.596457+00:00
-- url     : https://prove2.me/submissions/0d3be825-12a2-4716-ac53-8a8d83780536

import Mathlib
import Definitions.hex_f6.hex_19.Def_Formalism_LocalToGlobal_Divisibility_QLocTied
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HostPins
import Definitions.hex_3c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharUnramifiedInverseSplitPair
import Definitions.hex_c2.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupleCharRamifiedAtAllPrimesOverPlace
import Theorems.hex_bc.hex_21.Thm_GlobalTheory_Mem_HD_RamBoth_mem_aboveF_iff
import Theorems.hex_e3.hex_47.Thm_GlobalTheory_Mem_HD_RamBoth_aboveF_eq_pair
import Theorems.hex_11.hex_a4.Thm_GlobalTheory_Mem_HD_RamBoth_unrAt_of_pair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.HD GlobalTheory.Mem.HD.RamBoth
namespace GlobalTheory.Mem.HD.RamBoth
theorem _root_.solution : ∀ (D : D7) (C : CharFrame D) (nch : NChoice D) (Tp : TupTied D C nch), TupPins Tp →
    ∀ (μ : D.what₂.Tup) (v : HeightOneSpectrum (𝓞 D.host.F)) (w P : HeightOneSpectrum (𝓞 D.host.E)),
    w ∈ aboveF (L := D.host.E) D.host.F v → P ∈ aboveF (L := D.host.E) D.host.F v →
    ¬ (Tp.xi μ).UnrAt w → ¬ (Tp.xi μ).UnrAt P := by
  classical
  intro D C nch Tp hT μ v w P hw hP hr hun
  by_cases hne : w = P
  · exact hr (hne ▸ hun)
  · exact hr (unrAt_of_pair _ ((mem_aboveF_iff D).1 hw) ((mem_aboveF_iff D).1 hP) hne
      (by convert aboveF_eq_pair D hw hP hne) (hT.ram μ w hr).2.1 (Tp.xi_triv μ) (Tp.xi_tame μ w) hun)
end GlobalTheory.Mem.HD.RamBoth
