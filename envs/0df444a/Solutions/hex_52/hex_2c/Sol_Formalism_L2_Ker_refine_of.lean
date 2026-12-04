-- Prove2me | solution 1 for Formalism.L2.Ker.refine_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:08:19.66166+00:00
-- url     : https://prove2.me/submissions/854a9dfd-a1a5-43e2-a8e1-9c9c55cdb77c

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Theorems.hex_67.hex_92.Thm_Formalism_L2_Ker_rf_abs
import Theorems.hex_30.hex_66.Thm_Formalism_L2_Ker_rf_facts
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_8d.hex_03.Thm_Formalism_L2_Ker_repsOf_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
namespace Formalism.L2.Ker
theorem _root_.solution {X : Fields} (A : Amb X) (a b : ℕ) (Sall : Finset (HeightOneSpectrum (𝓞 X.E))) (D : ℕ) (h : A.HeisHyp a b Sall) :
    A.Refine a b Sall D := by
  obtain ⟨hδ, hne, hSS, -, hL⟩ := h
  intro N N' c s hN hN' hc hcD hD hs T hT z
  obtain ⟨hθ, hlev⟩ := hL N N' hN hN'
  obtain ⟨hyp₁, hr1, hr2, -⟩ := hlev c hc
  obtain ⟨hyp, hR1, hR2, -⟩ := hlev D hD
  obtain ⟨f1, f2, f4, f5⟩ := rf_facts (X.embC A.σ₀) hδ A.AA Sall hSS N N' hc hD hcD
  exact rf_abs _ _ _ _ _ _ _ hyp hyp₁ f1 f2 f4 f5 _ _ _ _ T (repsOf_spec _ _ hR1) (repsOf_spec _ _ hR2) (repsOf_spec _ _ hr1)
    (repsOf_spec _ _ hr2) hT _ _ hθ ⟨s, hs, rfl⟩ z
end Formalism.L2.Ker
