-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.familyWeylLaw_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:46:59.246056+00:00
-- url     : https://prove2.me/submissions/ff4da7f9-f566-49dc-a826-cebb42cc82aa

import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_e4.hex_03.Def_Formalism_GL3MeanSquares_GenusMassVolumeResults
import Definitions.hex_31.hex_8f.Def_Formalism_GL3MeanSquares_GlobalBoundRefinementResults
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_62.hex_ea.Def_Formalism_GL3MeanSquares_FinalB
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Theorems.hex_cb.hex_1c.Thm_Formalism_MainNotions_StandardLattice_weylLawStatement_eventually

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (C3 : ℝ) (hC3 : 0 ≤ C3) : DegreeBoundFamilyStatement Fm C3 := by
  intro p2 p3 p4 p4B C0
  obtain ⟨i0⟩ := Fm.Ix_zero
  have h1 : 0 < eps := by rw [← Fm.L_eps 0 i0]; exact (Fm.L 0 i0).sc.eps_pos
  have h2 : eps < 1 / 52 := by rw [← Fm.L_eps 0 i0]; exact (Fm.L 0 i0).sc.eps_lt
  obtain ⟨C, hC⟩ := weylLawStatement_eventually eps C0 C3 h1 h2 hC3
  obtain ⟨x0, hx0⟩ := p4B C0
  refine ⟨C, x0, fun x hx hx1 i => ?_⟩
  have q4 := p4 x hx1 i
  exact hC (Fm.D x i) (Fm.L x i).sc (Fm.L_eps x i) (p2 x i) (p3 x i) q4.1 q4.2.1 (hx0 x hx hx1 i)
end Formalism.MainNotions.StandardLattice
