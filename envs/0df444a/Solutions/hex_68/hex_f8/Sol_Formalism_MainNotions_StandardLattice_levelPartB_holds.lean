-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.levelPartB_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:12:26.206828+00:00
-- url     : https://prove2.me/submissions/24fd49a5-4f61-4340-a2d8-9cb59aee051d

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
import Theorems.hex_50.hex_ac.Thm_Formalism_BasicNotions_Ranks_rS_two
import Theorems.hex_a1.hex_94.Thm_Formalism_BasicNotions_Ranks_r_eq
import Theorems.hex_6a.hex_5c.Thm_Formalism_LogVandermondeBounds_StandardLattice_blockDimensionIdentities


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
theorem _root_.solution (D : D7) : Conclusion4b D := by
  have h := Formalism.LogVandermondeBounds.StandardLattice.blockDimensionIdentities D.R.k D.R.m D.R.rS D.R.r D.R.two_le_m D.R.m_even rfl
    (by have := D.R.rS_two; have := D.R.r_eq; omega)
  obtain ⟨h1, h2, -, -, h5⟩ := h
  refine ⟨by have := D.R.rS_two; have := D.R.r_eq; omega, ?_, h5⟩
  have : dimN D.R.k D.R.m = ((range D.R.r ×ˢ range D.R.r).filter
      (fun p : ℕ × ℕ => p.1 < p.2 ∧ (fun i => if i < D.R.rS then i else if i < D.R.rS + D.R.k + 1 then D.R.rS else i - D.R.k) p.1 ≠
        (fun i => if i < D.R.rS then i else if i < D.R.rS + D.R.k + 1 then D.R.rS else i - D.R.k) p.2)).card := rfl
  rw [this]
  exact h2
end Formalism.MainNotions.StandardLattice
