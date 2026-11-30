-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.trivialClass_of_landherr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:08:48.627476+00:00
-- url     : https://prove2.me/submissions/219af1a0-9ed3-42c7-8909-b96c1a9fa5ae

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
import Theorems.hex_e3.hex_e3.Thm_Formalism_MainNotions_StandardLattice_exists_orthogonal_lattice
import Theorems.hex_6b.hex_95.Thm_Formalism_MainNotions_StandardLattice_landherr_of_small
import Theorems.hex_e8.hex_53.Thm_Formalism_BasicNotions_baseSpace_posDef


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
theorem _root_.solution (D : D7) (h2 : Conclusion2 D) (hs : LandherrSmall D) : OrthonormalLatticeRankK D := by
  let _ := D.host.cmStar
  have hpos := Formalism.BasicNotions.baseSpace_posDef D.R D.host.F D.sp
  have h := exists_orthogonal_lattice (D.sp.X 0) (landherr_of_small D h2 hs _ (D.sp.X 0) rfl (D.sp.X_sig 0) hpos)
  rw [D.sp.rank0] at h
  exact h
end Formalism.MainNotions.StandardLattice
