-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.dim_weyl_fin_eq_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:24:03.600576+00:00
-- url     : https://prove2.me/submissions/978dfdb4-4be1-4246-90a1-e49a0320b1d6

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
import Theorems.hex_6d.hex_2f.Thm_Formalism_MainNotions_StandardLattice_vandermonde_fin_eq_nat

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
theorem _root_.solution (x : ℕ → ℝ) (N : ℕ) : dimV (fun i : Fin N => x i.val) = Formalism.LogVandermondeBounds.StandardLattice.dimVN x N := by
  show vand (fun i : Fin N => x i.val) / facProd N =
    Formalism.LogVandermondeBounds.StandardLattice.vandN x N / ∏ i ∈ range N, ((i.factorial : ℕ) : ℝ)
  rw [vandermonde_fin_eq_nat]
  try rfl
end Formalism.MainNotions.StandardLattice
