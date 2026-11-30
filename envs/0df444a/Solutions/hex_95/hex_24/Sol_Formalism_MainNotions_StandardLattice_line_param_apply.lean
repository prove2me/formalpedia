-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.line_param_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T06:24:16.023295+00:00
-- url     : https://prove2.me/submissions/8ad93058-10ed-48ce-ab0e-a6387fedc46a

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
theorem _root_.solution (D : D7) (ρ : D.what₂.Tau) (a : Fin (D.R.k - 1 + D.R.m)) :
    rowLam D ρ a = Formalism.LogVandermondeBounds.StandardLattice.rowPar D.R.k (vN D ρ) (bN D ρ) a.val := by
  induction a using Fin.addCases with
  | left i =>
    have hi : (Fin.castAdd D.R.m i).val = i.val := rfl
    unfold rowLam Formalism.LogVandermondeBounds.StandardLattice.rowPar vN
    rw [Fin.append_left, hi, if_pos i.2, dif_pos i.2]
  | right j =>
    have hj : (Fin.natAdd (D.R.k - 1) j).val = D.R.k - 1 + j.val := rfl
    unfold rowLam Formalism.LogVandermondeBounds.StandardLattice.rowPar bN
    rw [Fin.append_right, hj, if_neg (by omega), Nat.add_sub_cancel_left, dif_pos j.2]
end Formalism.MainNotions.StandardLattice
