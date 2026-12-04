-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms.fg_of_le_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:32:16.996818+00:00
-- url     : https://prove2.me/submissions/e80f874d-9658-4813-96ce-34197ba1215c

import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_4e.hex_2e.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_ClosedPartStatementHolds
import Definitions.hex_03.hex_d0.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_FamilyStatementOfScaledLemmas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms
variable {K : Type} [Field K] [NumberField K] [StarRing K] [NumberField.IsTotallyComplex K]
  {V ι : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
  [Fintype ι] [DecidableEq ι]
  {W κ : Type} [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
  [Fintype κ] [DecidableEq κ]
namespace Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms
theorem _root_.solution {M N : Submodule (𝓞 K) V} (hN : N.FG) (h : M ≤ N) : M.FG := by
  have : IsNoetherian (𝓞 K) N := isNoetherian_of_fg_of_noetherian N hN
  have hc : (M.comap N.subtype).FG := IsNoetherian.noetherian _
  have := hc.map N.subtype
  rwa [Submodule.map_comap_subtype, inf_eq_right.2 h] at this
end Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms
