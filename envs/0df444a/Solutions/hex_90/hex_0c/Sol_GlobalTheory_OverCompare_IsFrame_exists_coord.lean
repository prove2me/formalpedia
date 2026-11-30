-- Prove2me | solution 1 for GlobalTheory.OverCompare.IsFrame.exists_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:50:03.715106+00:00
-- url     : https://prove2.me/submissions/27d89b33-bbff-426c-bea4-9fa98d3f9701

import Mathlib
import Definitions.hex_6b.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SplittingProjection
import Definitions.hex_04.hex_72.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_OverPlaceIntegralForm
import Definitions.hex_d2.hex_86.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsGlobalUniformizerResidueRepresentatives
import Definitions.hex_39.hex_3d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SplitUnitaryGroupIso
import Definitions.hex_ef.hex_96.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Transport
import Definitions.hex_8e.hex_04.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabstd
import Definitions.hex_93.hex_80.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValuedAlgebraMapLtOneIff
import Theorems.hex_37.hex_12.Thm_GlobalTheory_OverCompare_isFrame_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OverCompare
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions
open scoped TensorProduct
variable {K : Type} [Field K] {O : ValuationSubring K} {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.OverCompare
namespace IsFrame
theorem _root_.solution {Λ : Submodule O (n → K)} {b : GL n K} (h : IsFrame Λ b) (x : Λ) :
    ∃ z : n → O, (x : n → K) = (b : Matrix n n K) *ᵥ fun i => (z i : K) := by
  have : (x : n → K) ∈ (Λ : Set (n → K)) := x.2
  rw [(isFrame_iff Λ b).1 h] at this
  obtain ⟨z, hz⟩ := this
  exact ⟨z, hz.symm⟩
end IsFrame
end GlobalTheory.OverCompare
