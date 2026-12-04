-- Prove2me | solution 1 for Formalism.L2.NTwTied.emb0b_eq_emb0_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:21:58.286476+00:00
-- url     : https://prove2.me/submissions/386334ed-25c3-4998-b92d-a869e6f64b2f

import Definitions.hex_57.hex_7a.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TwDefs
import Definitions.hex_19.hex_51.Def_Formalism_LocalRingCardinality_DataNChoice
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_52.hex_48.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedGal
import Definitions.hex_e5.hex_b3.Def_Formalism_LocalToGlobal_UnitaryNorms_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_e1.hex_cc.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_WittCoreInclusionMulVecMemLatticeCompletionAtPla

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.TwC Polynomial
open scoped TensorProduct NNReal
open Formalism Formalism.L2
namespace Formalism.L2
namespace NTwTied
theorem _root_.solution {D : D7} {F : TwFrame D} (_T : NTwTied D F) (hc : ConjPreservesLL0 D) (i : D.ntw.Tw)
    (x : ↥D.LL0) :
    ∃ y : ↥D.LL0, (y : D.what₂.LL) = star (x : D.what₂.LL) ∧ D.ntw.emb0b i x = D.ntw.emb0 i y := by
  obtain ⟨y, hy⟩ := hc x
  exact ⟨y, hy, D.ntw.restX_coefficientEmbedding_conj i x y hy⟩
end NTwTied
end Formalism.L2
