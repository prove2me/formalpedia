-- Prove2me | solution 1 for Formalism.L2.NTwTied.wittCoreInclusion_mulVec_mem_latticeCompletionAtPlace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:22:31.500478+00:00
-- url     : https://prove2.me/submissions/d453fd60-6555-4a49-980d-ca08fe957259

import Definitions.hex_57.hex_7a.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TwDefs
import Definitions.hex_19.hex_51.Def_Formalism_LocalRingCardinality_DataNChoice
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_52.hex_48.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedGal
import Definitions.hex_e5.hex_b3.Def_Formalism_LocalToGlobal_UnitaryNorms_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_e1.hex_cc.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_WittCoreInclusionMulVecMemLatticeCompletionAtPla
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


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
theorem _root_.solution {D : D7} {F : TwFrame D} (T : NTwTied D F) (i : D.ntw.Tw) (x : ↥D.LL0) :
    F.j0 i x ∈ (F.K0 i).1 := by
  obtain ⟨⟨y, z⟩, hyz⟩ := IsLocalization.surj (nonZeroDivisors (D.ntw.O0 i)) (D.ntw.emb0 i x)
  have hz : (z : D.ntw.O0 i) ≠ 0 := nonZeroDivisors.ne_zero z.2
  have h := (T.ringSpec_baseEmbedding_compatible i x y z hz).mp hyz
  have hz' : ((F.eO0 i z : intOf (D.ntw.l i) (F.K0 i).1) : PadicAlgCl (D.ntw.l i)) ≠ 0 := by
    intro h0
    apply hz
    exact (F.eO0 i).map_eq_zero_iff.mp (Subtype.ext h0)
  have hx : F.j0 i x = (F.eO0 i y : PadicAlgCl (D.ntw.l i)) / (F.eO0 i z : PadicAlgCl (D.ntw.l i)) := by
    rw [eq_div_iff hz', h]
  rw [hx]
  exact (F.K0 i).1.div_mem (F.eO0 i y).2.1 (F.eO0 i z).2.1
end NTwTied
end Formalism.L2
