-- Prove2me | solution 1 for Formalism.L2.NTwTied.sig_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:22:28.316512+00:00
-- url     : https://prove2.me/submissions/1bcd062a-0083-4053-a01a-bc7b998cd2fb

import Definitions.hex_57.hex_7a.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TwDefs
import Definitions.hex_19.hex_51.Def_Formalism_LocalRingCardinality_DataNChoice
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_52.hex_48.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedGal
import Definitions.hex_e5.hex_b3.Def_Formalism_LocalToGlobal_UnitaryNorms_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_e1.hex_cc.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_WittCoreInclusionMulVecMemLatticeCompletionAtPla
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
theorem _root_.solution {D : D7} {F : TwFrame D} (T : NTwTied D F) (i : D.ntw.Tw) (s s' : D.ntw.Sig i)
    (hj : D.ntw.jS i s = D.ntw.jS i s') (hb : D.ntw.side i s = D.ntw.side i s')
    (x : TensorProduct (D.ntw.O i) (FractionRing (D.ntw.O i)) (D.ntw.B i (D.ntw.jS i s) (D.ntw.side i s)))
    (hx : x ≠ 0)
    (h : ∀ k P, P ∉ D.ntw.S0 i →
      ((D.ntw.hk i (D.ntw.jS i s) (D.ntw.side i s) k P).lTensor (FractionRing (D.ntw.O i))) x =
        algebraMap (D.ntw.O i) (FractionRing (D.ntw.O i)) (D.ntw.hEig i s k P) • x ∧
      ((D.ntw.hk i (D.ntw.jS i s) (D.ntw.side i s) k P).lTensor (FractionRing (D.ntw.O i))) x =
        algebraMap (D.ntw.O i) (FractionRing (D.ntw.O i)) (D.ntw.hEig i s' k P) • x) : s = s' := by
  refine T.sig_inj i s s' hj hb fun k P _ _ _ hP => ?_
  have h2 := (h k P hP).1.symm.trans (h k P hP).2
  have h3 : (algebraMap (D.ntw.O i) (FractionRing (D.ntw.O i)) (D.ntw.hEig i s k P) -
      algebraMap (D.ntw.O i) (FractionRing (D.ntw.O i)) (D.ntw.hEig i s' k P)) • x = 0 := by
    exact (sub_smul _ _ x).trans (by rw [h2, sub_self])
  rcases smul_eq_zero.mp h3 with h4 | h4
  · exact IsFractionRing.injective (D.ntw.O i) (FractionRing (D.ntw.O i)) (sub_eq_zero.mp h4)
  · exact absurd h4 hx
end NTwTied
end Formalism.L2
