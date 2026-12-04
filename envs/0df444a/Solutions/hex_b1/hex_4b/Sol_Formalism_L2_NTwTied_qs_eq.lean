-- Prove2me | solution 1 for Formalism.L2.NTwTied.qs_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:22:03.062684+00:00
-- url     : https://prove2.me/submissions/59d2fe59-7fe8-49f9-8cc3-133d7e64eb90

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
theorem _root_.solution {D : D7} {F : TwFrame D} (T : NTwTied D F) (h2 : DoubleSEven D) (i : D.ntw.Tw)
    (lam : D.ntw.abelian₂ i) (P : HeightOneSpectrum (𝓞 D.host.E)) (hP : P ∉ D.ntw.S0 i) :
    D.ntw.qs i lam P =
      ((Ideal.absNorm P.asIdeal : ℕ) : FractionRing (D.ntw.O i)) ^ (-(D.ntw.s2 i lam / 2)) := by
  obtain ⟨m, hm⟩ := h2 i lam
  apply (F.iCq i).injective
  rw [T.qs_pos i lam P hP, map_zpow₀, map_natCast, hm]
  have e1 : (-((m + m : ℤ) : ℝ) / 2) = ((-m : ℤ) : ℝ) := by push_cast; ring
  have e2 : (m + m) / 2 = m := by omega
  rw [e1, Real.rpow_intCast, e2]
  push_cast
  rfl
end NTwTied
end Formalism.L2
