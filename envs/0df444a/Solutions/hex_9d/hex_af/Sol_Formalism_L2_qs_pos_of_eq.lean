-- Prove2me | solution 1 for Formalism.L2.qs_pos_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:21:42.53055+00:00
-- url     : https://prove2.me/submissions/d6a49af4-3c21-4d29-b2de-87120507f8a8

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
theorem _root_.solution (D : D7) (h2 : DoubleSEven D) (i : D.ntw.Tw) (ι : FractionRing (D.ntw.O i) →+* ℂ)
    (lam : D.ntw.abelian₂ i) (P : HeightOneSpectrum (𝓞 D.host.E))
    (h : D.ntw.qs i lam P =
      ((Ideal.absNorm P.asIdeal : ℕ) : FractionRing (D.ntw.O i)) ^ (-(D.ntw.s2 i lam / 2))) :
    ι (D.ntw.qs i lam P) =
      ((((Ideal.absNorm P.asIdeal : ℕ) : ℝ) ^ (-(D.ntw.s2 i lam : ℝ) / 2) : ℝ) : ℂ) := by
  obtain ⟨m, hm⟩ := h2 i lam
  rw [h, map_zpow₀, map_natCast, hm]
  have e1 : (-((m + m : ℤ) : ℝ) / 2) = ((-m : ℤ) : ℝ) := by push_cast; ring
  have e2 : (m + m) / 2 = m := by omega
  rw [e1, Real.rpow_intCast, e2]
  push_cast
  rfl
end Formalism.L2
