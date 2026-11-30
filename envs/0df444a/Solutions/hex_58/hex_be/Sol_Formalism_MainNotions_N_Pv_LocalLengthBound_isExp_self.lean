-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.isExp_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:28:41.483453+00:00
-- url     : https://prove2.me/submissions/539dca60-d07f-4be5-bb2e-e6398dcafe0b

import Mathlib
import Definitions.hex_72.hex_d8.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSDivMem
import Definitions.hex_a4.hex_21.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_JumpsLetExists
import Definitions.hex_1e.hex_b3.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_GammaLevelsExpansion
import Definitions.hex_61.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_IsExpSmulA
import Theorems.hex_8f.hex_89.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_smulS_one
import Theorems.hex_a0.hex_37.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_conv_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution (T : LocLat G Qp LL O) (i : ZMod n) (ζ : LL) {x : W.DD T} (hx : x ∈ W.N T) :
    Formalism.MainNotions.RamifiedCoefficientChains.Sh.IsExp W T i ζ x (W.levN T i ζ ⟨x, hx⟩) := by
  have h1 : (1 : LetA O n) • x ∈ W.N T := by rwa [one_smul]
  obtain ⟨m, hm⟩ := W.levN_supp T i ζ ⟨x, hx⟩
  refine ⟨⟨m, hm⟩, 1, h1, by rw [map_one]; exact one_ne_zero, fun k => ?_⟩
  have e : (⟨(1 : LetA O n) • x, h1⟩ : ↥(W.N T)) = ⟨x, hx⟩ := Subtype.ext (one_smul _ _)
  rw [e, map_one, conv_eq, smulS_one hm]
end Formalism.MainNotions.N.Pv.LocalLengthBound
