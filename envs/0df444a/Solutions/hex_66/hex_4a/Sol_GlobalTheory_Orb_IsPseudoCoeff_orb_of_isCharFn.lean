-- Prove2me | solution 1 for GlobalTheory.Orb.IsPseudoCoeff.orb_of_isCharFn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:39:56.614901+00:00
-- url     : https://prove2.me/submissions/43b3446a-10a7-4218-beca-d95c74289bc5

import Mathlib
import Definitions.hex_66.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MeasurePreservingRmulQuotMeas
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_0c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CentralIdempotentIrreducibleCharacterProps
import Definitions.hex_f4.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ContinuousOfMemCcSmooth
import Theorems.hex_fe.hex_08.Thm_GlobalTheory_Orb_IsCharFn_unique
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_8b.hex_6c.Thm_GlobalTheory_Orb_IsQuotMeasure_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.SplitWeil
open scoped ENNReal NNReal Topology Pointwise ComplexConjugate ContDiff InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {H n : Type} [Group H] [TopologicalSpace H] [Fintype n] [DecidableEq n]
  {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable [MeasurableSpace H]
variable [CompleteSpace V] [CompleteSpace W]
variable {ι : H →* Matrix n n ℂ} {μ : Measure H} {π : H →* (V →L[ℂ] V)} [BorelSpace H]
namespace GlobalTheory.Orb
namespace IsPseudoCoeff
theorem _root_.solution [LocallyCompactSpace H] [T2Space H] [μ.IsOpenPosMeasure] {f : H → ℂ}
    (h : IsPseudoCoeff ι μ π f) (hι : Topology.IsInducing (matCoord ι)) {Θ : H → ℂ} (hΘ : IsCharFn ι μ π Θ) {s : H}
    (hs : IsRegSS (ι s)) (hT : IsCompact (cent s : Set H)) (dt : Measure (cent s)) [dt.IsHaarMeasure]
    [dt.IsMulRightInvariant] : HasOrbInt μ s dt f (conj (Θ s) / dt.real univ) := by
  obtain ⟨Θ', h1, h2⟩ := h.orb_compact
  rw [hΘ.unique hι h1 hs]
  exact h2 s hs hT dt
end IsPseudoCoeff
end GlobalTheory.Orb
