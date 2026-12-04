-- Prove2me | solution 1 for GlobalTheory.Eis.IsEisFamily.analyticOnNhd_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:11:34.400976+00:00
-- url     : https://prove2.me/submissions/02e0565a-9b25-45f7-8ab9-ef64ed44e837

import Mathlib
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_e7.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRestrictedProdFinAwayIffIsProdMeasureFinAway
import Definitions.hex_46.hex_50.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AnalyticOnNhdTsumNpow
import Definitions.hex_52.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EisValueAtIffEisPoleLE
import Theorems.hex_d9.hex_6b.Thm_GlobalTheory_Doubling_hgtH_pos
import Theorems.hex_1e.hex_a0.Thm_GlobalTheory_Eis_analyticOnNhd_tsum_npow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Eis
open scoped NNReal ENNReal ComplexConjugate
open Filter Topology Set MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Cont
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (V : HSp D)
variable {V} {a : GL (Fin V.rank) (AE D)} {μ : (AE D)ˣ →* Circle}
variable {Φ Ψ E : ℂ → GA D (dblSp V) → ℂ} {φ ψ : GA D (dblSp V) → ℂ} {U : Set ℂ} {s s₀ : ℂ} {n : ℤ} {k : ℕ}
namespace GlobalTheory.Eis
namespace IsEisFamily
theorem _root_.solution {s₁ : ℂ} (h : IsEisFamily V (flat V a φ s₁)) (g : GA D (dblSp V)) :
    AnalyticOnNhd ℂ (eisSer V (flat V a φ s₁) g) (rightOf (V.rank / 2)) :=
  analyticOnNhd_tsum_npow (f := term _ _ φ g) (a := term _ _ (hgt V a) g) (fun _ => hgtH_pos _) fun s hs => (h s hs).2 g
end IsEisFamily
end GlobalTheory.Eis
