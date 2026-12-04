-- Prove2me | solution 1 for GlobalTheory.Eis.SphConv.isEisFamily
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:21:31.085943+00:00
-- url     : https://prove2.me/submissions/469d861c-37e2-4e8f-8a0b-7db046bee255

import Mathlib
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_e7.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRestrictedProdFinAwayIffIsProdMeasureFinAway
import Definitions.hex_46.hex_50.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AnalyticOnNhdTsumNpow
import Definitions.hex_52.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EisValueAtIffEisPoleLE
import Theorems.hex_79.hex_68.Thm_GlobalTheory_Eis_leftInv_of_mem
import Theorems.hex_96.hex_6f.Thm_GlobalTheory_Eis_isIwasawa_Khat
import Theorems.hex_2f.hex_e5.Thm_GlobalTheory_Eis_indLaw_of_mem
import Theorems.hex_b4.hex_62.Thm_GlobalTheory_Eis_SphConv_summable
import Theorems.hex_61.hex_2a.Thm_GlobalTheory_Doubling_isCompact_Khat
import Theorems.hex_ce.hex_41.Thm_GlobalTheory_Eis_cosetConv_of_spherical
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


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
variable (hμ : IsHeckeChar D μ) (hI : HasIwasawa D.sp.cm.sig (dblSp V).gram (Khat V a)) (hs : SphConv V a)
variable (hc : ContinuousOn (fun x : ℂ × GA D (dblSp V) => Φ x.1 x.2) (rightOf (V.rank / 2) ×ˢ univ))
  (hl : ∀ s : ℂ, (V.rank : ℝ) / 2 < s.re → Φ s ∈ degPS V a μ s)
include hμ hI hs hc hl
namespace GlobalTheory.Eis
namespace SphConv
theorem _root_.solution : IsEisFamily V Φ := fun s h => ⟨leftInv_of_mem hμ (hl s h),
  cosetConv_of_spherical (isIwasawa_Khat hI) (isCompact_Khat V a) hc (indLaw_of_mem hl) hs.summable h⟩
end SphConv
end GlobalTheory.Eis
