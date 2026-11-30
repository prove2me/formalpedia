-- Prove2me | solution 1 for GlobalTheory.Cyc.TwistLift.lift_cocycle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:04:04.189649+00:00
-- url     : https://prove2.me/submissions/71e648f6-0e64-40b4-b600-40cdc29eea70

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_e4.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GalExtCContinuous
import Definitions.hex_0c.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCycCycChar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_f0.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicNormZpowSubOnePadicValInt
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorProperties
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousFixingSubgroupEquiv
import Theorems.hex_39.hex_59.Thm_GlobalTheory_Cyc_TwistLift_lift_cocycle_of_duality

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open ReciprocityTheory.Gal Filter Topology
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.TwistLift
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Cyc.TwistLift
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7), adm2 D → ArchimedeanSignatureMatching D → ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ), Lev l s → ∀ (e r : ℕ) (c : GQ l → ℚ_[l]), (∀ σ ∈ Gj K s, ‖c σ‖ ≤ (l : ℝ) ^ r) → (∀ σ ∈ Gj K s, ∀ τ ∈ Gj K s, ‖c (σ * τ) - c σ - (((D.loc l).χQ σ ^ (-(e : ℤ)) : ℚ_[l]ˣ) : ℚ_[l]) * c τ‖ ≤ 1) → (∀ σ ∈ Gj K s, ∀ᶠ τ in nhdsWithin σ (Gj K s), ‖c τ - c σ‖ ≤ 1) → ∃ z : GQ l → ℚ_[l], CocOn (Gj K s) (fun σ y => (((D.loc l).χQ σ ^ (-(e : ℤ)) : ℚ_[l]ˣ) : ℚ_[l]) * y) Set.univ z ∧ ∀ σ ∈ Gj K s, ‖z σ - (l : ℚ_[l]) ^ (s + padicValNat l (e + 1)) * c σ‖ ≤ 1 :=
  fun D h2 _ l _ K s hs e _ c _ hc hloc =>
    lift_cocycle_of_duality h2 (D.loc l).χQ (D.loc l).χQ_cyc K s hs e c hc hloc
end GlobalTheory.Cyc.TwistLift
