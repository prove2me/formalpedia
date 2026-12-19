-- Prove2me | solution 2 for GlobalTheory.ExpImage.IntCoc.coc_near
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T06:37:42.3825+00:00
-- url     : https://prove2.me/submissions/e95dd540-3f06-4685-934c-416e3e65804d

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulMemLatIff
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorProperties
import Definitions.hex_89.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormUnitPowSubOne
import Definitions.hex_10.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLeOfQBMemLatStatement
import Definitions.hex_9f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicIntAddFilClosedInDeRhamPeriodRingStatement
import Definitions.hex_25.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BoundedAndEventuallySubMemLatStatement
import Definitions.hex_ff.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralCocycleOfGeneratorAndFixing
import Theorems.hex_21.hex_46.Thm_GlobalTheory_ExpImage_IntCoc_norm_tw
import Theorems.hex_fb.hex_0d.Thm_GlobalTheory_ExpImage_IntCoc_coc_mul
import Theorems.hex_f7.hex_d7.Thm_GlobalTheory_ExpImage_IntCoc_coc_small
import Theorems.hex_9c.hex_b6.Thm_GlobalTheory_ExpImage_act_mem_Lat
import Theorems.hex_0b.hex_7a.Thm_GlobalTheory_ExpImage_qB_mul_mem_Lat
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ExpImage GlobalTheory.ExpImage.IntCoc
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.ExpImage Filter Topology
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]
variable (LT : LocTheory)
namespace GlobalTheory.ExpImage.IntCoc
theorem _root_.solution {AI : LocAinf l (LT l)} (T : LocTied l (LT l) AI) (e M n : ℕ)
    {x b : (LT l).R.BdR} (hx : x ∈ FilB (LT l) 0) (hb : b ∈ FilB (LT l) 0) (σ : GQ l)
    (h : qB (LT l) (tw LT e σ) * (LT l).actQdR σ x = x) :
    ∀ᶠ τ in 𝓝 σ, coc LT e x b τ - coc LT e x b σ ∈ Lat AI M n := by
  have ht : Tendsto (fun τ : GQ l => σ⁻¹ * τ) (𝓝 σ) (𝓝 1) := by
    have := (continuous_mul_left σ⁻¹).tendsto σ
    rwa [inv_mul_cancel] at this
  filter_upwards [ht.eventually (coc_small LT T e M n hx hb)] with τ hτ
  have h1 := coc_mul LT e x b σ (σ⁻¹ * τ) h
  rw [mul_inv_cancel_left] at h1
  rw [h1, add_sub_cancel_left]
  exact qB_mul_mem_Lat AI T ⟨_, (norm_tw LT e σ).le⟩ (act_mem_Lat AI σ hτ)
end GlobalTheory.ExpImage.IntCoc
