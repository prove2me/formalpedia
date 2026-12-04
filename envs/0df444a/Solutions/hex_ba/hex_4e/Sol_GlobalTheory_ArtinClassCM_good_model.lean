-- Prove2me | solution 1 for GlobalTheory.ArtinClassCM.good_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T14:16:20.939064+00:00
-- url     : https://prove2.me/submissions/3270ac50-01c9-48fe-9f3d-a16337aefbea

import Mathlib
import Definitions.hex_1e.hex_01.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_CmAllOf
import Definitions.hex_75.hex_45.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CmLatticeGoodModelUnramified
import Theorems.hex_41.hex_5f.Thm_GlobalTheory_ArtinClassCM_inertia_fixes
import Theorems.hex_e4.hex_bb.Thm_ReciprocityTheory_ChartRestriction_L1_cm1
import Theorems.hex_75.hex_8b.Thm_ReciprocityTheory_ChartRestriction_L1_exists_Om
import Theorems.hex_b3.hex_4f.Thm_ReciprocityTheory_ChartRestriction_L1_goodReduction_of_integral_unramified
import Theorems.hex_a2.hex_aa.Thm_ReciprocityTheory_ChartRestriction_L1_inertKur
import Theorems.hex_05.hex_0c.Thm_ReciprocityTheory_ChartRestriction_L1_jInt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical UpperHalfPlane
open NumberField IsDedekindDomain Formalism.L2.Th1.CM Neutral.HilbertClassField ReciprocityTheory.ChartRestriction.L1
open GlobalTheory GlobalTheory.ArtinClassCM
namespace GlobalTheory.ArtinClassCM
theorem _root_.solution (hW : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω], ∃ art : (Ω ≃ₐ[E] Ω) →* ClassGroup (𝓞 E), IsOpen (art.ker : Set (Ω ≃ₐ[E] Ω)) ∧ (∀ (A : ValuationSubring Ω) (g : Ω ≃ₐ[E] Ω), ReciprocityTheory.ChartRestriction.L1.InertiaEl A g → art g = 1) ∧ ∀ (v : HeightOneSpectrum (𝓞 E)) (A : ValuationSubring Ω) (φ : Ω ≃ₐ[E] Ω), LiesAbove A v → IsArithFrobenius A v φ → art φ = ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩) (hC : ChebOmSt) : CM2 := by
  refine goodReduction_of_integral_unramified jInt ?_
  intro d L hsf hd hL l _ hl hld ι
  obtain ⟨x, hx, -⟩ := exists_Om d (cm1 d L hsf hd hL)
  rw [← hx]
  exact inertKur (by omega) hld ι x fun σ hσ => inertia_fixes hW hC hsf hd hL x hx _ σ hσ
end GlobalTheory.ArtinClassCM
