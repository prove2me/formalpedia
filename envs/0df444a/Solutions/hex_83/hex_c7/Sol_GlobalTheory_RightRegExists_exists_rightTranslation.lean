-- Prove2me | solution 1 for GlobalTheory.RightRegExists.exists_rightTranslation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:02:38.29215+00:00
-- url     : https://prove2.me/submissions/61f4a593-1dd0-4303-9d1d-0d3fedffd0c9

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_9d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnitaryPointsDiscreteFundamentalDomain
import Definitions.hex_79.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicUnitaryHaarBiInvariant
import Definitions.hex_e2.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AestronglyMeasurableCompRep
import Definitions.hex_0c.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRightTranslation
import Theorems.hex_f4.hex_ea.Thm_GlobalTheory_RightRegExists_eLpNorm_comp_rep_mul
import Theorems.hex_4d.hex_e7.Thm_GlobalTheory_RightRegExists_memLp_comp_rep_mul
import Theorems.hex_0e.hex_37.Thm_GlobalTheory_RightRegExists_ae_rep_mul
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.RightRegExists
open GlobalTheory.RightRegFund
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] {μ : Measure G} [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
  {Γ : Subgroup G} [Countable Γ] {D : Set G} {r : G → G}
namespace GlobalTheory.RightRegExists
theorem _root_.solution (hD : IsFundamentalDomain Γ D μ) (hDm : MeasurableSet D)
    (hr : ∀ y, ∃ γ : Γ, r y = (γ : G) * y ∧ r y ∈ D) (g : G) :
    ∃ T : Lp ℂ 2 (μ.restrict D) →L[ℂ] Lp ℂ 2 (μ.restrict D),
      ∀ F, (T F : G → ℂ) =ᵐ[μ.restrict D] fun x => (F : G → ℂ) (r (x * g)) := by
  let T₀ : Lp ℂ 2 (μ.restrict D) → Lp ℂ 2 (μ.restrict D) := fun F =>
    (memLp_comp_rep_mul hD hDm hr F g).toLp _
  have hT : ∀ F, (T₀ F : G → ℂ) =ᵐ[μ.restrict D] fun x => (F : G → ℂ) (r (x * g)) :=
    fun F => MemLp.coeFn_toLp _
  let T₁ : Lp ℂ 2 (μ.restrict D) →ₗ[ℂ] Lp ℂ 2 (μ.restrict D) :=
    { toFun := T₀
      map_add' := fun F F' => Lp.ext <| by
        filter_upwards [hT (F + F'), hT F, hT F', Lp.coeFn_add (T₀ F) (T₀ F'),
          ae_rep_mul hDm hr (Lp.coeFn_add F F') g] with x h1 h2 h3 h4 h5
        rw [h1, h4, h5, Pi.add_apply, Pi.add_apply, h2, h3]
      map_smul' := fun c F => Lp.ext <| by
        filter_upwards [hT (c • F), hT F, Lp.coeFn_smul c (T₀ F),
          ae_rep_mul hDm hr (Lp.coeFn_smul c F) g] with x h1 h2 h4 h5
        rw [RingHom.id_apply, h1, h4, h5, Pi.smul_apply, Pi.smul_apply, h2] }
  refine ⟨T₁.mkContinuous 1 fun F => ?_, hT⟩
  change ‖T₀ F‖ ≤ _
  rw [one_mul, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hT F), eLpNorm_comp_rep_mul hD hDm hr]
end GlobalTheory.RightRegExists
