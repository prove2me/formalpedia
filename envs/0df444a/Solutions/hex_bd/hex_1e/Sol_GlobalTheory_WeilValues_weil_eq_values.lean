-- Prove2me | solution 1 for GlobalTheory.WeilValues.weil_eq_values
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:47:32.28713+00:00
-- url     : https://prove2.me/submissions/cc40ff17-e3b8-42d1-b381-582490dd27b3

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_5f.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FeOfPhiTriv
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_8c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionPairingValuesOfFamiliesValues
import Theorems.hex_f1.hex_20.Thm_GlobalTheory_WeilValues_vF_ne_zero
import Theorems.hex_00.hex_8b.Thm_GlobalTheory_WeilValues_famV_smul
import Theorems.hex_12.hex_70.Thm_GlobalTheory_WeilValues_exists_phiRel
import Theorems.hex_77.hex_cc.Thm_GlobalTheory_WeilValues_phi_ne_zero
import Theorems.hex_72.hex_e2.Thm_GlobalTheory_Ex_PhiOp_phi_main
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_95.hex_82.Thm_GlobalTheory_IsRatioFamily_unique
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_9b.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_gen_of_local
import Theorems.hex_72.hex_0c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_isSmul_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
open GlobalTheory GlobalTheory.WeilValues
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
  {N : NumD F}
namespace GlobalTheory.WeilValues
theorem _root_.solution : BrGtSt → BrFamSt → BrWpSt := by
  intro _ hF R _ _ D hE hB F _ _ _ N ν k hk p p' q q' z hq hq'
  obtain ⟨h1, h2, -, ⟨s₀, f₀, hs₀, hf₀⟩, -, h6⟩ := hF R D hE hB F N ν k hk
  have key : ∀ w w', w.IsGen → w'.IsGen → ∀ s s₁ s₂ s₃ s₄ : Fam D F k,
      PhiRel D F k p' w' s s₁ → PhiRel D F k p w s₁ s₂ → PhiRel D F k p w s s₃ → PhiRel D F k p' w' s₃ s₄ →
      ∀ f, ν.FamV s f → ∃ f₄, ν.FamV s₄ f₄ ∧ ν.FamV s₂ ((N.wp q q' : F) • f₄) ∧ (f ≠ 0 → f₄ ≠ 0) := by
    intro w w' hw hw' s s₁ s₂ s₃ s₄ r₁ r₂ r₃ r₄ f hf
    obtain ⟨f₁, a₁, -⟩ := h1 s₁
    obtain ⟨f₂, a₂, -⟩ := h1 s₂
    obtain ⟨f₃, a₃, -⟩ := h1 s₃
    obtain ⟨f₄, a₄, -⟩ := h1 s₄
    let u : Fˣ := Units.mk0 _ (vF_ne_zero ν.good w (𝟙 (Sp F)))
    let u' : Fˣ := Units.mk0 _ (vF_ne_zero ν.good w' (𝟙 (Sp F)))
    have e₁ := (h6 p' q' w' u' s s₁ f f₁ hq' hw' rfl hf a₁).1 r₁
    have e₂ := (h6 p q w u s₁ s₂ f₁ f₂ hq hw rfl a₁ a₂).1 r₂
    have e₃ := (h6 p q w u s s₃ f f₃ hq hw rfl hf a₃).1 r₃
    have e₄ := (h6 p' q' w' u' s₃ s₄ f₃ f₄ hq' hw' rfl a₃ a₄).1 r₄
    refine ⟨f₄, a₄, ?_, fun h => ?_⟩
    · rw [e₄, e₃, ← (GlobalTheory.Ex.PhiOp.phi_main F N k q q' u u' f).2.2.1, ← e₁, ← e₂]
      exact a₂
    · rw [e₄, e₃]
      exact phi_ne_zero _ _ (phi_ne_zero _ _ h)
  constructor
  · intro H
    obtain ⟨w, hw⟩ := DVR.exists_gen_of_local (V := F) D.P.L D.P.isLB (DegPre.lineφ D F p.g.b) (DegPre.lineε k)
    obtain ⟨w', hw'⟩ := DVR.exists_gen_of_local (V := F) D.P.L D.P.isLB (DegPre.lineφ D F p'.g.b) (DegPre.lineε k)
    obtain ⟨s₁, r₁⟩ := exists_phiRel hB p' w' hw' s₀
    obtain ⟨s₂, r₂⟩ := exists_phiRel hB p w hw s₁
    obtain ⟨s₃, r₃⟩ := exists_phiRel hB p w hw s₀
    obtain ⟨s₄, r₄⟩ := exists_phiRel hB p' w' hw' s₃
    obtain ⟨f₄, a₄, a₂, hne⟩ := key w w' hw hw' s₀ s₁ s₂ s₃ s₄ r₁ r₂ r₃ r₄ f₀ hs₀
    have e := (DVR.isSmul_iff z s₄ s₂).1 (H w w' hw hw' s₀ s₁ s₂ s₃ s₄ r₁ r₂ r₃ r₄)
    have b := famV_smul ν a₄ z
    rw [← e] at b
    exact smul_left_injective F (hne hf₀) ((h1 s₂).unique b a₂)
  · rintro rfl w w' hw hw' s s₁ s₂ s₃ s₄ r₁ r₂ r₃ r₄
    obtain ⟨f, hf, -⟩ := h1 s
    obtain ⟨f₄, a₄, a₂, -⟩ := key w w' hw hw' s s₁ s₂ s₃ s₄ r₁ r₂ r₃ r₄ f hf
    exact (DVR.isSmul_iff _ s₄ s₂).2 (h2 _ _ _ a₂ (famV_smul ν a₄ _))
end GlobalTheory.WeilValues
