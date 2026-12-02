-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeZcoc.rr_coboundary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T10:44:23.595548+00:00
-- url     : https://prove2.me/submissions/60e51e47-4fe4-41ad-ac10-c23fd2d3a2cc

import Mathlib
import Definitions.hex_34.hex_12.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_Precomp
import Definitions.hex_cf.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedLogMultiplicativeStatement
import Definitions.hex_4b.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeLiftRatioMemIdealStatement
import Definitions.hex_b8.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeCocycleClosed
import Theorems.hex_ff.hex_7c.Thm_GlobalTheory_CompanionTheory_ConeZcoc_units_cancel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory.CatH (face toLast)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeZcoc
variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}
  {C : Type 1} [Category.{0} C] {g : C ⥤ Thick (smFun X q)} {D : E.LineData X}
namespace GlobalTheory.CompanionTheory.ConeZcoc
theorem _root_.solution (Λ : CLiftK g D) {c₀ c₁ c₂ c₃ : C} (f₀₁ : c₀ ⟶ c₁) (f₁₂ : c₁ ⟶ c₂) (f₂₃ : c₂ ⟶ c₃)
    (f₀₂ : c₀ ⟶ c₂) (f₁₃ : c₁ ⟶ c₃) (f₀₃ : c₀ ⟶ c₃) (h₀₂ : f₀₂ = f₀₁ ≫ f₁₂) (h₁₃ : f₁₃ = f₁₂ ≫ f₂₃) :
    Units.map (g.map f₂₃).φ.toMonoidHom (rr Λ f₀₁ f₁₂ f₀₂) * rr Λ f₀₂ f₂₃ f₀₃ =
      rr Λ f₁₂ f₂₃ f₁₃ * rr Λ f₀₁ f₁₃ f₀₃ := by
  subst h₀₂ h₁₃
  have e : Units.map (g.map (f₁₂ ≫ f₂₃)).φ.toMonoidHom (Λ.w f₀₁) =
      Units.map (g.map f₂₃).φ.toMonoidHom (Units.map (g.map f₁₂).φ.toMonoidHom (Λ.w f₀₁)) := by
    rw [g.map_comp]; rfl
  unfold rr
  rw [e, map_mul, map_mul, map_inv]
  exact units_cancel _ _ _ _ _ _
end GlobalTheory.CompanionTheory.ConeZcoc
