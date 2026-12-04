-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HodgeUniq.isDiff_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:58:26.295162+00:00
-- url     : https://prove2.me/submissions/60eafa3f-818e-4af4-99d6-b065412d9423

import Mathlib
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_bf.hex_12.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsDerivAt0CompLinMap
import Definitions.hex_2e.hex_10.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AppellHumbertDataEqOfLbIsoPowPull
import Definitions.hex_b6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueLinearLiftOfHolomorphicAbelianVariet
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveModel
import Definitions.hex_c2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionEqAndWeilIsOfIsHolTo
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_a3.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolUnifCompareIsogeny
import Theorems.hex_e6.hex_69.Thm_GlobalTheory_CompanionTheory_Ar_Flat_PerGram_isDerivAt0_comp_linMap
import Theorems.hex_3a.hex_7c.Thm_GlobalTheory_CompanionTheory_Ar_Flat_PerGram_isDerivAt0_of_isDiff
import Theorems.hex_2d.hex_a8.Thm_GlobalTheory_CompanionTheory_Ar_Flat_PerGram_isHolTo_ex
import Theorems.hex_91.hex_ad.Thm_GlobalTheory_FibreDeriv_isDerivAt0_comp
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_e7.hex_49.Thm_GlobalTheory_VerticalDeriv_isDerivAt0_unique
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeUniq
open GlobalTheory.CompanionTheory.Ar.Flat.PerGram
variable {A A' : Over (Sp ℂ)} [GrpObj A] [GrpObj A']
namespace GlobalTheory.CompanionTheory.Ar.HodgeUniq
theorem _root_.solution {M : LB A.left} {M' : LB A'.left} {g g' : ℕ} (u : HolUnif A M g) (u' : HolUnif A' M' g')
    (d₂ : ∀ w, ∃! v, IsTangent v ∧ u.IsDiff w v) (f : A' ⟶ A) (F : (Fin g' → ℂ) →ₗ[ℂ] (Fin g → ℂ))
    (hF : ∀ z, u.ex (F z) = u'.ex z ≫ f) {a' : Fin g' → ℂ} {x' : epsR ℂ ⟶ A'} (ht : IsTangent x')
    (hd : u'.IsDiff a' x') : u.IsDiff (F a') (x' ≫ f) := by
  obtain ⟨t, ⟨h₁, h₂⟩, -⟩ := d₂ (F a')
  have a1 := isDerivAt0_comp_linMap (isHolTo_ex u) F (isDerivAt0_of_isDiff u h₁ h₂)
  have a2 := GlobalTheory.FibreDeriv.isDerivAt0_comp (isDerivAt0_of_isDiff u' ht hd) f.left
  rw [show (fun z => (u.ex (F z)).left) = fun z => (u'.ex z).left ≫ f.left from
    funext fun z => by rw [hF, Over.comp_left]] at a1
  have e : t = x' ≫ f := Over.OverMorphism.ext (GlobalTheory.VerticalDeriv.isDerivAt0_unique a1 a2)
  exact e ▸ h₂
end GlobalTheory.CompanionTheory.Ar.HodgeUniq
