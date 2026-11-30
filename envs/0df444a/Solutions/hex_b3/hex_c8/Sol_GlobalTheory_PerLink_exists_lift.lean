-- Prove2me | solution 1 for GlobalTheory.PerLink.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:24:07.897131+00:00
-- url     : https://prove2.me/submissions/78a1be60-f97d-4eab-9f54-c5bd8a913965

import Mathlib
import Definitions.hex_55.hex_91.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPeriodHom
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_a1.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationPreimageValueRulesStatement
import Definitions.hex_bd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedOneFormEvaluationRulesStatement
import Definitions.hex_9c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallinePeriodEqCechDeRhamPeriod
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer GlobalTheory.AnPer GlobalTheory.CatCoh
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PerLink
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ} (u : HolUnif A L g)
namespace GlobalTheory.PerLink
theorem _root_.solution {B O : Type} [CommRing B] [Algebra ℂ B] [CommRing O] [Algebra ℂ O] (α : B →ₐ[ℂ] O)
    (d : Fin g → Derivation ℂ O O) : ∃ ℓ : Ω[B⁄ℂ] →+ (Fin g → O),
      (∀ (b : B) ω, ℓ (b • ω) = α b • ℓ ω) ∧ ∀ b a, ℓ (KaehlerDifferential.D ℂ B b) a = d a (α b) := by
  letI : Algebra B O := α.toRingHom.toAlgebra
  haveI : IsScalarTower ℂ B O := IsScalarTower.of_algebraMap_eq fun c => (α.commutes c).symm
  refine ⟨(LinearMap.pi fun a => ((d a).compAlgebraMap B).liftKaehlerDifferential).toAddMonoidHom, fun b ω => ?_, fun b a => ?_⟩
  · funext a
    simp only [LinearMap.toAddMonoidHom_coe, map_smul, Pi.smul_apply, smul_eq_mul, Algebra.smul_def]
    rfl
  · simp only [LinearMap.toAddMonoidHom_coe, LinearMap.pi_apply, Derivation.liftKaehlerDifferential_comp_D]
    rfl
end GlobalTheory.PerLink
