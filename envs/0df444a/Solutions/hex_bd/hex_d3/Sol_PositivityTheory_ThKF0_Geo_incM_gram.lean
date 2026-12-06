-- Prove2me | solution 1 for PositivityTheory.ThKF0.Geo.incM_gram
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T07:04:07.712386+00:00
-- url     : https://prove2.me/submissions/1f14786c-a7eb-486e-9c1c-418452691335

import Definitions.hex_79.hex_7c.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_RealTest
import Definitions.hex_b3.hex_67.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_GeoAlg
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_02.hex_29.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_GeoCore
import Theorems.hex_3b.hex_ec.Thm_PositivityTheory_ThKF0_Geo_incM_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
set_option linter.unusedSectionVars false
set_option linter.deprecated false
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Geo
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁}
theorem solution {m m₁ : ℕ} {J : Matrix (Fin m) (Fin m) E} {J₁ : Matrix (Fin m₁) (Fin m₁) E} {ι : Matrix (Fin m) (Fin m₁) E}
    (h : ιᵀ * J * ι.map σ = J₁) : (incM F ι)ᵀ * incM F J * (incM F ι).map (cA σ) = incM F J₁ := by
  rw [← h, incM_mul, incM_mul]
  rfl
