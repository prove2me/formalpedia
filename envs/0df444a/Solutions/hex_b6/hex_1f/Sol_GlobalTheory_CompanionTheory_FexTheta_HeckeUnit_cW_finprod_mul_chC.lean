-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FexTheta.HeckeUnit.cW_finprod_mul_chC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:44:11.974821+00:00
-- url     : https://prove2.me/submissions/d09d1e61-d231-487d-a1c7-80a104b738cf

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_6b.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RegularGroup
import Definitions.hex_15.hex_c4.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalFinite
import Definitions.hex_19.hex_f1.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsInfinite
import Definitions.hex_d3.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductFormulaGlobalCharacter
import Theorems.hex_d3.hex_43.Thm_GlobalTheory_CompanionTheory_FexTheta_HeckeUnit_global_prod
import Theorems.hex_5a.hex_a6.Thm_GlobalTheory_CompanionTheory_FexTheta_HeckeUnit_cW_eq_prod
import Theorems.hex_f5.hex_39.Thm_GlobalTheory_CompanionTheory_FexTheta_HeckeUnit_finprod_regroup
import Theorems.hex_09.hex_d2.Thm_GlobalTheory_CompanionTheory_FexTheta_HeckeUnit_infinitePlace_eq
import Theorems.hex_81.hex_05.Thm_GlobalTheory_CompanionTheory_FexTheta_HeckeUnit_map_infiniteComponent_diagonal
import Theorems.hex_35.hex_89.Thm_GroundTheory_LocalField_Abstract_IsAbelianExtension_inf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FexTheta GlobalTheory.CompanionTheory.FexTheta.HeckeUnit
open GlobalTheory.CompanionTheory.PlaceBlocks
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.CompanionTheory.FexTheta.HeckeUnit
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 → IsTotallyComplex K →
  ∀ (DK : DatK K) (c : HeckeCharacter K) (n : ℤ) (t : ℝ) (S : Finset (PlK K)), AdmK DK c n t S →
  ∀ M : ∀ v : Pl, LM c v, (∀ v, (M v).ok) → ∀ κ : Kˣ,
    (Function.mulSupport fun v : Pl => cW (M v) κ).Finite ∧
      (∏ᶠ v : Pl, cW (M v) κ) * chC n (Complex.I * t) (embU κ) = 1 := by
  intro K _ _ h2 hT DK c n t S hA M hM κ
  obtain ⟨hf, hp⟩ := global_prod c κ
  obtain ⟨hs, hr⟩ := finprod_regroup (fun w : PlK K => cK c w κ) hf
  have e : (fun v : Pl => cW (M v) κ) = fun v : Pl => ∏ w ∈ fib K v, cK c w κ :=
    funext fun v => cW_eq_prod h2 (M v) (hM v) κ
  rw [e]
  refine ⟨hs, ?_⟩
  rw [hr]
  have hu : ∀ w : InfinitePlace K, w = Classical.arbitrary (InfinitePlace K) := infinitePlace_eq h2
  haveI : Unique (InfinitePlace K) := ⟨⟨Classical.arbitrary _⟩, hu⟩
  rw [Fintype.prod_unique] at hp
  have hd : (default : InfinitePlace K) = Classical.arbitrary (InfinitePlace K) := hu _
  rw [hA.inf, map_infiniteComponent_diagonal _ hd] at hp
  exact hp
end GlobalTheory.CompanionTheory.FexTheta.HeckeUnit
