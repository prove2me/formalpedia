-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FexTheta.HeckeUnit.cW_eq_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:07:37.257466+00:00
-- url     : https://prove2.me/submissions/4a58823a-6780-49c1-b443-8d01f30369ec

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_6b.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RegularGroup
import Definitions.hex_15.hex_c4.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalFinite
import Definitions.hex_19.hex_f1.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsInfinite
import Definitions.hex_d3.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductFormulaGlobalCharacter
import Theorems.hex_c8.hex_a5.Thm_GlobalTheory_CompanionTheory_FexTheta_HeckeUnit_card_fib_le
import Theorems.hex_66.hex_db.Thm_GlobalTheory_CompanionTheory_PlaceBlocks_liesOver_iff
import Theorems.hex_36.hex_77.Thm_GlobalTheory_CompanionTheory_PlaceBlocks_mem_fib
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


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
theorem _root_.solution (h2 : Module.finrank ℚ K = 2) {c : HeckeCharacter K} {v : Pl} (L : LM c v) (hL : L.ok) (κ : Kˣ) :
    cW L κ = ∏ w ∈ fib K v, cK c w κ := by
  classical
  cases L with
  | sp w₁ w₂ Φ =>
    have hne : w₁ ≠ w₂ := hL.1
    have e : fib K v = {w₁, w₂} := by
      symm
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact mem_fib.mpr ((liesOver_iff _ _).mp inferInstance)
        · rw [Finset.mem_singleton.mp hw]
          exact mem_fib.mpr ((liesOver_iff _ _).mp inferInstance)
      · rw [Finset.card_pair hne]
        exact card_fib_le h2 v
    rw [e, Finset.prod_pair hne]
    rfl
  | ns w σ η Φ =>
    have e : fib K v = {w} := by
      ext w'
      rw [mem_fib, Finset.mem_singleton]
      constructor
      · intro h
        exact hL.1 w' ((liesOver_iff _ _).mpr h)
      · rintro rfl
        exact (liesOver_iff _ _).mp inferInstance
    rw [e, Finset.prod_singleton]
    rfl
end GlobalTheory.CompanionTheory.FexTheta.HeckeUnit
