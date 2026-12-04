-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LTHodge.CharEx.mem_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:29:51.950098+00:00
-- url     : https://prove2.me/submissions/41fbad85-a264-485a-884d-bb208b0c1a11

import Mathlib
import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_20.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DeRhamJacobian_IsdRJ
import Definitions.hex_2a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasPeriods
import Definitions.hex_33.hex_82.Def_GroundTheory_PAdicHodge_LocalBridge
import Definitions.hex_72.hex_f2.Def_GroundTheory_PAdicHodge_FieldOfNormsCyclBase
import Definitions.hex_77.hex_08.Def_GroundTheory_LocalFields_LubinTateLimitGalois
import Definitions.hex_c1.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemFiniteExtPadicRingOfIntegersIffNormLeOne
import Definitions.hex_cd.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationLtOneOfEq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f1.hex_63.Thm_GroundTheory_LocalField_FormalGroup_aeval_ltPoly
import Theorems.hex_f7.hex_c1.Thm_GroundTheory_LocalField_FormalGroup_lubinTate_uniformizer_smul_val
import Theorems.hex_5f.hex_c3.Thm_GroundTheory_LocalField_FormalGroup_mem_lubinTateTorsion
import Theorems.hex_52.hex_1e.Thm_GroundTheory_LocalField_FormalGroup_psEval_polynomial


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GroundTheory.LocalField.FormalGroup GroundTheory.PAdicHodge
open scoped GroundTheory.PAdicHodge.CyclNorms
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTHodge GlobalTheory.CompanionTheory.LTHodge.CharEx
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {Ω : Type*} [Field Ω] [ValuativeRel Ω]
  [Algebra K Ω] [ValuativeExtension K Ω]
variable {π : 𝒪[K]}
variable [TopologicalSpace Ω] [IsValuativeTopology Ω] [Algebra.IsAlgebraic K Ω]
namespace GlobalTheory.CompanionTheory.LTHodge.CharEx
theorem _root_.solution (hπ : Irreducible π) {z : ℕ → Ω} (h0 : z 0 = 0)
    (hs : ∀ n, algebraMap K Ω (π : K) * z (n + 1) + z (n + 1) ^ Nat.card 𝓀[K] = z n) (n : ℕ) :
    ∀ x : IdealPoint Ω (lubinTateFormalGroup hπ (isLubinTateSeries_ltPoly π)), x.val = z n →
      x ∈ lubinTateTorsion Ω (hπ := hπ) (isLubinTateSeries_ltPoly π) n := by
  have := t2Space_of_isValuativeTopology Ω
  induction n with
  | zero =>
    intro x hx
    rw [mem_lubinTateTorsion, pow_zero, one_smul]
    exact IdealPoint.ext (by rw [hx, h0]; rfl)
  | succ n ih =>
    intro x hx
    have h1 : (π • x).val = z n := by
      rw [lubinTate_uniformizer_smul_val, hx]
      change psEval ((ltPoly π : Polynomial 𝒪[K]) : PowerSeries 𝒪[K]) (fun _ => z (n + 1)) = z n
      rw [psEval_polynomial, aeval_ltPoly]
      exact hs n
    have h2 := (mem_lubinTateTorsion _ _ _).mp (ih (π • x) h1)
    rw [mem_lubinTateTorsion, pow_succ, mul_smul]
    exact h2
end GlobalTheory.CompanionTheory.LTHodge.CharEx
