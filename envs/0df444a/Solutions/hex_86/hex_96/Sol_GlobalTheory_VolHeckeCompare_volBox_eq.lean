-- Prove2me | solution 1 for GlobalTheory.VolHeckeCompare.volBox_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:40:49.823825+00:00
-- url     : https://prove2.me/submissions/3fa9c599-6741-4345-adee-47e642f90704

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_0d.hex_2f.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_UnitaryVolumePairs
import Definitions.hex_42.hex_25.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroupStatement
import Definitions.hex_26.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqIsMulRightInvariantStatement
import Definitions.hex_e6.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsHyperbolicCompletionStatement
import Definitions.hex_8e.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FinrankAddTwoMulOfHyperbolicPairsStatement
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_QuadraticExtNormFormOverAlgebraStatement
import Definitions.hex_61.hex_35.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_QuadraticFormIdeleValuesMemNhdsOneStatement
import Definitions.hex_02.hex_51.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIdeleNotMulNormStatement
import Definitions.hex_e1.hex_bb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsInfEmbUnique
import Definitions.hex_0f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsFundamentalDomainOfHaar
import Theorems.hex_1d.hex_f4.Thm_GlobalTheory_VolHeckeCompare_finMat_eq
import Theorems.hex_38.hex_e2.Thm_GlobalTheory_VolHeckeCompare_infMat_eq
import Theorems.hex_ce.hex_a6.Thm_GlobalTheory_VolHeckeCompare_exists_finite_part
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.VolHeckeCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.VolHeckeCompare
theorem _root_.solution {D : D7} (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (V : HSp D) {P Q : ℕ}
    (A : D.what₂.Tau → Matrix (Fin P ⊕ Fin Q) (Fin V.rank) ℂ) (B : D.what₂.Tau → Set (UpqT P Q)) :
    UnitaryVolumePairs.volBox θ V A B = {h : GA D V | (∀ y, y ∈ latHat D.host.F D.host.E (L0c D V) ↔
                       (finMat D.sp.cm.sig V.gram h).mulVec y ∈ latHat D.host.F D.host.E (L0c D V)) ∧
        ∀ ρ, ∃ b ∈ B ρ, UpqT.mat b * A ρ = A ρ * infMat D.sp.cm.sig V.gram (θ ρ) h} := by
  ext h
  constructor
  · rintro ⟨k, ⟨hk, hl, -⟩, g, hg, rfl, hb⟩
    have e1 : finHom V (k * g) = finHom V k := by rw [map_mul, show finHom V g = 1 from hg, mul_one]
    have e2 : infHom V (k * g) = infHom V g := by rw [map_mul, show infHom V k = 1 from hk, one_mul]
    refine ⟨fun y => ?_, fun ρ => ?_⟩
    · rw [finMat_eq, e1]; exact hl y
    · rw [infMat_eq, e2]; exact hb ρ
  · rintro ⟨hl, hb⟩
    obtain ⟨k, hk, e⟩ := exists_finite_part V h
    refine ⟨k, ⟨hk, fun y => ?_, fun v hv => absurd hv (Finset.notMem_empty v)⟩, k⁻¹ * h, ?_, by group, fun ρ => ?_⟩
    · rw [finMat_eq, e]; exact hl y
    · show finHom V (k⁻¹ * h) = 1
      rw [map_mul, map_inv, e, inv_mul_cancel]
    · rw [infMat_eq, map_mul, map_inv, show infHom V k = 1 from hk, inv_one, one_mul]
      exact hb ρ
end GlobalTheory.VolHeckeCompare
