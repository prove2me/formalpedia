-- Prove2me | solution 1 for GlobalTheory.VolHeckeCompare.resEta_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:57:22.304354+00:00
-- url     : https://prove2.me/submissions/8e28d8cb-2450-4951-8154-19838a8f83c0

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
import Theorems.hex_7b.hex_e9.Thm_GlobalTheory_VolHeckeCompare_idF_eq
import Theorems.hex_3d.hex_24.Thm_GlobalTheory_VolHeckeCompare_exists_isEta
import Theorems.hex_64.hex_d7.Thm_GlobalTheory_VolHeckeCompare_IsEta_mul_self
import Theorems.hex_cc.hex_6b.Thm_GlobalTheory_VolHeckeCompare_eq_of_coe_eq_eta
import Theorems.hex_7d.hex_52.Thm_GlobalTheory_VolHeckeCompare_isEta_unique_iff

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
theorem _root_.solution (D : D7) (χ : (AE D)ˣ →* Circle) (n : ℕ) :
    ResEta D χ n ↔ UnitaryVolumePairs.RestrictsToEtaPow χ n := by
  have hsq : ∀ a, UnitaryVolumePairs.eta D a ^ 2 = 1 := fun a => by
    unfold UnitaryVolumePairs.eta
    split_ifs <;> norm_num
  have hsq' : ∀ η, IsEta D η → ∀ a, η a ^ 2 = 1 := fun η h a => by rw [pow_two]; exact IsEta_mul_self h a
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · constructor
    · rintro ⟨⟨η, hη⟩, h⟩ a
      rw [pow_mul, hsq, one_pow, ← idF_eq, h η hη a, pow_mul, hsq' η hη, one_pow]
      rfl
    · intro h
      refine ⟨exists_isEta D, fun η hη a => Circle.ext ?_⟩
      rw [idF_eq, h a, pow_mul, hsq, one_pow, pow_mul, hsq' η hη, one_pow]
      rfl
  · constructor
    · rintro ⟨⟨η, hη⟩, h⟩ a
      have hu : ∀ η', IsEta D η' → η' = χ.comp (idF D) := fun η' h' => MonoidHom.ext fun b => by
        rw [MonoidHom.comp_apply, h η' h' b, pow_succ, pow_mul, hsq' η' h', one_pow, one_mul]
      rw [pow_succ, pow_mul, hsq, one_pow, one_mul]
      exact (isEta_unique_iff D (χ.comp (idF D))).1 ⟨hu η hη ▸ hη, hu⟩ a
    · intro h
      refine ⟨exists_isEta D, fun η hη a => ?_⟩
      have e : ∀ b, ((χ.comp (idF D)) b : ℂ) = UnitaryVolumePairs.eta D b := fun b => by
        have hb := h b
        rwa [pow_succ, pow_mul, hsq, one_pow, one_mul] at hb
      rw [pow_succ, pow_mul, hsq' η hη, one_pow, one_mul, eq_of_coe_eq_eta e hη]
      rfl
end GlobalTheory.VolHeckeCompare
