-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SmallSec.isCompact_secSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:09:39.464496+00:00
-- url     : https://prove2.me/submissions/a617876c-9216-4f36-a035-681d85342492

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_95.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetThreePointsEqExpansion
import Definitions.hex_eb.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerAdditiveCharacterEquivariance
import Definitions.hex_72.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSmoothness
import Definitions.hex_e8.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerWellDefined
import Definitions.hex_82.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecSet
import Definitions.hex_57.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLocallyConstantOfIsStd
import Theorems.hex_bc.hex_a6.Thm_GlobalTheory_CompanionTheory_SmallSec_isClopen_secSet
import Theorems.hex_96.hex_0f.Thm_GroundTheory_Automorphic_Spherical_Bdd_add
import Theorems.hex_98.hex_11.Thm_GroundTheory_LocalField_CongrData_add
import Theorems.hex_3d.hex_56.Thm_GroundTheory_LocalField_IsCharacter_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.SmallSec
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SmallSec
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.SmallSec
theorem _root_.solution (m : ℕ) : IsCompact (secSet F m) := by
  set A : Set F := (valBall F (m : ℤ) : Set F) ∪ ((fun x => x + 1) '' (valBall F (m : ℤ) : Set F)) ∪
    (valBall F (-(m : ℤ)) : Set F) with hA
  have hAc : IsCompact A :=
    ((isCompact_valBall _).union ((isCompact_valBall _).image (continuous_id.add continuous_const))).union
      (isCompact_valBall _)
  have hbox : IsCompact (Set.univ.pi fun _ : Fin 2 => Set.univ.pi fun _ : Fin 3 => A) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => hAc
  refine IsCompact.of_isClosed_subset hbox (isClopen_secSet m).1 ?_
  rintro X ⟨h00, h01, h10, h11, h02, h12⟩ i - j -
  have s1 : ∀ {x : F}, x ∈ valBall F (m : ℤ) → x ∈ A := fun h => Or.inl (Or.inl h)
  have s2 : ∀ {x : F}, x - 1 ∈ valBall F (m : ℤ) → x ∈ A :=
    fun {x} h => Or.inl (Or.inr ⟨x - 1, h, sub_add_cancel x 1⟩)
  have s3 : ∀ {x : F}, x ∈ valBall F (-(m : ℤ)) → x ∈ A := fun h => Or.inr h
  fin_cases i <;> fin_cases j
  · exact s2 h00
  · exact s1 h01
  · exact s3 h02
  · exact s1 h10
  · exact s2 h11
  · exact s3 h12
end GlobalTheory.CompanionTheory.SmallSec
