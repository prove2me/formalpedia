-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NewformLiftCuspidality.ech_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:04:24.778188+00:00
-- url     : https://prove2.me/submissions/303771bf-1128-47e9-ba20-e65405d17cad

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_73.hex_5e.Def_GroundTheory_AutomorphicForms_CompactAbelianCharacters
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_ed.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftCuspidality
import Theorems.hex_e3.hex_7f.Thm_GlobalTheory_CompanionTheory_NewformLiftCuspidality_ech_pc
import Theorems.hex_3b.hex_13.Thm_GroundTheory_Global_eq_of_forall_adelicChar_mul_eq
import Theorems.hex_1d.hex_a5.Thm_GroundTheory_Global_existsUnique_adeleQuotient_char_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NewformLiftCuspidality
open Ad3 Ad3.R
namespace GlobalTheory.CompanionTheory.NewformLiftCuspidality
theorem _root_.solution : Function.Bijective ech := by
  constructor
  · intro α β h
    refine eq_of_forall_adelicChar_mul_eq fun x => ?_
    rw [← ech_pc, ← ech_pc, h]
  · intro χ
    let χ' : AddChar (AdeleQuotient ℚ) Circle :=
      { toFun := fun c => χ (Multiplicative.ofAdd c)
        map_zero_eq_one' := map_one χ
        map_add_eq_mul' := fun a b => map_mul χ (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) }
    have hχ' : Continuous χ' := χ.continuous_toFun
    obtain ⟨ξ, hξ, -⟩ := existsUnique_adeleQuotient_char_eq χ' hχ'
    refine ⟨ξ, ContinuousMonoidHom.ext fun c => ?_⟩
    obtain ⟨x, rfl⟩ := pc_surjective c
    rw [ech_pc, ← hξ x]
    rfl
end GlobalTheory.CompanionTheory.NewformLiftCuspidality
