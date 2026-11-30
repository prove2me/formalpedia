-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.parabolicChart_leftModulus_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:23:43.29681+00:00
-- url     : https://prove2.me/submissions/086785fc-848b-410f-94b6-48579ef0fd8e

import Mathlib
import Definitions.hex_89.hex_79.Def_GroundTheory_AutomorphicForms_GL2_GJZetaDefs
import Definitions.hex_92.hex_2e.Def_GroundTheory_AutomorphicForms_Measures
import Definitions.hex_35.hex_e9.Def_GroundTheory_AutomorphicForms_GL2_GJParabolicFubini
import Theorems.hex_a1.hex_72.Thm_GroundTheory_Automorphic_GodementJacquet_eq_one_of_mem_compact
import Theorems.hex_d3.hex_a8.Thm_GroundTheory_Automorphic_Parabolic_exists_compactOpen_unipotentRadical
import Theorems.hex_09.hex_78.Thm_GroundTheory_Automorphic_Parabolic_mem_unipotentRadical


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Iwasawa Measures MeasureTheory Measure Topology Set
open scoped NNReal ENNReal
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α]
variable [MeasurableSpace F] [BorelSpace F] [MeasurableSpace (GL (Fin n) F)]
  [BorelSpace (GL (Fin n) F)]
variable {β : Fin n → α}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution {p : blockUpper F n β}
    (hp : (p : GL (Fin n) F) ∈ unipotentRadical F n β) :
    (parabolicChart F n β).leftModulus p = 1 := by
  obtain ⟨K, hKc, -, hK⟩ := exists_compactOpen_unipotentRadical
    ({⟨(p : GL (Fin n) F), hp⟩} : Finset (unipotentRadical F n β))
  have hle : ∀ x : unipotentRadical F n β, (x : GL (Fin n) F) ∈ blockUpper F n β :=
    fun x => (mem_unipotentRadical.1 x.2).1
  let φ : unipotentRadical F n β →* blockUpper F n β :=
    { toFun := fun x => ⟨x, hle x⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hφ : Continuous φ := continuous_induced_rng.2 continuous_subtype_val
  have := eq_one_of_mem_compact (((parabolicChart F n β).leftModulusHom).comp φ)
    ((LinearChart.continuous_leftModulus _).comp hφ) hKc (hK _ (Finset.mem_singleton_self _))
  exact this
end GroundTheory.Automorphic.GodementJacquet
