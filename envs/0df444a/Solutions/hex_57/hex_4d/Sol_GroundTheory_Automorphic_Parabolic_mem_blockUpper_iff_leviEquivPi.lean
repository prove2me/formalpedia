-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.mem_blockUpper_iff_leviEquivPi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:36:23.648048+00:00
-- url     : https://prove2.me/submissions/9a5e6810-73a8-4312-903b-bd4878a8a112

import Mathlib
import Definitions.hex_67.hex_a9.Def_GroundTheory_AutomorphicForms_LeviCartan
import Definitions.hex_f9.hex_82.Def_GroundTheory_AutomorphicForms_LeviStagesInduction
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
import Theorems.hex_b8.hex_40.Thm_GroundTheory_Automorphic_Parabolic_leviEquivPi_apply
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal Topology
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α] (β : Fin n → α)
variable {β}
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution {α' : Type*} [LinearOrder α'] (γ : Fin n → α')
    (m : levi F n β) :
    (m : GL (Fin n) F) ∈ blockUpper F n γ ↔
      ∀ a, leviEquivPi F β m a ∈ blockUpper F (blockSize β a) (restrictFun β γ a) := by
  constructor
  · intro hm a k l hkl
    rw [leviEquivPi_apply]
    exact hm hkl
  · intro h i j hij
    by_cases hb : β i = β j
    · have hj : blockOf β j = blockOf β i := Subtype.ext hb.symm
      set a := blockOf β i
      set k := (fiberFin β a).symm ⟨i, rfl⟩
      set l := (fiberFin β a).symm ⟨j, hj⟩
      have hk : (fiberFin β a k).1 = i := by simp [k]
      have hl : (fiberFin β a l).1 = j := by simp [l]
      have hkl : restrictFun β γ a l < restrictFun β γ a k := by
        simp only [restrictFun, hk, hl]
        exact hij
      have := h a hkl
      rw [leviEquivPi_apply, hk, hl] at this
      exact this
    · exact mem_levi.1 m.2 i j hb
end GroundTheory.Automorphic.Parabolic
