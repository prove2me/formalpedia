-- Prove2me | solution 1 for Formalism.L2.Th1.F2.is_lattice_smul_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:02:54.213835+00:00
-- url     : https://prove2.me/submissions/11936755-3141-4e83-a78e-9c69905ae711

import Definitions.hex_61.hex_de.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_IsLatClosure
import Definitions.hex_3b.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_ExistsInitialThetaValue
import Definitions.hex_91.hex_5f.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_Bridge
import Theorems.hex_bc.hex_37.Thm_Formalism_L2_Th1_F2_is_lattice_closure_holds
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_71.hex_73.Thm_Formalism_L2_Th1_F_areaPos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F2
open NumberField Polynomial
open scoped Pointwise
open Formalism.BasicNotions (D7)
open Formalism.L2.GlobalTheoryTheory Formalism.MainNotions
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5
namespace Formalism.L2.Th1.F2
theorem _root_.solution : IsLatSmul := by
  rintro Λ c hc ⟨L, rfl⟩
  have h1 : L.lattice.toAddSubgroup = AddSubgroup.closure {L.ω₁, L.ω₂} := Submodule.span_int_eq_addSubgroupClosure _
  have h0 : c • AddSubgroup.closure {L.ω₁, L.ω₂} = AddSubgroup.closure {c • L.ω₁, c • L.ω₂} := by
    change AddSubgroup.map (DistribSMul.toAddMonoidHom ℂ c) _ = _
    rw [AddMonoidHom.map_closure, Set.image_pair]
    rfl
  rw [h1, h0]
  apply is_lattice_closure_holds
  have hpos := F.areaPos L
  unfold F.area at hpos
  have h2 : ((starRingEnd ℂ) L.ω₁ * L.ω₂).im ≠ 0 := abs_pos.mp hpos
  have h3 : (starRingEnd ℂ) (c • L.ω₁) * (c • L.ω₂) = ((Complex.normSq c : ℝ) : ℂ) * ((starRingEnd ℂ) L.ω₁ * L.ω₂) := by
    rw [smul_eq_mul, smul_eq_mul, map_mul, Complex.normSq_eq_conj_mul_self]
    ring
  rw [h3, Complex.im_ofReal_mul]
  exact mul_ne_zero (Complex.normSq_pos.mpr hc).ne' h2
end Formalism.L2.Th1.F2
