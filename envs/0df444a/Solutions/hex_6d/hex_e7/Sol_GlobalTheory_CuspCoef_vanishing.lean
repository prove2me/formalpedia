-- Prove2me | solution 1 for GlobalTheory.CuspCoef.vanishing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:37:17.174219+00:00
-- url     : https://prove2.me/submissions/35f58515-50de-4858-adbe-bc6735f74285

import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CartanAntitone
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonJacquetOfPerm
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_d7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryAdmissibleMatrixCoefficient
import Definitions.hex_a4.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSupercuspidalOfIsCuspidal
import Theorems.hex_d7.hex_aa.Thm_GlobalTheory_CuspCoef_contraction
import Theorems.hex_db.hex_ef.Thm_GlobalTheory_CuspCoef_fix_mem_nhds
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf



set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.CuspCoef
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CuspCoef
theorem _root_.solution {N r t : ℕ} (h : r + t = N) {ϖ : kˣ} (hϖ : valuation k (ϖ : k) = uniformizer k)
    {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V)
    (hJ : twKer π (unipRad k (two (stdSum h))) 1 = ⊤) (l : Module.Dual ℂ V)
    (hl : IsOpen {g | π.dual g l = l}) (w : V) :
    ∃ M : ℕ, ∀ ν : Fin N → ℤ, (∀ i j : Fin N, (i : ℕ) < r → r ≤ (j : ℕ) → (M : ℤ) ≤ ν i - ν j) →
      l (π (GlobalTheory.GLDoubling.torusElt k (Fin N) ϖ ν) w) = 0 := by
  have hw : w ∈ twKer π (unipRad k (two (stdSum h))) 1 := hJ ▸ Submodule.mem_top
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, y, rfl⟩ := hx
    obtain ⟨M, hM⟩ := contraction h hϖ u.1 u.2 _ (fix_mem_nhds π l hl)
    refine ⟨M, fun ν hν => ?_⟩
    have hfix := hM ν hν
    set T := GlobalTheory.GLDoubling.torusElt k (Fin N) ϖ ν
    have e : π T (π u y) = π (T * u * T⁻¹) (π T y) := by
      rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
      congr 2
      group
    simp only [MonoidHom.one_apply, Units.val_one, one_smul, map_sub, e]
    rw [hfix (π T y), sub_self]
  | zero => exact ⟨0, fun _ _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨M1, h1⟩ := hx
    obtain ⟨M2, h2⟩ := hy
    refine ⟨max M1 M2, fun ν hν => ?_⟩
    rw [map_add, map_add, h1 ν fun i j hi hj => le_trans (by simp) (hν i j hi hj),
      h2 ν fun i j hi hj => le_trans (by simp) (hν i j hi hj), add_zero]
  | smul c x _ hx =>
    obtain ⟨M, hM⟩ := hx
    exact ⟨M, fun ν hν => by rw [map_smul, map_smul, hM ν hν, smul_zero]⟩
end GlobalTheory.CuspCoef
