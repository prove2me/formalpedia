-- Prove2me | solution 1 for PositivityTheory.HtPt.Famproj.exists_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:44:20.800125+00:00
-- url     : https://prove2.me/submissions/69a2cb64-929d-4d19-b6d8-bb9158541aa7

import Mathlib
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_ba.hex_e4.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FamprojAlg
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Famproj
open NumberField GlobalTheory.CompanionTheory.Ar.HT
variable {A Ω V : Type} [CommRing A] [Field Ω] [Algebra A Ω] [AddCommGroup V] [Module Ω V] [Module A V]
  [IsScalarTower A Ω V]
namespace PositivityTheory.HtPt.Famproj
theorem _root_.solution (m : Ideal A) [hm : m.IsPrime] (R : Subring Ω)
    (hR : ∀ r ∈ R, ∃ t ∉ m, ∃ a : A, algebraMap A Ω t * r = algebraMap A Ω a) (M : Submodule A V) {x : V}
    (hx : x ∈ Submodule.span R (M : Set V)) : ∃ t ∉ m, t • x ∈ M := by
  have h1 : (1 : A) ∉ m := fun h => hm.ne_top ((Ideal.eq_top_iff_one _).2 h)
  induction hx using Submodule.span_induction with
  | mem y hy => exact ⟨1, h1, by simpa using hy⟩
  | zero => exact ⟨1, h1, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨t1, ht1, hy1⟩ := hy
    obtain ⟨t2, ht2, hz2⟩ := hz
    refine ⟨t1 * t2, fun h => (hm.mem_or_mem h).elim ht1 ht2, ?_⟩
    rw [smul_add]
    apply M.add_mem
    · rw [mul_comm, mul_smul]
      exact M.smul_mem _ hy1
    · rw [mul_smul]
      exact M.smul_mem _ hz2
  | smul r y _ hy =>
    obtain ⟨t', ht', hy'⟩ := hy
    obtain ⟨t, ht, a, hta⟩ := hR r r.2
    have key : t • (r • y) = a • y := by
      rw [← algebraMap_smul Ω t, Subring.smul_def, smul_smul, hta, algebraMap_smul]
    refine ⟨t' * t, fun h => (hm.mem_or_mem h).elim ht' ht, ?_⟩
    rw [mul_smul, key, smul_comm]
    exact M.smul_mem _ hy'
end PositivityTheory.HtPt.Famproj
