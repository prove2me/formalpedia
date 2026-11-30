-- Prove2me | solution 1 for GlobalTheory.Published.SiegelModel.rank_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:18:13.61014+00:00
-- url     : https://prove2.me/submissions/dfe787da-0bb6-4c35-94da-c5ad0d79f215

import Mathlib
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_9a.hex_40.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountSt
import Definitions.hex_87.hex_08.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConjInvIff_a2aa89bece1d147f
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_Published_SiegelModel_latBC_self
import Theorems.hex_84.hex_15.Thm_GlobalTheory_Published_SiegelModel_isBC_self
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul



set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.LieHt
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.SiegelModel
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
namespace GlobalTheory.Published.SiegelModel
theorem _root_.solution (h : HermFam K (Fin 1 → K)) (L : Submodule (𝓞 K) (Fin 1 → K)) (ε : ℝ) (hε : 0 < ε) :
    ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (_ : Algebra K K') (h' : HermFam K' (Fin 1 → K')) (x : Fin 1 → K'),
      IsBC h h' ∧ x ≠ 0 ∧ deg h L / (1 : ℕ) - Real.log (1 : ℕ) / 2 - ε ≤ deg h' (lineLat (latBC K' L) x) := by
  refine ⟨K, inferInstance, inferInstance, inferInstance, h, fun _ => 1, isBC_self h, fun e => one_ne_zero (congrFun e 0), ?_⟩
  have : lineLat L (fun _ : Fin 1 => (1 : K)) = L := by
    refine inf_eq_left.mpr fun v _ => ?_
    rw [Submodule.restrictScalars_mem, Submodule.mem_span_singleton]
    exact ⟨v 0, by ext i; simp [Subsingleton.elim i 0]⟩
  rw [latBC_self, this]
  simp [hε.le]
end GlobalTheory.Published.SiegelModel
