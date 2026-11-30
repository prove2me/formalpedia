-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.CharExt.isIntegral_pairWith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:59:00.195637+00:00
-- url     : https://prove2.me/submissions/acc8dd20-5186-4958-8978-49865c256ead

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_7d.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderContainsCharacters
import Theorems.hex_f6.hex_5d.Thm_GlobalTheory_CompanionTheory_Ar_BT_CharExt_conv_mem
import Theorems.hex_d7.hex_c3.Thm_GlobalTheory_CompanionTheory_Ar_BT_CharExt_range_psi
import Theorems.hex_59.hex_96.Thm_GlobalTheory_CompanionTheory_Ar_BT_CharExt_pairWith_conv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.BT TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.CharExt
variable {R : Type} [CommRing R] {T : Type} [CommGroup T] [Fintype T]
variable (K : Type) [Field K] [Algebra R K]
variable {K}
namespace GlobalTheory.CompanionTheory.Ar.BT.CharExt
theorem _root_.solution [FaithfulSMul R K] {A : Subalgebra R (T → R)} (hA : IsHopfOrder A)
    {c : T → K} (hc : ∀ x y, c (x * y) = c x * c y) (hc1 : c 1 = 1)
    {l : T → K} (hl : l ∈ dualOrder K A) : IsIntegral R (pairWith (R := R) c l) := by
  classical
  obtain ⟨d, hd0, hd⟩ := hA.full
  haveI := hA.finite
  haveI := hA.projective
  have hfg : (dualOrder K A).FG := by
    rw [← range_psi hd0 hd]
    rw [← Submodule.map_top]
    exact (Module.Finite.fg_top (R := R) (M := Module.Dual R A)).map _
  let M : Submodule R K := (dualOrder K A).map (pairWith (R := R) c)
  have hone : (1 : K) ∈ M := by
    refine ⟨Pi.single 1 1, ?_, ?_⟩
    · intro f _
      exact ⟨f 1, by simp [Pi.single_apply]⟩
    · simp [pairWith, Pi.single_apply, hc1]
  have hmul : ∀ x ∈ M, ∀ y ∈ M, x * y ∈ M := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨conv a b, conv_mem hA.comul ha hb, pairWith_conv hc a b⟩
  let S : Subalgebra R K := M.toSubalgebra hone (fun x y hx hy => hmul x hx y hy)
  exact IsIntegral.of_mem_of_fg S (by simpa [S] using hfg.map _) _ ⟨l, hl, rfl⟩
end GlobalTheory.CompanionTheory.Ar.BT.CharExt
