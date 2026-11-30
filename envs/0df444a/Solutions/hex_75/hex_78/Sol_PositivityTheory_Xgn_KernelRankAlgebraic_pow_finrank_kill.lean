-- Prove2me | solution 1 for PositivityTheory.Xgn.KernelRankAlgebraic.pow_finrank_kill
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T23:43:28.066377+00:00
-- url     : https://prove2.me/submissions/64123c26-dddd-4573-a7d1-fe2bbc8ed782

import Mathlib
import Definitions.hex_2b.hex_27.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_JordanBasisNilpotent
import Definitions.hex_c9.hex_d0.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelRankAlgebraicBound
import Theorems.hex_b8.hex_9b.Thm_PositivityTheory_Xgn_KernelRankAlgebraic_mem_G
import Theorems.hex_56.hex_c4.Thm_PositivityTheory_Xgn_KernelRankAlgebraic_mapsTo_G

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.KernelRankAlgebraic
namespace PositivityTheory.Xgn.KernelRankAlgebraic
theorem _root_.solution {k A : Type} [Field k] [CommRing A] [Algebra k A] [FiniteDimensional k A]
    (t π : A) (α : k) (hα : α ≠ 0) (hnil : IsNilpotent (π * t)) :
    ∀ v ∈ Module.End.maxGenEigenspace (Algebra.lsmul k k A t) α,
      π ^ (Module.finrank k (Module.End.maxGenEigenspace (Algebra.lsmul k k A t) α)) * v = 0 := by
  obtain ⟨N, hN⟩ := hnil
  set G := Module.End.maxGenEigenspace (Algebra.lsmul k k A t) α with hG
  have hkill : ∀ v ∈ G, π ^ N * v = 0 := by
    intro v hv
    obtain ⟨n, hn⟩ := (mem_G t α v).1 hv
    have hc : IsCoprime t (t - algebraMap k A α) := by
      refine ⟨algebraMap k A α⁻¹, -algebraMap k A α⁻¹, ?_⟩
      have : algebraMap k A α⁻¹ * algebraMap k A α = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hα, map_one]
      linear_combination this
    obtain ⟨a, b, hab⟩ := IsCoprime.pow (m := N) (n := n) hc
    rw [smul_eq_mul] at hn
    rw [mul_pow] at hN
    linear_combination (-(π ^ N * v)) * hab + (a * v) * hN + (π ^ N * b) * hn
  let f : Module.End k G := (Algebra.lsmul k k A π : Module.End k A).restrict (mapsTo_G t π α)
  have hf : ∀ (m : ℕ) (v : G), ((f ^ m) v : A) = π ^ m * v := by
    intro m
    induction m with
    | zero => intro v; simp
    | succ m ih =>
      intro v
      rw [pow_succ, Module.End.mul_apply, ih, pow_succ, mul_assoc]
      rfl
  have hnf : IsNilpotent f := ⟨N, by
    ext v
    rw [hf, hkill _ v.2]; rfl⟩
  have h0 : f ^ Module.finrank k G = 0 := by
    have := f.aeval_self_charpoly
    rw [hnf.charpoly_eq_X_pow_finrank] at this
    simpa using this
  intro v hv
  have := hf (Module.finrank k G) ⟨v, hv⟩
  rw [h0] at this
  simpa using this.symm
end PositivityTheory.Xgn.KernelRankAlgebraic
