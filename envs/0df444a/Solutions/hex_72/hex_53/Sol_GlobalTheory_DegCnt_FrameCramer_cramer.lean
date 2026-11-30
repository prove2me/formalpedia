-- Prove2me | solution 1 for GlobalTheory.DegCnt.FrameCramer.cramer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:56:24.176718+00:00
-- url     : https://prove2.me/submissions/0b54dbee-2c3f-49ca-9477-074575d21f0d

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_61.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfForall
import Definitions.hex_94.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFlagPairingCramerOfLeadingCoeffs
import Theorems.hex_a7.hex_8b.Thm_GlobalTheory_DegCnt_FrameCramer_hermFlag_pairing_cramer_of_leadingCoeffs
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_3d.hex_11.Thm_GlobalTheory_DegCnt_IdealPow_ipow_sum_le
import Theorems.hex_1b.hex_07.Thm_GlobalTheory_DegCnt_IdealPow_star_mem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
open Formalism.MainNotions.S.Loc
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.FrameCramer
open Matrix
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V] {H : HermSpace K V} {r : ℕ}
variable [NumberField K] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
open GlobalTheory.DegCnt.IdealPow
namespace GlobalTheory.DegCnt.FrameCramer
theorem _root_.solution (F F' : FlagD H r) (Λ : Submodule (𝓞 K) V)
    (hint : ∀ x ∈ Λ, ∀ y ∈ Λ, H.B x y ∈ (1 : Submodule (𝓞 K) K)) {𝔡 : Ideal (𝓞 K)} (h : 𝔡 ≠ ⊥)
    (hs : ∀ x ∈ 𝔡, ∃ y ∈ 𝔡, (y : K) = star (x : K))
    (hF : ∀ a : Fin r, lead F Λ a.castSucc = ipow 𝔡 (-((r : ℤ) - a.val)))
    (hF' : ∀ a : Fin r, lead F' Λ a.castSucc = ipow 𝔡 (-((r : ℤ) - a.val))) {l : ℕ} (hl : l ≤ r) {u : K}
    (hu : u ∈ ipow 𝔡 (-(2 * ∑ a ∈ Finset.range l, ((r : ℤ) - a)))) :
    u * Dl F F' l (hl.trans (Nat.le_succ r)) ∈ (1 : Submodule (𝓞 K) K) ∧
    ∀ x ∈ F.Xa l, (∀ p ∈ Λ, p ∈ F'.Xa l → H.B x p ∈ (1 : Submodule (𝓞 K) K)) →
      (u * Dl F F' l (hl.trans (Nat.le_succ r))) • x ∈ Λ := by
  let n : Fin l ⊕ Fin l → ℤ := Sum.elim (fun a => -((r : ℤ) - a.val)) (fun a => -((r : ℤ) - a.val))
  have hn : -(2 * ∑ a ∈ Finset.range l, ((r : ℤ) - a)) = ∑ i, n i := by
    rw [Fintype.sum_sum_type, Finset.sum_range]
    simp only [n, Sum.elim_inl, Sum.elim_inr, Finset.sum_neg_distrib]
    ring
  rw [hn] at hu
  have key := fun (α : Fin l ⊕ Fin l → K) (hα : ∀ i, α i ∈ ipow 𝔡 (n i)) =>
    hermFlag_pairing_cramer_of_leadingCoeffs F F' Λ hint hl (fun a => α (Sum.inl a)) (fun a => star (α (Sum.inr a)))
      (fun a => by rw [hF]; exact hα (Sum.inl a)) (fun a => by rw [hF']; exact star_mem h hs (hα (Sum.inr a)))
  simp only [star_star, ← Fintype.prod_sum_type] at key
  refine ⟨ipow_sum_le h n ((1 : Submodule (𝓞 K) K).comap
    (LinearMap.mulRight (𝓞 K) (Dl F F' l (hl.trans (Nat.le_succ r))))) (fun α hα => (key α hα).1) hu, fun x hx hp => ?_⟩
  have := ipow_sum_le h n (Λ.comap ((LinearMap.toSpanSingleton K V
    (Dl F F' l (hl.trans (Nat.le_succ r)) • x)).restrictScalars (𝓞 K))) (fun α hα => by
      have := (key α hα).2 x hx hp
      rwa [mul_smul] at this) hu
  rw [mul_smul]
  exact this
end GlobalTheory.DegCnt.FrameCramer
