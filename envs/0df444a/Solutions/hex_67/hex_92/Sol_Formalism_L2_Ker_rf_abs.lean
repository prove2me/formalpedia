-- Prove2me | solution 1 for Formalism.L2.Ker.rf_abs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:53:59.335916+00:00
-- url     : https://prove2.me/submissions/c3075841-0f96-4fea-85a4-4671e92fffac

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Theorems.hex_0c.hex_f3.Thm_Formalism_L2_Ker_rf_filter_reps
import Theorems.hex_7b.hex_c4.Thm_Formalism_L2_Ker_rf_sum_ind
import Theorems.hex_7f.hex_b7.Thm_Formalism_L2_Ker_rf_crit
import Theorems.hex_b6.hex_b2.Thm_Formalism_L2_Ker_rf_zero
import Theorems.hex_7f.hex_71.Thm_Formalism_L2_Ker_sum_reps_eq
import Theorems.hex_cc.hex_3d.Thm_Formalism_L2_Ker_sum_reps_shift
import Theorems.hex_b5.hex_13.Thm_Formalism_L2_Ker_twist_expand_series
import Theorems.hex_4c.hex_ce.Thm_Formalism_L2_Ker_twist_induced_class
import Theorems.hex_94.hex_f9.Thm_Formalism_L2_Ker_xiInd_shift
import Theorems.hex_b6.hex_20.Thm_Formalism_L2_Th1_H_Inv_opU_const_mul
import Theorems.hex_26.hex_88.Thm_Formalism_L2_Th1_H_Inv_opU_finset_sum
import Theorems.hex_3f.hex_6d.Thm_Formalism_L2_Th1_H_semicharacterBasic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace Formalism.L2.Ker
theorem _root_.solution (H : Sesq V) (α : V → ℂ) (A B A₁ B₁ Λ : AddSubgroup V) (hyp : SplitHyp H α A B Λ) (hyp₁ : SplitHyp H α A₁ B₁ Λ)
    (h1 : A ⊓ B₁ ≤ Λ) (h2 : B₁ ≤ (A ⊓ B₁) ⊔ (B ⊓ B₁)) (h4 : Λ ⊓ A ≤ A₁) (h5 : ∀ r ∈ Λ ⊓ A₁, ∃ u ∈ Λ ⊓ A, u - r ∈ B₁)
    (SA SB SA₁ SB₁ T : Finset V) (hSA : IsReps B (Λ ⊓ A) SA) (hSB : IsReps Λ B SB) (hSA₁ : IsReps B₁ (Λ ⊓ A₁) SA₁) (hSB₁ : IsReps Λ B₁ SB₁)
    (hT : IsReps B A T) (vol : ℝ) (θ : V → ℂ) (hθ : θ ∈ fixedBy H α Λ) {s : V} (hs : s ∈ A) (z : V) :
    xiInd H α vol B₁ SA₁ SB₁ θ s z = ∑ t ∈ T, indL B₁ (t - s) * xiInd H α vol B SA SB θ t z := by
  classical
  have hcl := twist_induced_class V H α A B Λ hyp SA SB hSA hSB vol θ hθ
  have hES := twist_expand_series V H α A B Λ hyp SA SB hSA hSB vol θ hθ
  have hZ := rf_zero H α A B A₁ B₁ Λ hyp hyp₁ h1 h2 h4 h5 SA SB SA₁ SB₁ hSA hSB hSA₁ hSB₁ vol θ hθ
  obtain ⟨hH, hA, hB, -, -, hΛ, -⟩ := hyp
  obtain ⟨-, -, hB₁s, -, hB₁, -⟩ := hyp₁
  have hAB : B ⊓ A ≤ B₁ := fun m hm =>
    rf_crit H hH α A B B₁ hB hB₁ h2 hm.1 fun t ht => (semicharacterBasic V H hH A α hA).2.2 ht.1 m hm.2
  have hF6 : B ⊓ (Λ ⊓ A) ≤ B₁ := fun m hm => hAB ⟨hm.1, hm.2.2⟩
  have hneg := (semicharacterBasic V H hH A α hA).2.1

  have hinner : ∀ v, ∑ t ∈ T, indL B₁ t * xiInd H α vol B SA SB θ t v = xiS H α vol SA₁ SB₁ (indL B₁) θ v := by
    intro v
    rw [← hZ v, hES (indL B₁) v, rf_sum_ind, rf_sum_ind]
    have e : Λ ⊓ A ⊓ B₁ = A ⊓ B₁ := le_antisymm (fun m hm => ⟨hm.1.2, hm.2⟩) (fun m hm => ⟨⟨h1 hm, hm.1⟩, hm.2⟩)
    have hr1 := rf_filter_reps hT hAB
    have hr2 := rf_filter_reps hSA hF6
    rw [e] at hr2
    exact sum_reps_eq hr1 hr2 (fun t => xiInd H α vol B SA SB θ t v) (fun x hx m hm hmB => hcl x hx.1 m hm.1 hmB v)

  have hinv : ∀ x ∈ A, ∀ m ∈ A, m ∈ B → indL B₁ (x + m - s) * xiInd H α vol B SA SB θ (x + m) z =
      indL B₁ (x - s) * xiInd H α vol B SA SB θ x z := by
    intro x hx m hm hmB
    rw [hcl x hx m hm hmB z]
    congr 1
    have hm1 : m ∈ B₁ := hAB ⟨hmB, hm⟩
    unfold indL
    by_cases hx1 : x - s ∈ B₁
    · rw [if_pos hx1, if_pos]
      have : x + m - s = (x - s) + m := by abel
      rw [this]; exact B₁.add_mem hx1 hm1
    · rw [if_neg hx1, if_neg]
      intro h
      apply hx1
      have : x - s = (x + m - s) - m := by abel
      rw [this]; exact B₁.sub_mem h hm1
  rw [← sum_reps_shift hT (fun t => indL B₁ (t - s) * xiInd H α vol B SA SB θ t z) hinv hs]
  have hterm : ∀ t ∈ T, indL B₁ (s + t - s) * xiInd H α vol B SA SB θ (s + t) z =
      α (-s) * opU H (-s) (fun v => indL B₁ t * xiInd H α vol B SA SB θ t v) z := by
    intro t ht
    rw [Inv.opU_const_mul, mul_left_comm, xiInd_shift H hH α A hA vol B SA SB θ (A.neg_mem hs) (hT.1 t ht) z]
    have e1 : s + t - s = t := by abel
    have e2 : t - -s = s + t := by abel
    rw [e1, e2]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Inv.opU_finset_sum, funext hinner, hneg s hs]
  rfl
end Formalism.L2.Ker
