-- Prove2me | solution 1 for GlobalTheory.CompactHarm.exists_unique_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:05:25.076911+00:00
-- url     : https://prove2.me/submissions/cb8d7967-c31f-4784-a407-b1e532e459af

import Mathlib
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowHighestLeSpanColWordComplex
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueJointTop
import Theorems.hex_26.hex_1c.Thm_GlobalTheory_CompactHarm_row_degree
import Theorems.hex_dd.hex_03.Thm_GlobalTheory_CompactHarm_row_invariant
import Theorems.hex_5d.hex_2f.Thm_GlobalTheory_Capelli_mixedOp_apply
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_11.hex_18.Thm_GlobalTheory_Harm_HighestUnique_rowOp_self
import Theorems.hex_5f.hex_2b.Thm_GlobalTheory_Harm_HighestUnique_weight_eq_mixedWeight
import Theorems.hex_37.hex_ad.Thm_GlobalTheory_Harm_antitone_mixedWeight
import Theorems.hex_5a.hex_76.Thm_GlobalTheory_Harm_colLie_apply
import Theorems.hex_1d.hex_43.Thm_GlobalTheory_Harm_colLie_diag_comm
import Theorems.hex_16.hex_05.Thm_GlobalTheory_Harm_colLie_lie
import Theorems.hex_f0.hex_ac.Thm_GlobalTheory_Harm_colLie_mem_of_colAct_mem
import Theorems.hex_36.hex_c2.Thm_GlobalTheory_Harm_exists_eq_smul_basePoly
import Theorems.hex_e4.hex_f4.Thm_GlobalTheory_Harm_iSup_iInf_eigenspace_colLie
import Theorems.hex_95.hex_56.Thm_GlobalTheory_Harm_mem_rowHighest_iff_of_charZero
import Theorems.hex_b3.hex_37.Thm_GlobalTheory_Harm_partOf_diffOf
import Theorems.hex_ca.hex_9e.Thm_GlobalTheory_Harm_rowHighest_ne_bot
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_exists_highest_vector
import Theorems.hex_f5.hex_f5.Thm_GlobalTheory_highest_weight_antitone
import Theorems.hex_94.hex_ae.Thm_P2M_GlobalTheory_Harm_rowAddX_eq_bind__2385c0e98267
import Theorems.hex_ea.hex_1a.Thm_P2M_GlobalTheory_Harm_rowAddY_eq_bind__bbd0821ef053
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Capelli.polar_apply



set_option autoImplicit false
open MvPolynomial GlobalTheory.Capelli GlobalTheory.Harm GlobalTheory.Harm.HighestUnique
open GlobalTheory GlobalTheory.CompactHarm
variable {σ τ : Type} {k l m p q : ℕ}
namespace GlobalTheory.CompactHarm
theorem _root_.solution (h : p + q ≤ m) (a : Fin p → ℕ) (b : Fin q → ℕ) (ha : Antitone a)
    (hb : Antitone b) :
    ∃ Q₀ : Poly ℂ Unit p q (Fin m), Q₀ ≠ 0 ∧
      JointTop (fun w => xVar () w.1 w.2) (fun w => yVar () w.1 w.2)
        (fun i => (mixedWeight m a b i : ℂ)) (fun c => a c) (fun d => b d) Q₀ ∧
      ∀ Q, JointTop (fun w => xVar () w.1 w.2) (fun w => yVar () w.1 w.2)
        (fun i => (mixedWeight m a b i : ℂ)) (fun c => a c) (fun d => b d) Q →
        ∃ r : ℂ, Q = r • Q₀ := by
  classical
  set z : Fin p × Fin m → Var Unit p q (Fin m) := fun w => xVar () w.1 w.2 with hzd
  set y : Fin q × Fin m → Var Unit p q (Fin m) := fun w => yVar () w.1 w.2 with hyd
  have hz : Function.Injective z := fun u w e => by simpa [z, Prod.ext_iff] using e
  have hy : Function.Injective y := fun u w e => by simpa [y, Prod.ext_iff] using e
  have hzy : ∀ u w, z u ≠ y w := fun u w => by simp [z, y]
  let c : Unit → Fin p → ℕ := fun _ => diffOf a
  let c' : Unit → Fin q → ℕ := fun _ => diffOf b
  have hc : ∀ t, partOf (c t) = a := fun _ => partOf_diffOf ha
  have hc' : ∀ t, partOf (c' t) = b := fun _ => partOf_diffOf hb
  let W : Submodule ℂ (Poly ℂ Unit p q (Fin m)) := rowHighest ℂ c c'
  have hs : ∀ t k l, ∀ w ∈ W, colLie ℂ p q t k l w ∈ W := fun t k l w hw =>
    colLie_mem_of_colAct_mem _ (fun g _ hP => colAct_mem_rowHighest g hP) t k l hw
  obtain ⟨v, hv, hv0, hup, μ, hμ⟩ := exists_highest_vector (colLie ℂ p q) colLie_diag_comm
    (iSup_iInf_eigenspace_colLie ℂ Unit p q (Fin m)) W hs (rowHighest_ne_bot h c c')
  have hant := fun t => highest_weight_antitone _ (colLie_lie t) W (hs t) v hv hv0 _ (hup t) (hμ t)
  obtain ⟨r₀, hr₀⟩ := exists_eq_smul_basePoly h c c' hv μ hant
    (fun t k l hkl => (colLie_apply t k l v).symm.trans (hup t k l hkl))
    fun t k => (colLie_apply t k k v).symm.trans (hμ t k)
  obtain ⟨hh, hrx, hry, hix, hiy⟩ := mem_rowHighest_iff_of_charZero.1 hv
  simp only [rowAddX_eq_bind₁, hc] at hix hrx
  simp only [rowAddY_eq_bind₁, hc'] at hiy hry
  have hh' := fun i j => (laplacian_apply () i j v).symm.trans (hh () i j)
  have hup' : ∀ k l, k < l → mixedOp ℂ z y k l v = 0 := fun k l hkl =>
    (mixedOp_apply _ _ _ _ _).trans ((colLie_apply () k l v).symm.trans (hup () k l hkl))
  have hμ' : ∀ k, mixedOp ℂ z y k k v = (μ () k : ℂ) • v := fun k =>
    (mixedOp_apply _ _ _ _ _).trans ((colLie_apply () k k v).symm.trans (hμ () k))
  have hw := weight_eq_mixedWeight h z hz y hy hzy a b ha hb (hrx ()) (hry ()) (hix ()) (hiy ())
    hh' (μ ()) (hant ()) hup' hμ' hv0
  refine ⟨v, hv0, ⟨hup', hw ▸ hμ', fun i j hij => (row_invariant z hz v hij).2 (hix () i j hij),
    fun i => by simpa using rowOp_self z (hrx () i),
    fun i j hij => (row_invariant y hy v hij).2 (hiy () i j hij),
    fun i => by simpa using rowOp_self y (hry () i), hh'⟩, ?_⟩
  rintro Q ⟨g1, g2, g3, g4, g5, g6, g7⟩
  have hQ : Q ∈ rowHighest ℂ c c' := by
    refine mem_rowHighest_iff_of_charZero.2 ⟨fun t i j => (laplacian_apply t i j Q).trans (g7 i j),
      fun t i s hs => ?_, fun t i s hs => ?_, fun t i j hij s => ?_, fun t i j hij s => ?_⟩
    · rw [hc t]; exact Nat.cast_injective (R := ℂ) (row_degree z (g4 i) hs)
    · rw [hc' t]; exact Nat.cast_injective (R := ℂ) (row_degree y (g6 i) hs)
    · rw [rowAddX_eq_bind₁]; exact (row_invariant z hz Q hij).1 (g3 i j hij) s
    · rw [rowAddY_eq_bind₁]; exact (row_invariant y hy Q hij).1 (g5 i j hij) s
  obtain ⟨r, hr⟩ := exists_eq_smul_basePoly h c c' hQ (fun _ => mixedWeight m a b)
    (fun _ => antitone_mixedWeight m ha hb)
    (fun t k l hkl => (mixedOp_apply z y k l Q).symm.trans (g1 k l hkl))
    fun t k => (mixedOp_apply z y k k Q).symm.trans (g2 k)
  have hr0 : r₀ ≠ 0 := fun e => hv0 (by rw [hr₀, e, zero_smul])
  exact ⟨r / r₀, by rw [hr, hr₀, smul_smul, div_mul_cancel₀ _ hr0]⟩
end GlobalTheory.CompactHarm
