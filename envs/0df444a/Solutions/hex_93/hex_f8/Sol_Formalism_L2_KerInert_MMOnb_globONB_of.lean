-- Prove2me | solution 1 for Formalism.L2.KerInert.MMOnb.globONB_of
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:11:19.073333+00:00
-- url     : https://prove2.me/submissions/346fabff-52d8-4e67-919f-ba590cb7b33f

import Definitions.hex_d5.hex_b1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMOnb
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_a2.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GlobalOrthonormalBasisFour
import Theorems.hex_93.hex_89.Thm_Formalism_L2_KerInert_MMOnb_isLocONB_of_orthonormal
import Theorems.hex_fb.hex_38.Thm_Formalism_L2_KerInert_MMOnb_linInd_of_orthonormal
import Theorems.hex_e6.hex_a4.Thm_Formalism_L2_KerInert_MMOnb_mem_bq
import Theorems.hex_9b.hex_a9.Thm_Formalism_L2_KerInert_MMOnb_orth_bq
import Theorems.hex_75.hex_00.Thm_Formalism_L2_KerInert_MMOnb_qMat_col
import Theorems.hex_aa.hex_5d.Thm_Formalism_L2_KerInert_MMOnb_qMat_row
import Theorems.hex_e7.hex_1e.Thm_Formalism_L2_KerInert_MMOnb_span_bq
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.MMOnb
variable {D : D7}
theorem solution (h : OneCopyOrth) : GlobONB := by
  intro D p _ hp hin lam
  obtain ⟨m, e, u, hloc, horth, hu⟩ := h D p hp hin
  have hnum : ∀ i, 0 < (u i).num := fun i => Rat.num_pos.2 (hu i).1
  let n : Fin m → ℕ := fun i => (u i).num.toNat
  let dn : Fin m → ℕ := fun i => (u i).den
  have hnZ : ∀ i, ((n i : ℕ) : ℤ) = (u i).num := fun i => Int.toNat_of_nonneg (hnum i).le
  have hn0 : ∀ i, n i ≠ 0 := by
    intro i h0
    have h1 := hnZ i
    rw [h0, Nat.cast_zero] at h1
    exact (hnum i).ne h1
  have hd0 : ∀ i, dn i ≠ 0 := fun i => (u i).den_nz
  have hpp : p.Prime := Fact.out
  have hncop : ∀ i, Nat.Coprime (n i) p := by
    intro i
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hpp]
    intro hd
    apply (hu i).2.1
    rw [← hnZ i]
    exact Int.natCast_dvd_natCast.2 hd
  have hdcop : ∀ i, Nat.Coprime (dn i) p := by
    intro i
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hpp]
    exact (hu i).2.2.1
  have hval : ∀ i, hYY D (e i) (e i) = (((n i : ℚ) / (dn i : ℚ) : ℚ) : D.host.K) := by
    intro i
    rw [(hu i).2.2.2]
    congr 1
    have h1 : ((n i : ℚ)) = ((u i).num : ℚ) := by exact_mod_cast hnZ i
    rw [h1]
    exact (Rat.num_div_den (u i)).symm
  choose A B C Dq hsq using fun i => Nat.sum_four_squares (n i * dn i)
  let Q : Fin m → Matrix (Fin 4) (Fin 4) ℤ := fun i => qMat (A i) (B i) (C i) (Dq i)
  have hN : ∀ i, ((A i : ℤ) ^ 2 + (B i : ℤ) ^ 2 + (C i : ℤ) ^ 2 + (Dq i : ℤ) ^ 2) = ((n i * dn i : ℕ) : ℤ) := by
    intro i
    rw [← hsq i]
    push_cast
    ring
  have hQr : ∀ i k l, ∑ j, Q i k j * Q i l j = ((n i * dn i : ℕ) : ℤ) * if k = l then 1 else 0 := by
    intro i k l
    rw [← hN i]
    exact qMat_row _ _ _ _ k l
  have hQc : ∀ i j j', ∑ k, Q i k j * Q i k j' = ((n i * dn i : ℕ) : ℤ) * if j = j' then 1 else 0 := by
    intro i j j'
    rw [← hN i]
    exact qMat_col _ _ _ _ j j'
  let b : Fin (m * 4) → Matrix (Fin 2) (Fin 2) D.host.E := fun r => bq e n Q (finProdFinEquiv.symm r)
  have hon : Orthonormal D b := by
    intro r r'
    show hYY D (bq e n Q _) (bq e n Q _) = _
    rw [orth_bq e n dn Q hn0 hd0 hQr horth hval]
    simp only [EmbeddingLike.apply_eq_iff_eq]
  have hlb : LocBasis D p (YYl D (Formalism.MainNotions.StandardLatticesGL3.stdL D 2) (Formalism.MainNotions.StandardLatticesGL3.stdL D 2)) b := by
    refine ⟨linInd_of_orthonormal b hon, fun r => mem_bq p e n Q hn0 hncop hloc.2.1 _, ?_⟩
    intro y hy
    obtain ⟨s, hs, c, hc⟩ := span_bq p e n dn Q hn0 hQc hdcop hloc.2.2 y hy
    refine ⟨s, hs, fun r => c (finProdFinEquiv.symm r), ?_⟩
    rw [hc]
    exact (Equiv.sum_comp finProdFinEquiv.symm (fun ik => (((c ik : D.host.K) : D.host.E)) • bq e n Q ik)).symm
  exact ⟨m * 4, b, hlb, hon, fun σ _ => isLocONB_of_orthonormal p lam _ σ b hlb hon⟩
