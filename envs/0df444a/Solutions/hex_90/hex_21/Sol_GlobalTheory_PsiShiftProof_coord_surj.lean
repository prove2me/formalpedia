-- Prove2me | solution 1 for GlobalTheory.PsiShiftProof.coord_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:24:34.992316+00:00
-- url     : https://prove2.me/submissions/4c7ad329-ed02-453c-a422-bdb0f0a257ac

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Definitions.hex_be.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPullBasis
import Theorems.hex_30.hex_ec.Thm_GlobalTheory_PsiShiftProof_range_iff
import Theorems.hex_f9.hex_91.Thm_GlobalTheory_PsiShiftProof_ker_mem_iff
import Theorems.hex_85.hex_d8.Thm_GlobalTheory_PsiShiftProof_ker_iff
import Theorems.hex_e5.hex_c0.Thm_GlobalTheory_PsiShiftProof_map_sub_one
import Theorems.hex_f6.hex_20.Thm_GlobalTheory_PsiShiftProof_iota_op
import Theorems.hex_b3.hex_95.Thm_GlobalTheory_PsiShiftProof_core_inj
import Theorems.hex_8d.hex_29.Thm_GlobalTheory_PsiShiftProof_core_surj
import Theorems.hex_be.hex_28.Thm_GlobalTheory_PsiShiftProof_del_gam
import Theorems.hex_db.hex_ab.Thm_GlobalTheory_PsiShiftProof_del_phi
import Theorems.hex_b2.hex_e2.Thm_GlobalTheory_PsiShiftProof_psi_del


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PsiShiftProof
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam GlobalTheory.PhiGam.Inh GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters GlobalTheory.PsiLemmaCompare
variable {k : Type} [Field k] {l : ℕ} [hl : Fact l.Prime] [CharP k l]
  {R : RingPG k l} {ι : k⸨X⸩ →ₐ[k] k⸨X⸩} (hι : IsCyclotomic R ι)
include hι
variable {ψ : k⸨X⸩ →ₗ[k] k⸨X⸩} (hψ : ∀ x, ι (ψ x) = psiPi k l (ι x))
include hψ
variable {n : ℕ} (h5 : 5 ≤ l) (G : Matrix (Fin n) (Fin n) k⸨X⸩) (hG : ∀ i m, (G - 1) i m ∈ Dp k 1)
include h5 hG
namespace GlobalTheory.PsiShiftProof
theorem _root_.solution {a : ℤ} (h1 : 2 - (l : ℤ) ≤ a) (h2 : a ≤ 0) (z : Fin n → k⸨X⸩) (hz : ∀ i, ψ (z i) = 0)
    (hs : ∀ i, z i ∈ Dp k (a + 1)) : ∃ x : Fin n → k⸨X⸩, (∀ i, ψ (x i) = 0) ∧ (∀ i, x i ∈ Dp k a) ∧
      ∀ i, ∑ m, R.φ (G i m) * R.γ (x m) - x i = z i := by
  obtain ⟨y, y1, y2, y3⟩ := core_surj h5 _ (map_sub_one hι h5 G hG) (fun i => ι (z i))
    (fun i => (ker_iff hψ).1 (hz i)) (fun i => (ker_mem_iff hι hψ (by omega) (by omega) (hz i)).1 (hs i))
  have : ∀ i, ∃ x, ι x = y i := by
    intro i
    refine (range_iff hι _).2 fun t ht => ?_
    have hd : ∀ x, delPi k t (ι x) = ι x := fun x => (range_iff hι _).1 ⟨x, rfl⟩ t ht
    have := core_inj h5 _ (map_sub_one hι h5 G hG) (fun i => delPi k t (y i) - y i)
      (fun i => by rw [map_sub, psi_del, y1, map_zero, sub_zero]) (fun i => by
        have h3 := congrArg (delPi k t) (y3 i)
        have h4 := y3 i
        simp only [map_sub, map_sum, map_mul, del_phi, del_gam, Matrix.map_apply, hd, mul_sub,
          Finset.sum_sub_distrib] at h3 h4 ⊢
        linear_combination h3 - h4)
    exact sub_eq_zero.1 (congrFun this i)
  choose x hx using this
  have hk : ∀ i, ψ (x i) = 0 := fun i => by rw [ker_iff hψ, hx, y1]
  refine ⟨x, hk, fun i => (ker_mem_iff hι hψ h1 (by omega) (hk i)).2 (hx i ▸ y2 i), fun i => ι.injective ?_⟩
  change ι _ = ι _
  rw [iota_op hι, ← y3]
  simp only [hx]
end GlobalTheory.PsiShiftProof
