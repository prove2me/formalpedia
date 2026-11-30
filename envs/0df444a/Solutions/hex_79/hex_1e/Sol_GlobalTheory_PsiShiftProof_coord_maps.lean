-- Prove2me | solution 1 for GlobalTheory.PsiShiftProof.coord_maps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T19:39:25.291805+00:00
-- url     : https://prove2.me/submissions/2ded21c8-3893-4df0-a92c-5f3821863aae

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Definitions.hex_be.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPullBasis
import Theorems.hex_f9.hex_91.Thm_GlobalTheory_PsiShiftProof_ker_mem_iff
import Theorems.hex_85.hex_d8.Thm_GlobalTheory_PsiShiftProof_ker_iff
import Theorems.hex_e5.hex_c0.Thm_GlobalTheory_PsiShiftProof_map_sub_one
import Theorems.hex_f6.hex_20.Thm_GlobalTheory_PsiShiftProof_iota_op
import Theorems.hex_4a.hex_50.Thm_GlobalTheory_PsiShiftProof_core_maps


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
theorem _root_.solution {a : ℤ} (h1 : 2 - (l : ℤ) ≤ a) (h2 : a ≤ 0) (x : Fin n → k⸨X⸩) (hx : ∀ i, ψ (x i) = 0)
    (hs : ∀ i, x i ∈ Dp k a) (i : Fin n) : ∑ m, R.φ (G i m) * R.γ (x m) - x i ∈ Dp k (a + 1) := by
  have := core_maps h5 _ (map_sub_one hι h5 G hG) (fun i => ι (x i)) (fun i => (ker_iff hψ).1 (hx i))
    (fun i => (ker_mem_iff hι hψ h1 (by omega) (hx i)).1 (hs i)) i
  rw [← iota_op hι, ← ker_iff hψ] at this
  exact (ker_mem_iff hι hψ (by omega) (by omega) this.1).2 this.2
end GlobalTheory.PsiShiftProof
