-- Prove2me | solution 1 for GlobalTheory.PsiShiftProof.iota_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:02:45.296906+00:00
-- url     : https://prove2.me/submissions/03e85a1e-a748-4580-b130-f2b2ad1b7d8b

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Definitions.hex_be.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPullBasis
import Theorems.hex_d4.hex_40.Thm_GlobalTheory_PsiShiftProof_map_mem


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
namespace GlobalTheory.PsiShiftProof
theorem _root_.solution {a : ℤ} {x : k⸨X⸩} (hx : x ∈ Dp k a) : ι x ∈ Dp k ((l - 1) * a) := by
  have := map_mem (σ := (ι : k⸨X⸩ →+* k⸨X⸩)) hι.2.1 hι.1 hx
  rwa [Nat.cast_sub hl.out.one_le, Nat.cast_one] at this
end GlobalTheory.PsiShiftProof
