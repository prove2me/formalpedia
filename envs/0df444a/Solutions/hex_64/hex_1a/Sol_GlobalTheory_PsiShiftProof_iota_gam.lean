-- Prove2me | solution 1 for GlobalTheory.PsiShiftProof.iota_gam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T18:35:17.228179+00:00
-- url     : https://prove2.me/submissions/33b12479-454e-4053-bdb1-3ab9d3710db6

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Definitions.hex_be.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPullBasis
import Theorems.hex_86.hex_17.Thm_GlobalTheory_PsiLemmaCompare_isCyclotomic_iff
import Theorems.hex_22.hex_b3.Thm_P2M_GlobalTheory_PsiShiftProof_gamPi_eq__8698782f2765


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
theorem _root_.solution (x : k⸨X⸩) : ι (R.γ x) = gamPi k l (ι x) := by
  rw [← gamPi_eq']; exact ((isCyclotomic_iff R ι).1 hι).2.2.2.2 x
end GlobalTheory.PsiShiftProof
