-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CTFin.CapStable.cap_mem_nInvAlg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:33:04.356158+00:00
-- url     : https://prove2.me/submissions/7fc2377f-8979-455a-8f9e-904244b8513a

import Definitions.hex_94.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapS
import Definitions.hex_d0.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliConstantTermVanishing
import Theorems.hex_5f.hex_df.Thm_GlobalTheory_CompanionTheory_CTFin_CapStable_qdet_mem
import Theorems.hex_9b.hex_49.Thm_GlobalTheory_CompanionTheory_CTFin_CapStable_Eop_mem_of
import Theorems.hex_0c.hex_05.Thm_GlobalTheory_CompanionTheory_CTFin_CapStable_lie_mem_nInvAlg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin Matrix Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTFin GlobalTheory.CompanionTheory.CTFin.CapStable
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {r s : ℕ}
namespace GlobalTheory.CompanionTheory.CTFin.CapStable
theorem _root_.solution (a r : ℕ) (τ : E →+* ℂ) (u : ℂ) : cap (a := a) τ u ∈ nInvAlg E a r :=
  qdet_mem _ _ (fun i j => Eop_mem_of _ τ _ _ fun x => lie_mem_nInvAlg a r _) _
end GlobalTheory.CompanionTheory.CTFin.CapStable
