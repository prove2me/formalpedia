-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CTFin.CapStable.capR_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:21:28.924282+00:00
-- url     : https://prove2.me/submissions/7fd2b6bd-b381-436c-bda7-84197d5839d6

import Definitions.hex_94.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapS
import Definitions.hex_d0.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliConstantTermVanishing
import Theorems.hex_5f.hex_df.Thm_GlobalTheory_CompanionTheory_CTFin_CapStable_qdet_mem
import Theorems.hex_9b.hex_49.Thm_GlobalTheory_CompanionTheory_CTFin_CapStable_Eop_mem_of
import Theorems.hex_9d.hex_7b.Thm_GlobalTheory_CompanionTheory_CTFin_CapStable_lie_block_mem
import Theorems.hex_03.hex_2a.Thm_GlobalTheory_CompanionTheory_CTFin_CapStable_single_castAdd
import Theorems.hex_1f.hex_d8.Thm_GlobalTheory_CuspRep_lieS_apply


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
theorem _root_.solution (τ : E →+* ℂ) (u : ℂ) : capR r s τ u ∈ vanAlg E r s :=
  qdet_mem _ _ (fun i j => Eop_mem_of _ τ _ _ fun x => by
    rw [lieS_apply, single_castAdd]; exact lie_block_mem _ _) _
end GlobalTheory.CompanionTheory.CTFin.CapStable
