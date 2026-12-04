-- Prove2me | solution 1 for GlobalTheory.PerfdLat.HodgeTateBal.toLie_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:51:37.502023+00:00
-- url     : https://prove2.me/submissions/93ff157b-0cc7-4e32-ac21-51e91ebab969

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_6b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfCompEqSmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_d5.hex_7f.Thm_GlobalTheory_PerfdLat_PrismData_mem_Fil


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory WittVector GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open scoped ChangeOfRings Pointwise
open GlobalTheory GlobalTheory.PerfdLat GlobalTheory.PerfdLat.HodgeTateBal
variable {p : ℕ} [Fact p.Prime]
variable (D : PrismData p) {S : CycPerfd p}
variable {G : PDivGroup p S.R} (c : ConstTate (eps S) G)
namespace GlobalTheory.PerfdLat.HodgeTateBal
theorem _root_.solution (y : Fin G.height → Ainf p S.R) : D.toLie G (inj D c y) = 0 := by
  have h : ∀ i, D.map S G.dual (PDivGroup.mu p S.R) (dualChar G (c.t i)) (D.l S) ∈ D.Fil G := fun i =>
    (D.mem_Fil G _).2 ⟨D.map S G.dual (PDivGroup.mu p S.R) (dualChar G (c.t i)) (D.l S), by
      rw [← D.map_φ, D.φ_l, map_smul]⟩
  have h1 : inj D c y ∈ D.Fil G := by
    rw [inj_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h i)
  exact LinearMap.mem_ker.1 h1
end GlobalTheory.PerfdLat.HodgeTateBal
