-- Prove2me | solution 1 for GlobalTheory.PerfdLat.zeta_sub_one_smul_mem_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:58:28.279612+00:00
-- url     : https://prove2.me/submissions/f5455c1f-c51c-455e-88d8-fe66a4ce874c

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_0e.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSubOneSmulMemBase

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory WittVector GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open scoped ChangeOfRings Pointwise
open GlobalTheory GlobalTheory.PerfdLat
namespace GlobalTheory.PerfdLat
theorem _root_.solution (p : ℕ) [Fact p.Prime] (D : PrismData p) (S : CycPerfd p) (G : PDivGroup p S.R)
    (c : ConstTate (eps S) G) : ∀ n, ∀ x ∈ H D c n, (zeta S.ε (n + 1) - 1) • x ∈ base S G.height := fun n x hx => by
  obtain ⟨k, -, h⟩ := (mem_H D c n x).1 hx
  exact (mem_base S _).2 ⟨_, h⟩
end GlobalTheory.PerfdLat
