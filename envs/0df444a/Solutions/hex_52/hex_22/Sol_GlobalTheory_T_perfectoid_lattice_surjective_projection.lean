-- Prove2me | solution 1 for GlobalTheory.T.perfectoid_lattice_surjective_projection
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:31:45.605483+00:00
-- url     : https://prove2.me/submissions/60bcfea9-7305-494d-a886-824edcd8c160

import Mathlib
import Definitions.hex_76.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerfectoidLatticeSurjectiveProjection
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_bd.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerfectoidLatticeSurjectiveProjectionStatement
import Theorems.hex_4c.hex_f2.Thm_GlobalTheory_PerfdLat_OmegaProj_exists_projection


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory WittVector GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open scoped ChangeOfRings Pointwise
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (D : PrismData p) (S : CycPerfd p) (G : PDivGroup p S.R) (c : ConstTate (eps S) G), Module.IsReflexive S.R G.dual.omega → ∃ pr : H D c 0 →ₗ[S.R] G.dual.omega, Function.Surjective pr ∧ (∀ x : H D c 0, (zeta S.ε 1 - 1) • pr x = c.al (x : Fin G.height → S.R)) ∧ ∀ x : H D c 0, pr x = 0 ↔ (x : Fin G.height → S.R) ∈ LinearMap.range c.alDual := by
  first | exact @GlobalTheory.PerfdLat.OmegaProj.exists_projection | exact GlobalTheory.PerfdLat.OmegaProj.exists_projection | (intros; apply GlobalTheory.PerfdLat.OmegaProj.exists_projection <;> assumption)
end _root_.GlobalTheory.T
