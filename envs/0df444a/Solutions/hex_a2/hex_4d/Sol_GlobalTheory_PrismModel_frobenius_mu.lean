-- Prove2me | solution 1 for GlobalTheory.PrismModel.frobenius_mu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:16:54.745786+00:00
-- url     : https://prove2.me/submissions/c3af2b06-127c-43c4-82e1-32cf98184fa7

import Mathlib
import Definitions.hex_b0.hex_98.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonneAt_6d5b8d090c035a09
import Definitions.hex_0c.hex_90.Def_ReciprocityTheory_DualLattices_ExistsPrimitiveRoot
import Definitions.hex_eb.hex_a8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCobOneOfIntegral_e8a0983066bf6169
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory WittVector Ideal TensorProduct Coalgebra
open GlobalTheory GlobalTheory.PrismModel
open GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O]
namespace GlobalTheory.PrismModel
theorem _root_.solution (ε : PreTilt O p) :
    frobenius (Sandwich.mu ε) = frobenius (xi ε) * Sandwich.mu ε := by
  have key : frobenius (Sandwich.nu ε) = Sandwich.mu ε := by
    rw [Sandwich.nu, map_sub, map_one, frobenius_eq_map_frobenius, map_teichmuller, Sandwich.root,
      frobenius_apply_frobeniusEquiv_symm]
    rfl
  conv_lhs => rw [← xi_mul_nu ε]
  rw [map_mul, key]
end GlobalTheory.PrismModel
