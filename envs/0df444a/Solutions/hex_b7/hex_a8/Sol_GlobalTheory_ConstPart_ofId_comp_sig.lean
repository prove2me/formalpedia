-- Prove2me | solution 1 for GlobalTheory.ConstPart.ofId_comp_sig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:46:17.800044+00:00
-- url     : https://prove2.me/submissions/72d2fe20-142f-476a-a649-c681aaa641b4

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_cb.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAlgebraResiduePointIdempotentsOverOCStatement
import Definitions.hex_03.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupResidueFieldTateLevelSectionStatement
import Definitions.hex_17.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentConstPart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Opposite Matrix GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv
open GlobalTheory GlobalTheory.ConstPart
open Classical
variable {O : Type} [CommRing O] [IsLocalRing O]
variable {p : ℕ} [Fact p.Prime] [IsDomain O] (G : PDivGroup p O)
  (s : G.TateOver (IsLocalRing.ResidueField O) →ₗ[ℤ_[p]] G.Tate)
  (hpt : ∀ (n : ℕ) (c : G.A n →ₐ[O] IsLocalRing.ResidueField O),
    ∃ t : G.TateOver (IsLocalRing.ResidueField O), t.pt n = c)
variable {G s hpt}
variable (hs : ∀ t, G.tatePush (Algebra.ofId O (IsLocalRing.ResidueField O)) (s t) = t)
  (hw : ∀ (n : ℕ) (t t' : G.TateOver (IsLocalRing.ResidueField O)),
    t.pt n = t'.pt n → (s t).pt n = (s t').pt n)
include hs hw
namespace GlobalTheory.ConstPart
theorem _root_.solution (n : ℕ) (c : G.A n →ₐ[O] IsLocalRing.ResidueField O) :
    (Algebra.ofId O (IsLocalRing.ResidueField O)).comp (sig G s hpt n c) = c := by
  obtain ⟨t, rfl⟩ := hpt n c
  rw [sig_eq hw]
  exact congrArg (fun y => TateOver.pt y n) (hs t)
end GlobalTheory.ConstPart
