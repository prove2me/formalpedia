-- Prove2me | solution 1 for GlobalTheory.FactorCertificate.ringHom_eqn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:54:08.229263+00:00
-- url     : https://prove2.me/submissions/33933c08-7bfb-4b1a-a0bf-5e30c9ea6b13

import Mathlib
import Definitions.hex_fc.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MonicFactorCoeffNatDegreeLe
import Definitions.hex_b4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSubringNoMonicFactorisationSpecialisation
import Theorems.hex_ae.hex_94.Thm_GlobalTheory_FactorCertificate_map_monicOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.FactorCertificate
namespace GlobalTheory.FactorCertificate
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] (Ψ : R[X][X]) (a b m : ℕ)
    (g : MvPolynomial (Unk a b m) R →+* S) (p : ℕ × ℕ) :
    g (eqn Ψ a b m p) =
      ((monicOf (fun x => g (MvPolynomial.X (Sum.inl x))) *
        monicOf (fun x => g (MvPolynomial.X (Sum.inr x))) -
        Ψ.map (mapRingHom (g.comp MvPolynomial.C))).coeff p.1).coeff p.2 := by
  rw [eqn, ← coeff_map g, ← coe_mapRingHom, ← coeff_map (mapRingHom g), Polynomial.map_sub,
    Polynomial.map_mul, map_monicOf, map_monicOf, Polynomial.map_map, mapRingHom_comp]
end GlobalTheory.FactorCertificate
