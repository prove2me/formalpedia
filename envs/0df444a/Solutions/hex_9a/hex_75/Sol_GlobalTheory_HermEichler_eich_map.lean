-- Prove2me | solution 1 for GlobalTheory.HermEichler.eich_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:07:07.088216+00:00
-- url     : https://prove2.me/submissions/b87d1452-c5d1-4023-8231-24140cc23f3e

import Mathlib
import Definitions.hex_37.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HfMulVecMulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open GlobalTheory GlobalTheory.HermEichler
variable {R : Type} [CommRing R] {c : R →+* R} {n m : ℕ} {J : Matrix (Fin n) (Fin n) R}
namespace GlobalTheory.HermEichler
theorem _root_.solution {S : Type} [CommRing S] (f : R →+* S) (c' : S →+* S) (hf' : ∀ r, f (c r) = c' (f r))
    (x : Fin n → R) (ι : Matrix (Fin n) (Fin m) R) (a : R) (v : Fin m → R) :
    (eich c J x ι a v).map f = eich c' (J.map f) (fun i => f (x i)) (ι.map f) (f a) (fun i => f (v i)) := by
  ext i j
  simp only [eich, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
    Matrix.mulVec, dotProduct, map_add, map_sub, map_mul, map_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hf']
  split_ifs <;> simp
end GlobalTheory.HermEichler
