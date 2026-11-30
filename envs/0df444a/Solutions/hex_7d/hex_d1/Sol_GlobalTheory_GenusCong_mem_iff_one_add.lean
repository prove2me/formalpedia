-- Prove2me | solution 1 for GlobalTheory.GenusCong.mem_iff_one_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:24:01.069974+00:00
-- url     : https://prove2.me/submissions/1924222e-eaa7-4cb5-a554-947fcc8a4fe6

import Mathlib
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Definitions.hex_f1.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitaryClassRepTrivialAtCm
import Definitions.hex_b5.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_ClassSet
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_ab.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EpsMemLatSIff
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_6b.hex_12.Thm_GlobalTheory_NormSum_RepAt_mat_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.UG Formalism.UG.P
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.GenusCong
open GlobalTheory.NormSum.RepAt
namespace GlobalTheory.GenusCong
theorem _root_.solution {R : Type} [CommRing R] (O : Subring R) {n : ℕ} (L : Submodule O (Fin n → R))
    (m : R) (hmO : m ∈ O)
    (hm : ∀ Y ∈ matIn O n, ∀ u ∈ L, m • (Y *ᵥ u) ∈ L)
    (a : O) (ha : ∀ x : O, IsUnit (1 + a * x))
    (X : Matrix (Fin n) (Fin n) R) (hX : X ∈ matIn O n) (w : Fin n → R) :
    w ∈ L ↔ (1 + (a : R) • m • X) *ᵥ w ∈ L := by
  have haX : (a : R) • X ∈ matIn O n := fun i j => mul_mem a.2 (hX i j)
  constructor
  · intro hw
    rw [Matrix.add_mulVec, Matrix.one_mulVec, smul_comm, Matrix.smul_mulVec]
    exact add_mem hw (hm _ haX _ hw)
  · intro hz
    obtain ⟨W, hW, e⟩ := mat_inv O a ha (m • X) (fun i j => mul_mem hmO (hX i j))
    have e' := mul_eq_one_comm.1 e
    have eW : W = 1 - m • ((a : R) • X * W) := by
      rw [← e, add_mul, one_mul, smul_comm, Matrix.smul_mul, add_sub_cancel_right]
    have h1 : w = W *ᵥ ((1 + (a : R) • m • X) *ᵥ w) := by
      rw [Matrix.mulVec_mulVec, e', Matrix.one_mulVec]
    generalize (1 + (a : R) • m • X) *ᵥ w = z at hz h1
    rw [h1, eW, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    exact sub_mem hz (hm _ (mul_mem haX hW) _ hz)
end GlobalTheory.GenusCong
