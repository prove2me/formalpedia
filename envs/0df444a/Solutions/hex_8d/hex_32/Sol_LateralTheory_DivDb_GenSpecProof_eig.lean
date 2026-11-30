-- Prove2me | solution 1 for LateralTheory.DivDb.GenSpecProof.eig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:57:40.289899+00:00
-- url     : https://prove2.me/submissions/1bf39a9b-c1cf-4508-a396-730b585f8c80

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_ab.hex_d1.Def_Development_EtaleCohomology_DivisorCycles_GenSpecProof
import Theorems.hex_f9.hex_ed.Thm_LateralTheory_DivDb_GenSpecProof_card_orbit
import Theorems.hex_7f.hex_dd.Thm_LateralTheory_DivDb_GenSpecProof_prod_orbit
import Theorems.hex_b3.hex_65.Thm_LateralTheory_DivDb_GenSpecProof_filt_eq
import Theorems.hex_c5.hex_36.Thm_LateralTheory_DivDb_GenSpecProof_ypow
import Theorems.hex_e6.hex_14.Thm_LateralTheory_DivDb_GenSpecProof_split
import Theorems.hex_7a.hex_04.Thm_LateralTheory_DivDb_GenSpecProof_powv
import Theorems.hex_a3.hex_3e.Thm_LateralTheory_DivDb_GenSpecProof_root_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.GenSpecProof
open LateralTheory.DivDb Finset
variable {C : Type} [Field C] {N n : ℕ}
namespace LateralTheory.DivDb.GenSpecProof
theorem _root_.solution {p : Fin n → Mat C N} {x : Mat C N} {π : Equiv.Perm (Fin n)} (hp : Sys p)
    (hxu : IsUnit x) (hx : ∀ j, x * p j = p (π j) * x) (τ : Fin n → C) (hτ : ∀ j, τ j ≠ 0)
    (i : Fin n) (l : C) (v : Fin N → C) (hv : v ≠ 0) (hy : (x * ∑ j, τ j • p j) *ᵥ v = l • v)
    (hs : ∀ k, ¬ π.SameCycle i k → p k *ᵥ v = 0) :
    ∃ β : C, β ≠ 0 ∧ (x ^ (univ.filter (fun m => π.SameCycle i m)).card).charpoly.IsRoot β ∧
      l ^ (univ.filter (fun m => π.SameCycle i m)).card =
        (∏ k ∈ univ.filter (fun m => π.SameCycle i m), τ k) * β := by
  have hs' : ∀ k, k ∉ univ.filter (fun m => π.SameCycle i m) → p k *ᵥ v = 0 :=
    fun k hk => hs k (by simpa using hk)
  have hQ : (∏ k ∈ univ.filter (fun m => π.SameCycle i m), τ k) ≠ 0 :=
    prod_ne_zero_iff.2 fun k _ => hτ k
  have hk : ∀ k ∈ univ.filter (fun m => π.SameCycle i m),
      (x * ∑ j, τ j • p j) ^ (univ.filter (fun m => π.SameCycle i m)).card * p k =
        (∏ k ∈ univ.filter (fun m => π.SameCycle i m), τ k) •
          (x ^ (univ.filter (fun m => π.SameCycle i m)).card * p k) := by
    intro k hk
    have hik : π.SameCycle i k := by simpa using hk
    rw [ypow hp hx]
    congr 1
    rw [filt_eq π hik, card_orbit, prod_orbit]
  have key : (∏ k ∈ univ.filter (fun m => π.SameCycle i m), τ k) •
      (x ^ (univ.filter (fun m => π.SameCycle i m)).card *ᵥ v) =
        l ^ (univ.filter (fun m => π.SameCycle i m)).card • v := by
    rw [← powv _ _ _ hy, split hp _ v hs' (x ^ _),
      split hp _ v hs' ((x * ∑ j, τ j • p j) ^ _), smul_sum]
    refine sum_congr rfl fun k hk' => ?_
    rw [hk k hk', smul_mulVec]
  have hxc := hxu.pow (univ.filter (fun m => π.SameCycle i m)).card
  have hl : l ^ (univ.filter (fun m => π.SameCycle i m)).card ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at key
    have h2 := (smul_eq_zero.1 key).resolve_left hQ
    exact hv ((mulVec_injective_iff_isUnit.2 hxc) (by rw [h2, mulVec_zero]))
  refine ⟨_, div_ne_zero hl hQ, root_of _ _ v hv ?_, by field_simp⟩
  rw [div_eq_inv_mul, ← smul_smul, ← key, smul_smul, inv_mul_cancel₀ hQ, one_smul]
end LateralTheory.DivDb.GenSpecProof
