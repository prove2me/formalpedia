-- Prove2me | solution 1 for CartesianWedgeSNF.thm3_tensor_kernel_gram_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:23:00.781083+00:00
-- url     : https://prove2.me/submissions/a64d0768-a127-4402-a9ae-542d5d35cdca

import Definitions.hex_34.hex_6b.Def_CartesianWedgeSNFCore_9J9VK6
import Theorems.hex_cf.hex_fa.Thm_CartesianWedgeSNF_gramProdAux_mul_identity
import Theorems.hex_4f.hex_8a.Thm_CartesianWedgeSNF_mem_dvd_listProd

open CartesianWedgeSNF

theorem solution (ns : List Nat) (hpos : ∀ x ∈ ns, x ≥ 1) :
    let N := listProd ns
    let R := 1 + sumMinusOne ns
    selfPowProd ns * gramProdAux N ns = N ^ R := by
  intro N R
  have hmem : ∀ x ∈ ns, x ≥ 1 ∧ x ∣ N := fun x hx => ⟨hpos x hx, mem_dvd_listProd ns x hx⟩
  have h1 := gramProdAux_mul_identity N ns hmem
  change selfPowProd ns * gramProdAux N ns = N * N ^ sumMinusOne ns at h1
  rw [h1]
  have hR : R = sumMinusOne ns + 1 := by omega
  rw [hR, Nat.pow_succ, Nat.mul_comm]
