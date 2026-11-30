-- Prove2me | solution 1 for MohP3.good_mul_x
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T22:18:30.965057+00:00
-- url     : https://prove2.me/submissions/0fdad98b-d3ca-4e40-a58d-24f22924f2dd

module
public import Definitions.hex_21.hex_7c.Def_MohP3_Closure
public import Definitions.hex_d7.hex_b3.Def_MohP3_Independence
public import Definitions.hex_e5.hex_3a.Def_MohP3_Kernel
public import Theorems.hex_fa.hex_a7.Thm_MohP3_iota_C
public import Theorems.hex_0e.hex_3f.Thm_MohP3_iota_X
public import Theorems.hex_53.hex_c0.Thm_MohP3_iota_ofNat
public import Theorems.hex_84.hex_7b.Thm_MohP3_key_x
public import Theorems.hex_16.hex_a8.Thm_MohP3_rho_C
public import Theorems.hex_d6.hex_c4.Thm_MohP3_rho_x
public import Theorems.hex_32.hex_0d.Thm_MohP3_rho_y
public import Theorems.hex_23.hex_3e.Thm_MohP3_rho_z
attribute [local simp] MohP3.iota_C
attribute [local simp] MohP3.iota_X
attribute [local simp] MohP3.iota_ofNat
attribute [local simp] MohP3.rho_C
attribute [local simp] MohP3.rho_x
attribute [local simp] MohP3.rho_y
attribute [local simp] MohP3.rho_z



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MvPolynomial
open MohP3
namespace MohP3
theorem _root_.solution {g : R} (h : Good g) : Good (x * g) := by
  obtain ⟨n, hn, p, hp⟩ := h
  refine ⟨18*n, by simpa using hn, fun j => ∑ i, p i * QX i j, ?_⟩
  have key : ((18*n : ℕ) : R) * (x * g) - ∑ j, iota (∑ i, p i * QX i j) * hh j
      = (18 : R) * x * ((n : R) * g - ∑ i, iota (p i) * hh i)
        + ∑ i, iota (p i) * ((18 : R) * (x * hh i) - ∑ j, iota (QX i j) * hh j) := by
    push_cast
    simp only [Fin.sum_univ_eight, map_add, map_mul]
    ring
  rw [key]
  exact P.add_mem (Ideal.mul_mem_left _ _ hp)
    (Ideal.sum_mem _ (fun i _ => Ideal.mul_mem_left _ _ (key_x i)))
end MohP3
