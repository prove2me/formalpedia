-- Prove2me | solution 1 for MohP3.good_mul_y
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T22:16:54.284409+00:00
-- url     : https://prove2.me/submissions/88fc9c68-0b17-4b12-91ea-a095fbdb8e99

module
public import Definitions.hex_21.hex_7c.Def_MohP3_Closure
public import Definitions.hex_d7.hex_b3.Def_MohP3_Independence
public import Definitions.hex_e5.hex_3a.Def_MohP3_Kernel
public import Theorems.hex_fa.hex_a7.Thm_MohP3_iota_C
public import Theorems.hex_0e.hex_3f.Thm_MohP3_iota_X
public import Theorems.hex_53.hex_c0.Thm_MohP3_iota_ofNat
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
theorem _root_.solution {g : R} (h : Good g) : Good (y * g) := by
  obtain ⟨n, hn, p, hp⟩ := h
  refine ⟨n, hn, fun i => Polynomial.X * p i, ?_⟩
  have key : (n : R) * (y * g) - ∑ i, iota (Polynomial.X * p i) * hh i
      = y * ((n : R) * g - ∑ i, iota (p i) * hh i) := by
    simp only [map_mul, iota_X, Fin.sum_univ_eight]
    ring
  rw [key]
  exact Ideal.mul_mem_left _ _ hp
end MohP3
