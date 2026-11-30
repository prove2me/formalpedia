-- Prove2me | solution 1 for MohP3.f4_notMem_Psurf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T22:33:18.978734+00:00
-- url     : https://prove2.me/submissions/63a694f7-0051-4bb9-b178-7eb9e99a50e2

module
public import Definitions.hex_3f.hex_86.Def_MohP3_Global
public import Definitions.hex_a8.hex_f0.Def_MohP3_Ara
public import Definitions.hex_e7.hex_9f.Def_MohP3_Height
public import Theorems.hex_a4.hex_37.Thm_MohP3_sigma_x
public import Theorems.hex_7e.hex_c3.Thm_MohP3_sigma_y
public import Theorems.hex_b5.hex_28.Thm_MohP3_sigma_z
public import Theorems.hex_fb.hex_95.Thm_MohP3_mem_Psurf_iff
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


attribute [local simp] MohP3.sigma_x
attribute [local simp] MohP3.sigma_y
attribute [local simp] MohP3.sigma_z

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MvPolynomial
open MohP3
namespace MohP3
theorem _root_.solution : f4 ∉ Psurf := by
  intro h
  rw [mem_Psurf_iff] at h
  have h2 : (MvPolynomial.eval ![(1 : ℚ), 1]) (sigma f4) = 0 := by rw [h, map_zero]
  rw [f4] at h2
  simp only [map_sub, map_add, map_mul, map_pow, sigma_x, sigma_y, sigma_z, map_ofNat,
    eval_X] at h2
  norm_num at h2
end MohP3
