-- Prove2me | solution 2 for FD1D.BellmanCertificate.DPoly.coeffs_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:23:37.673455+00:00
-- url     : https://prove2.me/submissions/90edffc2-ff16-4cf6-a59e-9f7533598927

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
open FD1D.BellmanCertificate.DPoly
theorem solution [Zero R] :
    (0 : DPoly R).coeffs = [] := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold DPoly; try unfold coeffs; first | rfl | simp_all | ring | omega | grind | aesop)
