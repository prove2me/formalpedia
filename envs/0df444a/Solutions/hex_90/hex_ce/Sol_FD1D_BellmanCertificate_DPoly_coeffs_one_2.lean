-- Prove2me | solution 2 for FD1D.BellmanCertificate.DPoly.coeffs_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:23:37.685558+00:00
-- url     : https://prove2.me/submissions/d33f6e4e-ddeb-4141-9b16-7a652d8e8c9d

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
open FD1D.BellmanCertificate.DPoly
theorem solution [One R] :
    (1 : DPoly R).coeffs = [1] := by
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
