-- Prove2me | solution 2 for FD1D.BellmanCertificate.DPoly.evalCoeffs_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:24:40.698735+00:00
-- url     : https://prove2.me/submissions/2ffd8b41-eae9-416d-b3d0-e3d124623bc5

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
open FD1D.BellmanCertificate.DPoly
theorem solution [Zero S] [Add S] [Mul S]
    (f : R → S) (x : S) :
    evalCoeffs f x [] = 0 := by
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
  | (try unfold evalCoeffs; first | rfl | simp_all | ring | omega | grind | aesop)
