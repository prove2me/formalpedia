-- Prove2me | solution 2 for NagataFactoriality.polynomial_content_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:49:07.593764+00:00
-- url     : https://prove2.me/submissions/4539e48b-48cf-497b-b97c-a816ec861bab

import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Definitions.hex_eb.hex_58.Def_NagataFactoriality_Applications_Gauss
set_option autoImplicit false
open NagataFactoriality
open Polynomial
theorem solution {R : Type*} [CommRing R] [IsDomain R] [StrongNormalizedGCDMonoid R]
    (p q : R[X]) : (p * q).content = p.content * q.content := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
