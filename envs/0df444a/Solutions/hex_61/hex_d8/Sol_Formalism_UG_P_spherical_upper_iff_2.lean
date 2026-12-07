-- Prove2me | solution 2 for Formalism.UG.P.spherical_upper_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:31:00.133745+00:00
-- url     : https://prove2.me/submissions/8bf2bd76-7ac0-4d92-ab1b-f7c4e06fc500

import Definitions.hex_47.hex_92.Def_Formalism_SatakeDualWeyl_StatementE
import Definitions.hex_1c.hex_f5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SphericalA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.UG
open Formalism Formalism.UG Formalism.UG.P
variable {L : Type} [Field L] {n : ℕ}
theorem solution (b : GL (Fin n) L) :
    (∀ i j : Fin n, j < i → (b : Matrix (Fin n) (Fin n) L) i j = 0) ↔
      (b : Matrix (Fin n) (Fin n) L).BlockTriangular id := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
