-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.ColValS.ten_map
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T02:48:09.089504+00:00
-- url     : https://prove2.me/submissions/143342e5-7edc-4abd-9403-aaad86d23fa4

import Definitions.hex_63.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocInd
import Definitions.hex_69.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGen
import Definitions.hex_c4.hex_13.Def_Formalism_LocalToGlobal_GlobalTheory_CoefficientMapSurjective
import Definitions.hex_2c.hex_ed.Def_Formalism_LocalToGlobal_GlobalTheory_ColMemOfIsLocBasis
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColValS
variable {ι : Type} [Fintype ι] {n : ℕ}
theorem solution {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (f : ι → MvPolynomial (Fin n × Fin n) R) :
    Formalism.MainNotions.flipTwoThree.ten (fun τ => MvPolynomial.map φ (f τ)) = MvPolynomial.map φ (Formalism.MainNotions.flipTwoThree.ten f) := by
  simp [Formalism.MainNotions.flipTwoThree.ten, map_prod, MvPolynomial.map_rename]
