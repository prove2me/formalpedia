-- Prove2me | solution 2 for Formalism.L2.DIV.mem_blockTri
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:47:42.841786+00:00
-- url     : https://prove2.me/submissions/0fdfd2b0-6d9d-4dc0-8b0b-4ce4d4e17d23

import Definitions.hex_23.hex_b7.Def_Formalism_LocalToGlobal_HermitianColumns_InLocalDiscriminantKernel
import Definitions.hex_7e.hex_41.Def_Formalism_SatakeDualWeyl_DefsCS
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
variable {κ : Type} [CommRing κ] {n : ℕ}
theorem solution {b : Fin n → ℕ} {g : GL (Fin n) κ} :
    g ∈ blockTri b ↔ ∀ i j, b j < b i → (g : Matrix (Fin n) (Fin n) κ) i j = 0 := by 
  exact Iff.rfl
