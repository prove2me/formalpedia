-- Prove2me | solution 2 for Formalism.IrreducibleCountingLemmas.Z.BN.cp_asModule
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:19:22.541729+00:00
-- url     : https://prove2.me/submissions/2b4c90a1-ae03-4153-905a-53729fb3fb2f

import Definitions.hex_f2.hex_35.Def_Formalism_PadicSubsetSums_StableGradedCounts_ZBrauerNesbittAlg
import Definitions.hex_53.hex_fb.Def_Lemmata_ScalarExtension_Scal
import Definitions.hex_ae.hex_e9.Def_Formalism_PadicSubsetSums_StableGradedCounts_ZBrauerNesbitt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open Formalism Formalism.IrreducibleCountingLemmas Formalism.IrreducibleCountingLemmas.Z Formalism.IrreducibleCountingLemmas.Z.BN
open TensorProduct
variable {k G V W : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
theorem solution [FiniteDimensional k V] (ρ : Representation k G V) (x : MonoidAlgebra k G) :
    cp k ρ.asModule x = (ρ.asAlgebraHom x).charpoly := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
