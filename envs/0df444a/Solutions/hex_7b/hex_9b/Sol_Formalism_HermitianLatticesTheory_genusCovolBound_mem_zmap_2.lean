-- Prove2me | solution 2 for Formalism.HermitianLatticesTheory.genusCovolBound_mem_zmap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:58:07.832728+00:00
-- url     : https://prove2.me/submissions/81f004f3-4aed-40b2-9b72-fb9b3c1c13b1

import Mathlib
import Definitions.hex_11.hex_a8.Def_Formalism_HermitianLattices_GenusCovolBound
import Definitions.hex_d3.hex_30.Def_Formalism_HermitianLattices_HermitianLatticesProofs_GenusScale
import Definitions.hex_a8.hex_1c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocDual
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_ac.hex_28.Def_Formalism_FockGram_FockGramProofs_CovolGram
import Definitions.hex_d7.hex_aa.Def_Formalism_HermitianLattices_HermitianLatticesProofs_GenusCovolBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
noncomputable section
open Formalism Formalism.HermitianLatticesTheory
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
theorem solution (N : ℕ) (ι : V →+ EuclideanSpace ℝ (Fin N))
    (M : Submodule (𝓞 K) V) (v : EuclideanSpace ℝ (Fin N)) :
    v ∈ zmap ι M ↔ ∃ x ∈ M, ι x = v := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
