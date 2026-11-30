-- Prove2me | solution 1 for GlobalTheory.Doubling.nonarchimedeanGroup_GFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:25:40.170189+00:00
-- url     : https://prove2.me/submissions/99a31b02-9eb6-4aff-9321-284f15912964

import Mathlib
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_8a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonarchimedeanGroupOfIsCompactIsOpen
import Theorems.hex_0e.hex_af.Thm_GlobalTheory_Doubling_nonarchimedeanGroup_of_isCompact_isOpen
import Theorems.hex_7e.hex_2c.Thm_GlobalTheory_Doubling_totallyDisconnectedSpace_GFin
import Theorems.hex_46.hex_40.Thm_GlobalTheory_AdelicU_isCompact_levelOffFin
import Theorems.hex_14.hex_d7.Thm_GlobalTheory_AdelicU_isOpen_levelOffFin_empty


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Doubling
open scoped TensorProduct NNReal Topology
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
variable {m : ℕ} (J : Matrix (Fin m) (Fin m) E)
namespace GlobalTheory.Doubling
theorem _root_.solution : NonarchimedeanGroup (GFin σ J) :=
  haveI := totallyDisconnectedSpace_GFin σ J
  haveI := isLattice_stdLattice (E := E) (n := m)
  nonarchimedeanGroup_of_isCompact_isOpen (isCompact_levelOffFin σ J (stdLattice E m) ∅)
    (isOpen_levelOffFin_empty σ J (stdLattice E m))
end GlobalTheory.Doubling
