-- Prove2me | solution 1 for GlobalTheory.NL.FullLevel.exists_det_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:42:35.382505+00:00
-- url     : https://prove2.me/submissions/743ad090-080e-47c9-9ee4-402fc6f335ef

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_ab.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankDcrisLetterDeRhamComponentEqDim
import Definitions.hex_e9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_7a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowerSeriesEvaluation
import Definitions.hex_6a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachImageDeRhamPlusComponentLevelStatement
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionsSpanFullLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.FullLevel
namespace GlobalTheory.NL.FullLevel
theorem _root_.solution {R ι : Type} [CommRing R] [Nontrivial R] {r : ℕ} (g : ι → Fin r → R)
    (hg : Submodule.span R (Set.range g) = ⊤) : ∃ x : Fin r → ι, (Matrix.of fun j => g (x j)).det ≠ 0 := by
  by_contra h
  push Not at h
  have h1 : (Matrix.detRowAlternating (n := Fin r) (R := R)).toMultilinearMap = 0 :=
    MultilinearMap.ext_of_span_eq_top (g := fun _ => g) (fun _ => hg) fun x => h x
  have h2 := congrArg (fun f => f (1 : Matrix (Fin r) (Fin r) R)) h1
  exact one_ne_zero ((Matrix.det_one (n := Fin r) (R := R)).symm.trans h2)
end GlobalTheory.NL.FullLevel
