-- Prove2me | solution 1 for GlobalTheory.WeylMinorDual.dualWeyl_eq_span_colProd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:10:37.841335+00:00
-- url     : https://prove2.me/submissions/7b095f62-5253-4920-8174-3ef78b668a27

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_04.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardWeylLatticesFockDual
import Definitions.hex_42.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualWeylEqSpanColProd
import Theorems.hex_b5.hex_80.Thm_GlobalTheory_WeylMinorDual_bidet_reorder
import Theorems.hex_69.hex_00.Thm_GlobalTheory_WeylMinorDual_shapeDeg_colLen
import Theorems.hex_f5.hex_c3.Thm_Formalism_GradedWeylDivisibility_bidetMem
import Theorems.hex_34.hex_a8.Thm_Formalism_GradedWeylDivisibility_sSBasis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.WeylMinorDual
open Formalism.GradedWeylDivisibility
namespace GlobalTheory.WeylMinorDual
theorem _root_.solution (R : Type) [CommRing R] [IsDomain R] (n : ℕ) (Y : YoungDiagram)
    (hY : Y.colLen 0 ≤ n) :
    dualWeyl R n n (fun r : Fin n => Y.rowLen r) = Submodule.span R (Set.range (colProd R n Y hY)) := by
  apply le_antisymm
  · obtain ⟨b, ⟨-, hb, -⟩, hb'⟩ := sSBasis R n n (fun r : Fin n => Y.rowLen r)
    rw [← hb]
    refine Submodule.span_mono ?_
    rintro _ ⟨m, rfl⟩
    obtain ⟨-, -, K, sz, hsz, I, hsh, hI, he⟩ := hb' m
    obtain ⟨J, hJ⟩ := bidet_reorder R n sz hsz _ (colLen_le hY) (hsh.trans (shapeDeg_colLen n Y).symm) I hI
    exact ⟨J, (he.trans hJ).symm⟩
  · rw [Submodule.span_le]
    rintro _ ⟨J, rfl⟩
    rw [← shapeDeg_colLen]
    exact bidetMem R n n _ _ _ _
end GlobalTheory.WeylMinorDual
