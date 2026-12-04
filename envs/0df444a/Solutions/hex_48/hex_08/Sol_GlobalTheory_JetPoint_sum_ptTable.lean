-- Prove2me | solution 1 for GlobalTheory.JetPoint.sum_ptTable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:13:01.977225+00:00
-- url     : https://prove2.me/submissions/1d68fa4f-e180-4ac4-9a8e-575ff095d7b0

import Mathlib
import Definitions.hex_d1.hex_da.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SubstitutionAdjoint
import Definitions.hex_0a.hex_61.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RenameMemDualWeyl
import Definitions.hex_46.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SubDSharpInDeg
import Definitions.hex_7a.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsDenOfValLeOne
import Definitions.hex_7e.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValDetLe
import Definitions.hex_7c.hex_47.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemExtLatOfMemLocP
import Definitions.hex_7d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsMulOfApprox
import Theorems.hex_ed.hex_7f.Thm_GlobalTheory_JetPoint_ptEval_monomial
import Theorems.hex_67.hex_38.Thm_GlobalTheory_JetPoint_ptEval_subD

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.SubstitutionAdjoint
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.JetPoint
variable {K L : Type} [Field K] [Field L] {ι : Type} [Fintype ι] {a b : ℕ}
namespace GlobalTheory.JetPoint
theorem _root_.solution (hab : a ≤ b) (σ : K →+* L) (ap : ι → Matrix (Fin a) (Fin b) L) (P : Pol K ι a) :
    ∑ μ ∈ (subD K ι a b P).support, ptTable ap (expR μ) • monomial (expL μ) (σ ((subD K ι a b P).coeff μ)) =
      substAdj hab ap (map σ P) := by
  rw [← ptEval_subD]
  conv_rhs => rw [(subD K ι a b P).as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun μ _ => (ptEval_monomial σ ap μ _).symm
end GlobalTheory.JetPoint
