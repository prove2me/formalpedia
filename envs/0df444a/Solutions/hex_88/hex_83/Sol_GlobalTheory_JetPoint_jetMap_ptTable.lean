-- Prove2me | solution 1 for GlobalTheory.JetPoint.jetMap_ptTable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:39:59.874315+00:00
-- url     : https://prove2.me/submissions/c47f3fc3-1d98-48a6-aebf-0791258fb547

import Mathlib
import Definitions.hex_d1.hex_da.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SubstitutionAdjoint
import Definitions.hex_0a.hex_61.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RenameMemDualWeyl
import Definitions.hex_46.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SubDSharpInDeg
import Definitions.hex_7a.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsDenOfValLeOne
import Definitions.hex_7e.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValDetLe
import Definitions.hex_7c.hex_47.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemExtLatOfMemLocP
import Definitions.hex_7d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsMulOfApprox
import Theorems.hex_c9.hex_ed.Thm_GlobalTheory_JetPoint_jetMap_eq_sum
import Theorems.hex_48.hex_08.Thm_GlobalTheory_JetPoint_sum_ptTable
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bst.map_id



set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.SubstitutionAdjoint
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.JetPoint
variable {K L : Type} [Field K] [Field L] {ι : Type} [Fintype ι] {a b : ℕ}
namespace GlobalTheory.JetPoint
theorem _root_.solution (hab : a ≤ b) (ap : ι → Matrix (Fin a) (Fin b) K) (n : ι → ℕ) (P : Pol K ι a) :
    jetMap (ptTable ap) n P = substAdj hab ap (sharp n P) := by
  rw [jetMap_eq_sum]
  have h := sum_ptTable hab (RingHom.id K) ap (sharp n P)
  rwa [map_id] at h
end GlobalTheory.JetPoint
