-- Prove2me | solution 3 for GlobalTheory.LeviDesc.CptLevi.jHom_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:38:44.382705+00:00
-- url     : https://prove2.me/submissions/e31f696b-9c59-4f4e-9799-a92985f041e7

import Mathlib
import Definitions.hex_66.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParP
import Definitions.hex_6f.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitalIntegralEqClosedSubgroupConjAverage
import Definitions.hex_0e.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerBlockLeParabolic
import Definitions.hex_97.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompactPartParabolicCentralizerIffBlockDiagon
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.LeviDesc GlobalTheory.LeviDesc.CptLevi
open Topology
variable {R : Type} [CommRing R] {n a b : ℕ} (h : a + b = n)
theorem solution (t : GL (Fin a) R × GL (Fin b) R) : (jHom h t).val = dHom h (t.1.val, t.2.val) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold jHom; try unfold val; try unfold dHom; first | rfl | simp_all | ring | omega | grind | aesop)
