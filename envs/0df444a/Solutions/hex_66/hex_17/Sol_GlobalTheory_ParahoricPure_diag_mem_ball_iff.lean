-- Prove2me | solution 1 for GlobalTheory.ParahoricPure.diag_mem_ball_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:27:22.68164+00:00
-- url     : https://prove2.me/submissions/0ec15a8d-fb95-45b9-b799-d7ef3d7a98f3

import Mathlib
import Definitions.hex_41.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasShape
import Definitions.hex_39.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParahoricSchwartzVanishOffTranslates
import Definitions.hex_15.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinsumCharDetFixHyperplaneEqZero
import Definitions.hex_3e.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParahoricSchwartzMemSpanDatumTranslates
import Theorems.hex_f4.hex_6e.Thm_GlobalTheory_ParahoricPure_map_diag
import Theorems.hex_ce.hex_8d.Thm_GlobalTheory_ParahoricPure_mem_ball_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
open GlobalTheory.DownLift.SplitCoef
open GlobalTheory GlobalTheory.ParahoricPure
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K] {r t : ℕ}
theorem solution {ϖ : O} (hϖ : Irreducible ϖ) (L : Matrix (Fin r) (Fin r) O)
    (w : Matrix (Fin r ⊕ Fin t) (Fin r) O) :
    (∃ z : Matrix (Fin r ⊕ Fin t) (Fin r) O,
      (Matrix.fromBlocks L 0 0 (1 : Matrix (Fin t) (Fin t) O)).map (algebraMap O K) * w.map (algebraMap O K) =
      (Matrix.fromRows (1 : Matrix (Fin r) (Fin r) O) (0 : Matrix (Fin t) (Fin r) O) + ϖ • z).map (algebraMap O K)) ↔
    (L.map (IsLocalRing.residue O) * (w.map (IsLocalRing.residue O)).toRows₁ = 1 ∧
      (w.map (IsLocalRing.residue O)).toRows₂ = 0) := by
  rw [← Matrix.map_mul, mem_ball_iff hϖ, Matrix.map_mul, map_diag]
  conv_lhs => rw [← Matrix.fromRows_toRows (w.map (IsLocalRing.residue O)), Matrix.fromBlocks_mul_fromRows]
  rw [Matrix.fromRows_ext_iff]
  simp
