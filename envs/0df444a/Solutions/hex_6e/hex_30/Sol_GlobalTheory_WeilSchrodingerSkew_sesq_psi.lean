-- Prove2me | solution 1 for GlobalTheory.WeilSchrodingerSkew.sesq_psi
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:15:27.37548+00:00
-- url     : https://prove2.me/submissions/c8530fb8-00e3-4c6d-ba12-7f225d8c040d

import Mathlib
import Definitions.hex_f2.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramHspOf
import Definitions.hex_83.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSelfDualLatticeSpaceFormHermitianNondeg
import Definitions.hex_3b.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLatA
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_27.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumLemmas
import Definitions.hex_d6.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianNegTraceZeroInvHermitianUnimodular
import Theorems.hex_ea.hex_16.Thm_GlobalTheory_WeilSchrodingerHerm_sesq_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.WeilSchrodingerSkew
open ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA
variable (D : D7) {k : ℕ}
theorem solution (G M : Matrix (Fin k) (Fin k) D.host.E) (a b : Fin k → D.host.E) :
    GlobalTheory.WeilSchrodinger.sesq D G (M *ᵥ star b) (M *ᵥ star a) = b ⬝ᵥ ((Mᴴ * G * M) *ᵥ star a) := by
  rw [GlobalTheory.WeilSchrodingerHerm.sesq_apply, Matrix.star_mulVec, star_star, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]
  exact (Matrix.dotProduct_mulVec _ _ _).symm
