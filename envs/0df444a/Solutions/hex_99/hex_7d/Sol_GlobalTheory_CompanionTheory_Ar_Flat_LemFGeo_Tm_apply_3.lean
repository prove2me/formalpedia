-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.Ar.Flat.LemFGeo.Tm_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:47:25.335557+00:00
-- url     : https://prove2.me/submissions/bfcef72c-ed5e-4680-9767-326a9e52bd47

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_40.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_QQuasiCompact
import Definitions.hex_f3.hex_32.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalHermitianActionPairingStatement
import Definitions.hex_74.hex_61.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_KernelRankBoundNormValuationStatement
import Definitions.hex_34.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeKernelRankBoundNormStatement
import Definitions.hex_a7.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperMultiplicationKernelStatement
import Definitions.hex_6e.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFiniteKernelNonzeroStatement
import Definitions.hex_72.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFormalGermLocalStatement
import Definitions.hex_35.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientOfPowerFnsStatement
import Definitions.hex_c5.hex_31.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperHasPowerFnsStatement
import Definitions.hex_ea.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientLatticeStatement
import Definitions.hex_28.hex_90.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientBilinearStatement
import Definitions.hex_9e.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightCharFreeGeometric
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.LemFGeo
variable {k : Type} [Field k]
theorem solution {d : ℕ} (ρ ρb A : Matrix (Fin d) (Fin d) k) (y : (Fin d → k) × (Fin d → k)) :
    Tm ρ ρb A y = (ρ.mulVec y.1, ρb.transpose.mulVec y.2 - A.transpose.mulVec y.1) := by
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
  | (try unfold mulVec; try unfold transpose.mulVec; try unfold A.transpose.mulVec; first | rfl | simp_all | ring | omega | grind | aesop)
