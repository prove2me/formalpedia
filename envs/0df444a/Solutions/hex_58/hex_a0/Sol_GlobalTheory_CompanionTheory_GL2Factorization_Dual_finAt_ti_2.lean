-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.GL2Factorization.Dual.finAt_ti
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:04:57.099578+00:00
-- url     : https://prove2.me/submissions/b5688ed4-6605-4394-ba92-1fededf1a6d8

import Mathlib
import Definitions.hex_cd.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BndIUnits
import Definitions.hex_40.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualProductWhittakerFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md KA lc)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory.CompanionTheory.GL2Factorization
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2Factorization GlobalTheory.CompanionTheory.GL2Factorization.Dual
theorem solution {n : ℕ} (v : Pl) (g : GL (Fin n) 𝔸[ℚ]) :
    finAt v (ti g) = GL2LocalData.tinv (finAt v g) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
