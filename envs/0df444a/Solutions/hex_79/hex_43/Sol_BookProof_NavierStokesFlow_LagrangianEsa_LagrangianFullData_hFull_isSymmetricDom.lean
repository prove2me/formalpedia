-- Prove2me | solution 1 for BookProof.NavierStokesFlow.LagrangianEsa.LagrangianFullData.hFull_isSymmetricDom
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T08:19:51.154653+00:00
-- url     : https://prove2.me/submissions/bb7d8258-0cab-4747-9fa9-52e478bf8098

-- Generated from ChapterNavierStokesLagrangianEsa.lean — solution of BookProof.NavierStokesFlow.LagrangianEsa.LagrangianFullData.hFull_isSymmetricDom
import Mathlib
import Definitions.hex_0b.hex_ab.Def_ChapterNavierStokesLagrangianEsa
import Theorems.hex_71.hex_0a.Thm_BookProof_NavierStokesFlow_LagrangianEsa_LagrangianFullData_kinetic_isSymmetricDom
import Theorems.hex_a1.hex_19.Thm_BookProof_NavierStokesFlow_LagrangianEsa_LagrangianFullData_viscous_isSymmetricDom
import Theorems.hex_d9.hex_f5.Thm_BookProof_NavierStokesFlow_LagrangianEsa_LagrangianFullData_drift_isSymmetricDom
import Theorems.hex_95.hex_87.Thm_BookProof_NavierStokesFlow_FullEsa_IsSymmetricDom_add
import Definitions.hex_b1.hex_5d.Def_ChapterF7
import Definitions.hex_dd.hex_bd.Def_ChapterNavierStokesFlow
import Definitions.hex_dd.hex_cc.Def_ChapterNavierStokesFullEsa
import Definitions.hex_9d.hex_97.Def_ChapterSirkFinitePrecision
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.LagrangianEsa.LagrangianFullData





open FullEsa
open BookProof.ChapterF7
open BookProof.NavierStokesFlow.FullEsa.NSFullData
open BookProof.SirkFinitePrecision
open BookProof.SirkFinitePrecision.CertInterval
open BookProof.NavierStokesFlow.LagrangianEsa

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable (L : LagrangianFullData F)

set_option maxHeartbeats 1000000 in

theorem solution : IsSymmetricDom L.hFull :=
  ((L.kinetic_isSymmetricDom.add L.viscous_isSymmetricDom).add
      L.drift_isSymmetricDom).add L.constraint_symm

/-! ### Positivity of the second-order part -/
