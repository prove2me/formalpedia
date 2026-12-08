-- Prove2me | solution 2 for BookProof.NavierStokesFlow.LagrangianEsa.LagrangianFullData.hFull_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:31:59.243167+00:00
-- url     : https://prove2.me/submissions/93bbd8e2-3b09-4419-8e04-414f392c1489

-- Generated from ChapterNavierStokesLagrangianEsa.lean — theorem BookProof.NavierStokesFlow.LagrangianEsa.LagrangianFullData.hFull_decomposition
import Mathlib
import Definitions.hex_0b.hex_ab.Def_ChapterNavierStokesLagrangianEsa
import Definitions.hex_b1.hex_5d.Def_ChapterF7
import Definitions.hex_dd.hex_bd.Def_ChapterNavierStokesFlow
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
open BookProof.ChapterF7
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.LagrangianEsa




open FullEsa

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable (L : LagrangianFullData F)
theorem solution :
    L.hFull = L.kinetic + L.viscous + L.drift + L.constraintOp := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
