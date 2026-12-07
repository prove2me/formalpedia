-- Prove2me | solution 2 for BookProof.NsBrstDerivativeGauge.glin_bos_apply_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:21:46.812483+00:00
-- url     : https://prove2.me/submissions/ee446a35-c3c9-4226-95c6-8b6620d41731

-- Generated from ChapterNsBrstDerivativeGauge.lean — theorem BookProof.NsBrstDerivativeGauge.glin_bos_apply_tmul
import Definitions.hex_b9.hex_e9.Def_ChapterBRSTNilpotent
import Definitions.hex_16.hex_12.Def_ChapterQuantumGravityBrstCharge
import Definitions.hex_24.hex_8a.Def_ChapterNavierStokesGaugeY2
import Mathlib
import Definitions.hex_52.hex_97.Def_ChapterNsBrstDerivativeGauge
import Definitions.hex_22.hex_86.Def_ChapterNavierStokesGaugeY
open BookProof.NavierStokesGaugeY
open BookProof.NsBrstDerivativeGauge



open MvPolynomial BookProof.BRSTNilpotent BookProof.QuantumGravityBrstCharge
open BookProof.NavierStokesGaugeY BookProof.NavierStokesGaugeY2

noncomputable section
theorem solution (G : Fin 3 → Module.End ℂ NSAlg) (p : NSAlg) (w : nsGhostSpace) :
    glin (fun j => nsBos (G j)) nsChi (p ⊗ₜ[ℂ] w)
      = ∑ j : Fin 3, G j p ⊗ₜ[ℂ] nsGhostCre j w := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
