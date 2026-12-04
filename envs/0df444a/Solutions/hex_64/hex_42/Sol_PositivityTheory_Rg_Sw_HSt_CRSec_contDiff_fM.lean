-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.HSt.CRSec.contDiff_fM
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T06:33:30.21036+00:00
-- url     : https://prove2.me/submissions/164da083-8571-4932-b6cd-c7d69ad7ceaa

import Definitions.hex_98.hex_b6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_CRSecA
import Definitions.hex_e8.hex_26.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_CRSecB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open scoped ComplexOrder ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.CRSec
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.LVs.HolB
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
theorem solution (a0 : Mn n) : ContDiff ℝ ⊤ (fM a0) := by
  have cdm : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type} [Fintype ι]
      {f g : E → Matrix ι ι ℂ} {k : WithTop ℕ∞}, ContDiff ℝ k f → ContDiff ℝ k g →
      ContDiff ℝ k (fun y => f y * g y) := by
    intro E _ _ ι _ f g k hf hg
    have hf' : ∀ i j, ContDiff ℝ k (fun y => f y i j) := fun i j => contDiff_pi.1 (contDiff_pi.1 hf i) j
    have hg' : ∀ i j, ContDiff ℝ k (fun y => g y i j) := fun i j => contDiff_pi.1 (contDiff_pi.1 hg i) j
    refine contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_
    simp only [Matrix.mul_apply]
    exact ContDiff.sum fun l _ => (hf' i l).mul (hg' l j)
  have h1 : ContDiff ℝ ⊤ (fun V : Mn n => (1 : Mn n) + imaginary V) :=
    contDiff_const.add imL.contDiff
  unfold fM
  refine reL.contDiff.add (ContDiff.const_smul _ ?_)
  exact cdm (cdm (cdm contDiff_const h1) h1) contDiff_const

