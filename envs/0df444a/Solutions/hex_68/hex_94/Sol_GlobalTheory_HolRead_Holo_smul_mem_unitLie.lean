-- Prove2me | solution 1 for GlobalTheory.HolRead.Holo.smul_mem_unitLie
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-04T03:11:26.446013+00:00
-- url     : https://prove2.me/submissions/0f338644-488a-43e3-ac84-0e18344530e0

import Mathlib
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_69.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramSchmidtFlagDomainOrthonormalFramesStatement
import Definitions.hex_47.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOnFramesOfKilledNilpotentDerivativ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.HolRead Filter
open scoped Topology Classical
open GlobalTheory GlobalTheory.HolRead GlobalTheory.HolRead.Holo
variable {E : Type} [Field E] {Ψ : Finset (E →+* ℂ)} {r : ℕ}
theorem solution [NumberField E] [IsCMField E] (X : Data E r) (t : ℝ) {Z : Frame X.Ψ r} (hZ : Z ∈ unitLie X) :
    t • Z ∈ unitLie X := by
  intro τ
  have h := hZ τ
  have hm : mat (t • Z) τ = (t : ℂ) • mat Z τ := by ext a b; simp [mat, Complex.real_smul]
  rw [hm, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul]
  simp only [Complex.star_def, Complex.conj_ofReal]
  rw [← smul_add, h, smul_zero]
