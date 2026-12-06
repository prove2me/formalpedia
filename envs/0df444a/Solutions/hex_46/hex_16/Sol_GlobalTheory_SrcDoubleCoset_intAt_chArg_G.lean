-- Prove2me | solution 1 for GlobalTheory.SrcDoubleCoset.intAt_chArg_G
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:43:19.46239+00:00
-- url     : https://prove2.me/submissions/91c22a36-7aca-4b00-a483-1d96967de82c

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMoveRight
import Definitions.hex_71.hex_39.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalUnfoldingNonvanishingIffEventuallyNonzero
import Definitions.hex_09.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotMemVGsOfMemQE
import Definitions.hex_b2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevQFiniteIndexAndRoot
import Definitions.hex_5c.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnfoldedDatumNeZeroIffDoubleCoset
import Theorems.hex_2d.hex_2b.Thm_GlobalTheory_LastSteps_mem_homS_sclLat
import Theorems.hex_98.hex_b7.Thm_GlobalTheory_Proof_exists_xx1_eq_iff_inX_eN_Ufl_conditions_eN_eq_single
import Theorems.hex_b6.hex_9f.Thm_GlobalTheory_QNormal_intAt_sum
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Classical GlobalTheory.QNormal GlobalTheory.UnfoldLaw
noncomputable section
open GlobalTheory GlobalTheory.SrcDoubleCoset
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)}
theorem solution {i : ℕ} (hi : i + 2 ≤ R.m) {P : HeightOneSpectrum (𝓞 X.E)} (hP : P ∈ Pr.vGs)
    (z : HomE X.E (R.N i + cOf R i) (R.N (i + 1) + cOf R (i + 1)))
    (hz : ∀ v ∈ lamYat (Pr := Pr) (R := R) i P, z v ∈ lamYat (Pr := Pr) (R := R) (i + 1) P) :
    IntAt P ((qOf P : X.E) * Loc.chArg z) := by
  have hc : cOf R i = cOf R (i + 1) + 1 := by unfold cOf; omega
  unfold Loc.chArg
  rw [Finset.mul_sum]
  refine intAt_sum _ _ fun s hs => ?_
  have hs := Finset.mem_range.1 hs
  have l1 : R.N (i + 1) + s < R.N (i + 1) + cOf R (i + 1) := by omega
  have l2 : R.N i + s + 1 < R.N i + cOf R i := by omega
  unfold Loc.atN
  rw [dif_pos l1, Proof.exists_xx1_eq_iff_inX_eN_Ufl_conditions.eN_eq_single l2]
  have h1 := hz
  unfold lamYat at h1
  simp only [if_pos hP] at h1
  have h2 := LastSteps.mem_homS_sclLat.1 h1 ⟨_, l1⟩ ⟨_, l2⟩
  have e : LocE.scE (R.N i) (fun i => i + 1) (R.N i + s + 1) - LocE.scE (R.N (i + 1)) (fun i => i + 1) (R.N (i + 1) + s) = 1 := by
    unfold LocE.scE
    rw [if_neg (by omega), if_neg (by omega)]
    dsimp only
    omega
  rw [e, zpow_one, mul_comm] at h2
  exact h2
