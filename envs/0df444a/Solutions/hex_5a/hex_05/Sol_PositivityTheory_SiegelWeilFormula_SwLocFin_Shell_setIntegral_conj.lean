-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.SwLocFin.Shell.setIntegral_conj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:32:14.11039+00:00
-- url     : https://prove2.me/submissions/b07c3ac7-61b5-459b-92f6-50e3fc5c6eb5

import Definitions.hex_51.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_MeasurePreservingOfAddEquiv
import Definitions.hex_db.hex_51.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellInv
import Definitions.hex_a7.hex_ee.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellNu
import Definitions.hex_b4.hex_28.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_SetIntegralCharEqZero
import Theorems.hex_15.hex_ef.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_Shell_continuous_conjE
import Theorems.hex_f4.hex_71.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_Shell_continuous_conjE_symm
import Theorems.hex_d5.hex_35.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_Shell_isCompact_ballH
import Theorems.hex_7c.hex_56.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_Shell_isOpen_ballH
import Theorems.hex_13.hex_cd.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_Shell_setIntegral_comp_eq
import Theorems.hex_eb.hex_cb.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_measurePreserving_of_addEquiv
import Theorems.hex_e4.hex_9b.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_nM_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.SwLocFin
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open scoped TensorProduct Matrix
open PositivityTheory.SiegelWeilFormula.SwLocFin.Shell
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {v : HeightOneSpectrum (𝓞 F)} {σ : E →ₐ[F] E}
theorem solution (hcm : IsCMExt F E σ) {n : ℕ} (νv : Measure (HermR (Fv F v) σ n)) [νv.IsAddHaarMeasure]
    (x x' : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) (h1 : (1 + x) * (1 + x') = 1) (h2 : (1 + x') * (1 + x) = 1)
    (hpres : ∀ b : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E), nM v (conjM σ (1 + x) b) = nM v b)
    (P : ℝ → Prop) (hSm : MeasurableSet {b : HermR (Fv F v) σ n | P (nM v b.1)}) (f : HermR (Fv F v) σ n → ℂ) :
    ∫ b in {b : HermR (Fv F v) σ n | P (nM v b.1)}, f (conjE hcm (1 + x) (1 + x') h1 h2 b) ∂νv =
      ∫ b in {b : HermR (Fv F v) σ n | P (nM v b.1)}, f b ∂νv := by
  set e := conjE hcm (1 + x) (1 + x') h1 h2
  have hc := continuous_conjE hcm (1 + x) (1 + x') h1 h2
  have hc' := continuous_conjE_symm hcm (1 + x) (1 + x') h1 h2
  let eh : HermR (Fv F v) σ n ≃ₜ HermR (Fv F v) σ n :=
    { toEquiv := e.toEquiv, continuous_toFun := hc, continuous_invFun := hc' }
  have hn : ∀ b : HermR (Fv F v) σ n, nM v (e b).1 = nM v b.1 := fun b => hpres b.1
  have hB : e ⁻¹' {b : HermR (Fv F v) σ n | nM v b.1 ≤ 1} = {b | nM v b.1 ≤ 1} := by
    ext b; simp only [Set.mem_preimage, Set.mem_setOf_eq]; rw [hn]
  have hmp : MeasurePreserving e νv νv := measurePreserving_of_addEquiv νv e hc hc' _ (isCompact_ballH n 1)
    (by rw [(isOpen_ballH n one_pos).interior_eq]; exact ⟨0, (le_of_eq nM_zero).trans zero_le_one⟩) hB
  have hS : e ⁻¹' {b : HermR (Fv F v) σ n | P (nM v b.1)} = {b | P (nM v b.1)} := by
    ext b; simp only [Set.mem_preimage, Set.mem_setOf_eq]; rw [hn]
  exact setIntegral_comp_eq νv eh.toMeasurableEquiv hmp _ hSm hS f
