-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.KWhit.pureSpan
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:45:07.753821+00:00
-- url     : https://prove2.me/submissions/7e1fd32e-6e60-45b2-9663-978752715773

import Definitions.hex_79.hex_7d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_WhitKOfSteps
import Definitions.hex_bc.hex_ad.Def_Development_WeilBound_ThetaLifts_LatticeBasics_IsCompactIntV
import Definitions.hex_1d.hex_d7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_PureGenSubFock
import Theorems.hex_25.hex_0d.Thm_PositivityTheory_SiegelWeilFormula_KWhit_T_sub
import Theorems.hex_3c.hex_f8.Thm_PositivityTheory_SiegelWeilFormula_KWhit_T_sum
import Theorems.hex_2e.hex_16.Thm_PositivityTheory_SiegelWeilFormula_KWhit_fock_le_span
import Theorems.hex_ff.hex_8e.Thm_PositivityTheory_SiegelWeilFormula_KWhit_isPureT_of
import Theorems.hex_41.hex_58.Thm_PositivityTheory_SiegelWeilFormula_KWhit_pureGen_sub_fock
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
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KWhit
open PositivityTheory.SiegelWeilFormula
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
theorem solution : PureSpan := by
  intro hT hF hP F E _ _ _ _ _ σ d R Φ hK hfock
  have hspan := fock_le_span R hfock
  obtain ⟨k, c, gs, hgs⟩ := Submodule.mem_span_set'.1 hspan
  have hmem : ∀ i, ∃ Ψ ∈ d.sch, d.T Ψ = (gs i : Mx F E d.m d.n → ℂ) ∧ IsPureT R Ψ := by
    intro i
    obtain ⟨P, φ, hφ, hg⟩ := (gs i).2
    have hfk : (gs i : Mx F E d.m d.n → ℂ) ∈ R.fock := pureGen_sub_fock R (gs i).2
    obtain ⟨Ψ, hΨ, hTΨ⟩ := (hT.1 F E σ d).2.1 _ ((hF F E σ d R).1 hfk)
    exact ⟨Ψ, hΨ, hTΨ, isPureT_of R P φ hφ Ψ (hTΨ.trans hg)⟩
  choose Ψ hΨ hTΨ hpure using hmem
  refine ⟨k, c, Ψ, fun i => ⟨hP F E σ d R (Ψ i) (hΨ i) (by rw [hTΨ i]; exact pureGen_sub_fock R (gs i).2), hpure i⟩, ?_⟩
  have hsum : ∑ i, c i • Ψ i ∈ d.sch := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hΨ i)
  have hzero : d.T (Φ - ∑ i, c i • Ψ i) = 0 := by
    rw [T_sub, T_sum]
    simp only [hTΨ]
    rw [hgs, sub_self]
  exact sub_eq_zero.1 ((hT.1 F E σ d).2.2 _ (Submodule.sub_mem _ hK.1 hsum) hzero)
