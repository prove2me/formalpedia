-- Prove2me | solution 1 for GlobalTheory.ConjReading.lab_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:23:44.575893+00:00
-- url     : https://prove2.me/submissions/f57406da-6535-4b71-a68e-7b7678baee4a

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_1d.hex_63.Def_Development_AbelianVarietyTheory_Counterexamples_TwistSurvey_ConjModelCast
import Theorems.hex_17.hex_5a.Thm_GlobalTheory_ConjReading_emb_mul
import Theorems.hex_a3.hex_cf.Thm_GlobalTheory_ConjReading_conj_not_mem
import Theorems.hex_e8.hex_8a.Thm_Formalism_BasicNotions_factEmb
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_39.hex_42.Thm_Formalism_FrobeniusOrbits_mem_Psi_iff
import Theorems.hex_c0.hex_ae.Thm_Formalism_HC_Frame_mem_Psi_iff
import Theorems.hex_ea.hex_a7.Thm_Formalism_L2_Host_HostTied_embE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ConjReading
namespace GlobalTheory.ConjReading
theorem _root_.solution {D : D7} (σ : D.what₂.LL →+* ℂ) (ρ : D.what₂.Tau) :
    ∃ τ, labE σ τ = tauE D ρ ∨ labE σ τ = (starRingEnd ℂ).comp (tauE D ρ) := by
  obtain ⟨g0, h0⟩ := (factEmb D.R D.host).1.2 (σ.comp D.embE)
  obtain ⟨g1, h1⟩ := (factEmb D.R D.host).1.2 ((starRingEnd ℂ).comp (tauE D ρ))
  have key : ∀ g (hg : g ∈ D.R.Psi), labE σ (D.eTau.symm ⟨g, hg⟩) = D.host.emb (g0 * g) := by
    intro g hg
    rw [emb_mul, h0, labE, labLL, Equiv.apply_symm_apply]; rfl
  have m1 := conj_not_mem D ρ g1 h1
  have m0 := (D.eTau ρ).2
  rw [Formalism.HC.Frame.mem_Psi_iff] at m1 m0
  by_cases hg : g0 ∈ D.R.Psi
  · refine ⟨D.eTau.symm ⟨g0⁻¹ * (D.eTau ρ).1, Subgroup.mul_mem _ (Subgroup.inv_mem _ hg) (D.eTau ρ).2⟩, Or.inl ?_⟩
    rw [key, mul_inv_cancel_left]; rfl
  · have hm : g0⁻¹ * g1 ∈ D.R.Psi := by
      rw [Formalism.HC.Frame.mem_Psi_iff] at hg ⊢
      show (g0.1.2)⁻¹ * g1.1.2 = 1
      have a0 : g0.1.2 = -1 := (Int.units_eq_one_or _).resolve_left hg
      have a1 : g1.1.2 = -1 := (Int.units_eq_one_or _).resolve_left m1
      rw [a0, a1]; decide
    refine ⟨D.eTau.symm ⟨_, hm⟩, Or.inr ?_⟩
    rw [key, mul_inv_cancel_left, h1]
end GlobalTheory.ConjReading
