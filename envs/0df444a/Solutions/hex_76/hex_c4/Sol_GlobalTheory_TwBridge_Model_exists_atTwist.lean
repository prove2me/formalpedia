-- Prove2me | solution 1 for GlobalTheory.TwBridge.Model.exists_atTwist
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:58:11.946245+00:00
-- url     : https://prove2.me/submissions/0f4adc74-36bd-4353-bc79-075cde93f77a

import Mathlib
import Definitions.hex_3b.hex_86.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EntryAgree
import Definitions.hex_70.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RanksFourToFrame
import Definitions.hex_0a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizer
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_38.hex_01.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsGLExistsUnique
import Theorems.hex_ff.hex_df.Thm_GlobalTheory_AtTypeExists_exists_compl
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_7e.hex_e0.Thm_GlobalTheory_SymBridge_ComplRes_q_ne_zero
import Theorems.hex_cd.hex_3a.Thm_GlobalTheory_TwBridge_Model_exists_delta
import Theorems.hex_cc.hex_64.Thm_GlobalTheory_TwBridge_Model_exists_psi
import Theorems.hex_6f.hex_65.Thm_GlobalTheory_TwBridge_Model_exists_unram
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
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.TwBridge GlobalTheory.TwBridge.Model
open GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymBridge GlobalTheory.SymTieExists
variable {X : Fields} {Pr : Primes X} {R : Ranks}
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S₀ : Set ℕ}
  (mu : Tup X.F X.E X.K S₀) (cst : LocCst X (rowSG Pr sel mu)) (σ₀ : X.K →+* ℂ) (P : rowSG Pr sel mu)
theorem solution (s : ℕ) (hP : P.1 ∉ Pr.vGs) (hs : R.m = s + 2) (hok : cst.Ok) (hmu : ∀ i, i < R.m → cst.muq (i + 1) P ≠ 0)
    (hq : ((qOf P.1 : ℕ) : 𝓞 X.E) ∉ P.1.asIdeal ^ 2) :
    ∃ (k : Type) (_ : Field k) (_ : ValuativeRel k) (_ : TopologicalSpace k) (_ : IsNonarchimedeanLocalField k) (ι : X.E →+* k)
      (W : TwData k), AtTwist (R := R) sel mu cst σ₀ P ι s W := by
  classical
  letI := GlobalTheory.LocalData.complRel P.1
  haveI := GlobalTheory.LocalData.isLocalField P.1
  obtain ⟨ϖ, hc, hu⟩ := GlobalTheory.AtTypeExists.exists_compl P.1 hq
  obtain ⟨ψ, hψ, hψv⟩ := exists_psi P.1 (qOf P.1) (cst.D P) _ ϖ σ₀ (cst.psi P) hc hu (hok.D_pos P) (hok.psi_add P)
    (hok.psi_int P) (hok.psi_ne P)
  obtain ⟨δ, hδ, hδv⟩ := exists_delta P.1 (qOf P.1) _ ϖ hc
    ((Units.map σ₀.toMonoidHom).comp (resChar (mu : Chr X.F X.E X.K) P.1))⁻¹
  choose η hη hηv using fun i => exists_unram ϖ hu
    (if h : σ₀ (cst.muq i P) = 0 then 1 else Units.mk0 _ h * (δ ϖ)⁻¹)
  have hq0 : (Real.sqrt (qOf P.1) : ℂ) ≠ 0 := by
    have := ComplRes.q_ne_zero hc
    have h2 : 0 < qOf P.1 := Nat.pos_of_ne_zero fun h => this (by rw [h]; simp)
    exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast h2)).ne'
  refine ⟨_, _, _, _, inferInstance, _, ⟨ϖ, hu, ψ, hψ.continuous, hψ, δ, hδ, η, hη, σ₀ (cst.sq P) / Real.sqrt (qOf P.1)⟩,
    hP, hs, hc, hψv, fun a u ha hu' e => ?_, fun i hi => ?_, (div_mul_cancel₀ _ hq0).symm⟩
  · change (δ u : ℂ) = _
    rw [hδv a u ha hu' e, LocE.unitV, dif_pos hu']
    simp
  · change ((η (i + 1) * δ) ϖ : ℂ) = _
    have h : σ₀ (cst.muq (i + 1) P) ≠ 0 := (map_ne_zero σ₀).2 (hmu i hi)
    rw [MonoidHom.mul_apply, hηv, dif_neg h]
    simp
