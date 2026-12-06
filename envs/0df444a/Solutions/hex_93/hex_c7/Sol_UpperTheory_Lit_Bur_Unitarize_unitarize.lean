-- Prove2me | solution 1 for UpperTheory.Lit.Bur.Unitarize.unitarize
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:08:25.900379+00:00
-- url     : https://prove2.me/submissions/b122eea6-806d-4434-82c8-fbe6538b9fa0

import Mathlib
import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFrameTranslatedPerpOfIsFrame
import Definitions.hex_a0.hex_1c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_ContIrredCompactUnitaryGroupRepIsUnitarizable
import Definitions.hex_76.hex_3b.Def_Formalism_PeriodIntegrals_UpqRep
import Theorems.hex_21.hex_36.Thm_GlobalTheory_BesselMapOne_mem_UH_one
import Theorems.hex_9f.hex_d7.Thm_PI_HwUniqW_mem_UJset_allPos
import Theorems.hex_ef.hex_db.Thm_UpperTheory_Lit_Bur_Unitarize_compactSpace_UJ_allPos
import Theorems.hex_e9.hex_7a.Thm_UpperTheory_Lit_Bur_Unitarize_continuousOn_of_dual
import Theorems.hex_31.hex_ed.Thm_UpperTheory_Lit_Bur_Unitarize_exists_invariant_core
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
open Matrix GlobalTheory.RealBessel GlobalTheory.BesselMapOne Formalism.L2.Theta GlobalTheory.SmVec
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
noncomputable section
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Bur UpperTheory.Lit.Bur.Unitarize
theorem solution : ∀ {k : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] {π : Matrix (Fin k) (Fin k) ℂ → Module.End ℂ W} (hπ : IsContIrred (Formalism.QuantumDeterminants.UH 1) π), ∃ (Wp : Type) (_ : NormedAddCommGroup Wp) (_ : InnerProductSpace ℂ Wp) (_ : FiniteDimensional ℂ Wp) (ρ : Matrix (Fin k) (Fin k) ℂ → (Wp →L[ℂ] Wp)) (T : W ≃ₗ[ℂ] Wp), PI.UpqRep.IsURepOn (PI.UpqRep.UJset (PI.UpqRep.allPos k)) ρ ∧ (∀ h ∈ Formalism.QuantumDeterminants.UH (1 : Matrix (Fin k) (Fin k) ℂ), ∀ w, T (π h w) = ρ h (T w)) ∧ ∀ S : Submodule ℂ Wp, (∀ g ∈ PI.UpqRep.UJset (PI.UpqRep.allPos k), ∀ v ∈ S, ρ g v ∈ S) → S = ⊥ ∨ S = ⊤ := by
  intro k W _ _ _ π hπ
  obtain ⟨⟨h1, hm⟩, hc, hi⟩ := hπ
  have hset : PI.UpqRep.UJset (PI.UpqRep.allPos k) = Formalism.QuantumDeterminants.UH (1 : Matrix (Fin k) (Fin k) ℂ) :=
    Set.ext fun h => PI.HwUniqW.mem_UJset_allPos.trans GlobalTheory.BesselMapOne.mem_UH_one.symm
  rw [hset]
  have hmem : ∀ g : PI.UpqRep.UJ (PI.UpqRep.allPos k), PI.UpqRep.umat g ∈ Formalism.QuantumDeterminants.UH (1 : Matrix (Fin k) (Fin k) ℂ) :=
    fun g => hset ▸ g.2
  have hlift : ∀ g ∈ Formalism.QuantumDeterminants.UH (1 : Matrix (Fin k) (Fin k) ℂ), ∃ u : PI.UpqRep.UJ (PI.UpqRep.allPos k),
      PI.UpqRep.umat u = g := fun g hg => by
    have hg' : g ∈ Set.range (PI.UpqRep.coeMatrixAlt (PI.UpqRep.allPos k)) := by
      rw [PI.UpqRep.range_coeMatrix]
      exact hset.ge hg
    exact hg'
  haveI := compactSpace_UJ_allPos k
  obtain ⟨c, hinv⟩ := exists_invariant_core (PI.UpqRep.muG (PI.UpqRep.allPos k))
    (fun g => π (PI.UpqRep.umat g)) h1 (fun a b => hm _ (hmem a) _ (hmem b))
    (fun w l => (hc w l).comp_continuous (PI.UpqRep.continuous_coeMatrix _) hmem)
  letI : NormedAddCommGroup W := @InnerProductSpace.Core.toNormedAddCommGroup ℂ W _ _ _ c
  letI : InnerProductSpace ℂ W := InnerProductSpace.ofCore c.toCore
  refine ⟨W, inferInstance, inferInstance, ‹_›, fun g => LinearMap.toContinuousLinearMap (π g), LinearEquiv.refl ℂ W, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · ext v
    simp [h1]
  · intro a ha b hb
    ext v
    simp [hm a ha b hb]
  · intro g hg v
    obtain ⟨u, rfl⟩ := hlift g hg
    have := hinv u v v
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) v]
    exact congrArg (fun z : ℂ => Real.sqrt (RCLike.re z)) this
  · intro v
    exact continuousOn_of_dual fun l => hc v l
  · intro h _ w
    rfl
  · intro S hS
    exact hi S hS
