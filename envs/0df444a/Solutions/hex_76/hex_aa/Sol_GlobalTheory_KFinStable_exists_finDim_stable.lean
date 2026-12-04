-- Prove2me | solution 1 for GlobalTheory.KFinStable.exists_finDim_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:19:44.512804+00:00
-- url     : https://prove2.me/submissions/eb563369-35b4-405f-9776-a7cfd8183ecf

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_52.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CompactUnitaryFiniteInvariantSubspaceStatement
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MaxCompactIrreducibleHasHighestWeightAndIsoStatement
import Definitions.hex_83.hex_66.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteDimensionalInvariantSubspace
import Theorems.hex_c5.hex_fe.Thm_GlobalTheory_KFinStable_range_restr
import Theorems.hex_40.hex_c4.Thm_GlobalTheory_KFinStable_mem_Kset
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_c5.hex_f0.Thm_GlobalTheory_RealPar_KStabLie_mem_Kset
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_c8.hex_cf.Thm_GlobalTheory_T_compact_unitary_finite_invariant_subspace
import Theorems.hex_99.hex_15.Thm_GlobalTheory_T_maxCompact_irreducible_has_highest_weight_and_iso


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
open PI.DSInfCharCap (actU Egl)
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.KFinStable
namespace GlobalTheory.KFinStable
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] (ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), IsAdmRep ε ρ → ∀ T : ℕ → Module.End ℂ (kFinVec ε ρ), (∀ κ ∈ Kset ε, ∀ (k : ℕ) (v w : kFinVec ε ρ), (w : H) = ρ κ v → ((T k w : kFinVec ε ρ) : H) = ρ κ (T k v : H)) → ∃ S : Submodule ℂ (kFinVec ε ρ), FiniteDimensional ℂ S ∧ S ≠ ⊥ ∧ ∀ k, ∀ w ∈ S, T k w ∈ S := by
  intro n ε H _ _ _ _ ρ hA T hT
  obtain ⟨hrep, hcont, hnorm, hadm⟩ := hA

  obtain ⟨S₀, hS₀, hS₀fd, hS₀K⟩ := GlobalTheory.T.compact_unitary_finite_invariant_subspace (kSub ε) H (kRep ε ρ hrep)
    (fun k x => hnorm _ (mem_Kset ε k) x)
    (fun x => (hcont x).comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
      (fun k => mem_UJset ε k))
  have hS₀K' : IsKStableOn ε ρ S₀ := fun g hg v hv => hS₀K ⟨⟨g, hg.1⟩, hg.2⟩ v hv

  have hex : ∃ d, ∃ S : Submodule ℂ H, S ≠ ⊥ ∧ FiniteDimensional ℂ S ∧ IsKStableOn ε ρ S ∧
      Module.finrank ℂ S = d := ⟨_, S₀, hS₀, hS₀fd, hS₀K', rfl⟩
  classical
  obtain ⟨S₁, hS₁, hS₁fd, hS₁K, hS₁d⟩ := Nat.find_spec hex
  have hirr : ∀ S' : Submodule ℂ H, S' ≤ S₁ → IsKStableOn ε ρ S' → S' = ⊥ ∨ S' = S₁ := by
    intro S' hle hK'
    by_cases h0 : S' = ⊥
    · exact Or.inl h0
    right
    by_contra hne
    have hlt : S' < S₁ := lt_of_le_of_ne hle hne
    haveI := Submodule.finiteDimensional_of_le hle
    have := Submodule.finrank_lt_finrank_of_lt hlt
    exact Nat.find_min hex (hS₁d ▸ this) ⟨S', h0, inferInstance, hK', rfl⟩
  obtain ⟨Λ, hΛ⟩ := (GlobalTheory.T.maxCompact_irreducible_has_highest_weight_and_iso n ε H ρ hrep hcont hnorm).1 S₁ hS₁fd hS₁ hS₁K hirr

  set Sg : Submodule ℂ H := sSup {S' | S' ≤ ⊤ ∧ IsKTypeOf ε ρ Λ S'} with hSg
  haveI hSgfd : FiniteDimensional ℂ Sg := hadm Λ
  have hkt_le : ∀ S', IsKTypeOf ε ρ Λ S' → S' ≤ kFinVec ε ρ := fun S' h v hv => ⟨S', h.1, hv, h.2.1⟩
  have hSgle : Sg ≤ kFinVec ε ρ := sSup_le fun S' h => hkt_le S' h.2
  have hle_Sg : ∀ S', IsKTypeOf ε ρ Λ S' → S' ≤ Sg := fun S' h => le_sSup ⟨le_top, h⟩
  refine ⟨Sg.comap (kFinVec ε ρ).subtype, ?_, ?_, ?_⟩
  · exact LinearEquiv.finiteDimensional (Submodule.comapSubtypeEquivOfLe hSgle).symm
  · obtain ⟨v0, hv0, hv0ne, -⟩ := hΛ.2.2.2.1
    intro hbot
    have hmem : (⟨v0, hkt_le S₁ hΛ hv0⟩ : kFinVec ε ρ) ∈ Sg.comap (kFinVec ε ρ).subtype :=
      hle_Sg S₁ hΛ hv0
    rw [hbot, Submodule.mem_bot] at hmem
    exact hv0ne (congrArg Subtype.val hmem)
  · intro k
    set N : Submodule ℂ H :=
      (Sg.comap ((kFinVec ε ρ).subtype ∘ₗ T k)).map (kFinVec ε ρ).subtype with hN
    have hSgN : Sg ≤ N := by
      refine sSup_le fun S' hS' => ?_
      intro x hx
      have hxk := hkt_le S' hS'.2 hx
      refine Submodule.mem_map.2 ⟨⟨x, hxk⟩, ?_, rfl⟩
      rw [Submodule.mem_comap]
      have hr : restr ε ρ (T k) S' (hkt_le S' hS'.2) ⟨x, hx⟩ ∈ Sg := by
        rcases range_restr ε ρ (T k) (fun κ hκ v w h => hT κ hκ k v w h) Λ S' hS'.2 (hkt_le S' hS'.2) with h0 | h1
        · have : restr ε ρ (T k) S' (hkt_le S' hS'.2) ⟨x, hx⟩ ∈
              LinearMap.range (restr ε ρ (T k) S' (hkt_le S' hS'.2)) := ⟨_, rfl⟩
          rw [h0, Submodule.mem_bot] at this
          rw [this]; exact Sg.zero_mem
        · exact hle_Sg _ h1 ⟨_, rfl⟩
      exact hr
    intro w hw
    rw [Submodule.mem_comap] at hw ⊢
    obtain ⟨y, hy, hyw⟩ := Submodule.mem_map.1 (hSgN hw)
    have : y = w := Subtype.ext hyw
    rw [← this]
    exact hy
end GlobalTheory.KFinStable
