-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin.fibre_lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:10:37.770442+00:00
-- url     : https://prove2.me/submissions/7338cc17-4ee5-4260-a0ed-dae0fe28b35a

import Mathlib
import Definitions.hex_74.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsChainFirst
import Definitions.hex_2c.hex_52.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsBlockMapDrop
import Definitions.hex_37.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_AlgebraicIndependentLinearForms
import Definitions.hex_25.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GenericFibreLinearEquations
import Theorems.hex_12.hex_67.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_FibreLin_ker_aeval_inst
import Theorems.hex_99.hex_17.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_FibreLin_ker_xP
import Theorems.hex_5f.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_FibreLin_phi_le_rest
import Theorems.hex_86.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_FibreLin_exists_scale
import Theorems.hex_7b.hex_e1.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_FibreLin_indep_uF
import Theorems.hex_b7.hex_b4.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_FibreLin_xP_mem_span
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_dd.hex_22.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_LinKer_ker_linearForms_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.FlDeg GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar.Top.FlDeg
namespace GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin
theorem _root_.solution : ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (K : Type) [Fintype K] [DecidableEq K]
    (j : K → FlBlock Ψ N), IsChain j → ∀ k₀ : K, (∀ k, ((j k).2 : ℕ) ≤ (j k₀).2) → (∃ k, k ≠ k₀) →
    ∃ G : GenFibre (dropV j k₀) (PPart j),
    ∃ S : Set (MRingOver G.Φ (fibreIdx (PIdx j) (Subtype.val : {k // k ≠ k₀} → K))),
      (∀ f ∈ S, IsMultiHomog f fun _ => 1) ∧
      fibreIdeal (Subtype.val : {k // k ≠ k₀} → K) G = Ideal.span S := by
  intro Ψ _ _ N K _ _ j hj k₀ htop _
  have hlt := (j k₀).2.2
  obtain ⟨w, hw0, hw, hB⟩ := exists_scale j hj k₀ (j k₀).2 rfl (by omega)
  have hind := indep_uF j k₀ (phi_le_rest j hj htop) w hw0 hw
  have hspan := xP_mem_span j k₀ w hw0 hB
  let κ : {k // k ≠ k₀} → K := Subtype.val
  have hk₀ : k₀ ∉ Set.range κ := by
    rintro ⟨⟨k, hk⟩, h⟩
    exact hk h
  have huniq : ∀ a : FibreBlock κ, a = ⟨k₀, hk₀⟩ := by
    rintro ⟨a, ha⟩
    refine Subtype.ext (by_contra fun h => ha ⟨⟨a, h⟩, rfl⟩)
  have hform : ∀ q : Σ k : FibreBlock κ, PIdx j k.1, ∃ l : Fin N → PhiF j k₀,
      xP j ⟨q.1.1, q.2⟩ = ∑ c, algebraMap (PhiF j k₀) (CF Ψ N K) (l c) * uF j k₀ w c := by
    have h : ∀ k (_ : k = k₀) (A : PIdx j k), ∃ l : Fin N → PhiF j k₀,
        xP j ⟨k, A⟩ = ∑ c, algebraMap (PhiF j k₀) (CF Ψ N K) (l c) * uF j k₀ w c := by
      rintro k rfl A
      obtain ⟨l, hl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hspan A)
      exact ⟨l, by rw [← hl]; simp only [Algebra.smul_def]⟩
    exact fun q => h _ (congrArg Subtype.val (huniq q.1)) q.2
  choose l hl using hform
  obtain ⟨S, hS1, hS2⟩ := GlobalTheory.CompanionTheory.Ar.Top.FlDeg.LinKer.ker_linearForms_span (PhiF j k₀) (CF Ψ N K) (FibreBlock κ) (fibreIdx (PIdx j) κ) ⟨k₀, hk₀⟩ huniq
    (Fin N) (uF j k₀ w) l hind
  refine ⟨genOf (CF Ψ N K) (dropV j k₀) (PPart j) (xP j) ((ker_aeval_inst _ (xP j)).symm.trans (ker_xP j)), S, hS1, ?_⟩
  refine Eq.trans ?_ hS2
  have hfun : (fun q : Σ k : FibreBlock κ, PIdx j k.1 => xP j ⟨q.1.1, q.2⟩) =
      fun q => ∑ c, algebraMap (PhiF j k₀) (CF Ψ N K) (l q c) * uF j k₀ w c := funext hl
  exact congrArg (fun y => RingHom.ker (aeval y : MRingOver (PhiF j k₀) (fibreIdx (PIdx j) κ) →ₐ[PhiF j k₀] CF Ψ N K)) hfun
end GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin
