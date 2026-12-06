-- Prove2me | solution 1 for GlobalTheory.T.pseudocoefficient_trace_infinitesimal
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:21:18.343241+00:00
-- url     : https://prove2.me/submissions/884a50b2-8f81-48de-80c7-ec38c010a9ea

import Mathlib
import Definitions.hex_65.hex_90.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PseudocoefficientTraceInfinitesimal
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_b0.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PseudocoefficientTraceInfinitesimalStatement
import Theorems.hex_bd.hex_1b.Thm_GlobalTheory_ClassificationConsequences_hasInfChar_of_uEquiv
import Theorems.hex_88.hex_be.Thm_GlobalTheory_HCChar_continuous_ujMat
import Theorems.hex_df.hex_2a.Thm_GlobalTheory_Orb_isTopIrreducible_repVia
import Theorems.hex_1f.hex_a3.Thm_GlobalTheory_Orb_isUnitaryRep_repVia
import Theorems.hex_ad.hex_f3.Thm_GlobalTheory_Published_Langlands_equiv_of_zero
import Theorems.hex_32.hex_48.Thm_GlobalTheory_RealInd_exists_isMinimalFlag
import Theorems.hex_35.hex_bd.Thm_GlobalTheory_RealInd_isIrrTempered_top_iff
import Theorems.hex_96.hex_48.Thm_GlobalTheory_RealIwasawa_exists_uMat
import Theorems.hex_24.hex_f9.Thm_GlobalTheory_T_pseudocoefficient_trace_vanishes
import Theorems.hex_b4.hex_07.Thm_GlobalTheory_TraceInfChar_isIrredOn_of_isom
import Theorems.hex_b3.hex_29.Thm_GlobalTheory_TraceInfChar_isTempered_of_unitEquiv
import Theorems.hex_a8.hex_1a.Thm_GlobalTheory_TraceInfChar_ujMat_onto
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open MeasureTheory Matrix Finset Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagLeviGroup GlobalTheory.GKModule
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace
namespace GlobalTheory.RealInd
variable {n a : ℕ}
variable (ε : Fin n → Bool)
variable {ε}
section Models
variable {V H H' : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] {S C : Subgroup (UJ ε)} {μ : Measure C}
  {F : Submodule ℂ (UJ ε → V)} {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {ι : F →ₗ[ℂ] H}
  {ρ' : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')} {ι' : F →ₗ[ℂ] H'}
end Models
end GlobalTheory.RealInd
end
end
section
noncomputable section
open MeasureTheory Matrix Finset Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagLeviGroup GlobalTheory.GKModule
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace
namespace GlobalTheory.RealInd
variable {n a : ℕ}
variable (ε : Fin n → Bool)
variable {ε}
section Induced
variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
end Induced
end GlobalTheory.RealInd
end
end
section
noncomputable section
open MeasureTheory Matrix Finset Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagLeviGroup GlobalTheory.GKModule
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace
namespace GlobalTheory.RealInd
variable {n a : ℕ}
variable (ε : Fin n → Bool)
variable {ε}
section Models
variable {V H H' : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] {S C : Subgroup (UJ ε)} {μ : Measure C}
  {F : Submodule ℂ (UJ ε → V)} {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {ι : F →ₗ[ℂ] H}
  {ρ' : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')} {ι' : F →ₗ[ℂ] H'}
omit [InnerProductSpace ℂ V]
end Models
end GlobalTheory.RealInd
end
end
section
noncomputable section
open MeasureTheory Matrix Finset Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagLeviGroup GlobalTheory.GKModule
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace
namespace GlobalTheory.RealInd
variable {n a : ℕ}
variable (ε : Fin n → Bool)
variable {ε}
attribute [local instance] Datum.nacg Datum.ips Datum.cs
attribute [local instance] IndModule.hacg IndModule.hips IndModule.hcs
end GlobalTheory.RealInd
end
end
section
noncomputable section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep IsUnitEquiv)
open scoped InnerProductSpace
namespace GlobalTheory.TraceInfChar
theorem hasInfChar_of_trace_ne_zero : GlobalTheory.Published.LanglandsClassification → GlobalTheory.Published.HarishChandraCharacters →
    ∀ (n : ℕ) (ε : Fin n → Bool) (χ : Fin n → ℂ) (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
      [CompleteSpace X] (δ : Matrix (Fin n) (Fin n) ℂ → (X →L[ℂ] X)) (hδ : IsURepOn (UJset ε) δ),
      HasInfChar ε χ δ → ∀ (μ : Measure (UJ ε)) [μ.IsHaarMeasure] (f : UJ ε → ℂ),
      IsPseudoCoeff (ujMat ε) μ (ujRep hδ) f → ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
      [CompleteSpace V] (π : Matrix (Fin n) (Fin n) ℂ → (V →L[ℂ] V)) (hπ : IsIrrAdm ε π) (c : ℂ),
      HasTrace (repOp (groupRep ε hπ.2.1.1) μ f) c → c ≠ 0 → HasInfChar ε χ π := by
  intro hL hC n ε χ X _ _ _ δ hδ hχ μ _ f hf V _ _ _ π hπ c hc hc0
  obtain ⟨b, W₀, hW₀⟩ := exists_isMinimalFlag ε
  obtain ⟨N, I, m, hstd, -, -, -, hinf, htr⟩ := hL.2.2.2.2.1 n ε b W₀ hW₀ V π hπ
  obtain ⟨-, hsum⟩ := htr μ f hf.mem
  have hcs : c = ∑ i, (m i : ℂ) * trace (repOp (I i).rep μ f) := hc.2.symm.trans hsum.2
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hcs ▸ hc0)
  have htr0 : trace (repOp (I i).rep μ f) ≠ 0 := right_ne_zero_of_mul hi
  refine (hinf i χ).1 ?_
  by_cases ha : (I i).a = 0
  · obtain ⟨hM, U, hUρ⟩ := GlobalTheory.Published.Langlands.equiv_of_zero (I i) ha
    have ht := (I i).temp
    rw [show leviOne ε (I i).W = ⊤ from hM] at ht
    obtain ⟨hσn, hσi, hσU, hσt⟩ := (isIrrTempered_top_iff μ).1 ht
    haveI := hσn
    have hAdm := (hL.1 n ε (I i)).1
    haveI hρn : Nontrivial (I i).H := U.toLinearEquiv.toEquiv.nontrivial
    have hρU : IsURepOn (UJset ε) (I i).ρ := ⟨(I i).isCRepOn, fun g hg v => by
      rw [← U.norm_map, hUρ g hg v, hσU.2.1 g hg, U.norm_map], hAdm.2.1⟩
    have hρi : IsIrredOn (UJset ε) (I i).ρ := isIrredOn_of_isom U hUρ hσi
    have hσρ : IsUnitEquiv (ujRep hσU) (ujRep hρU) :=
      ⟨U.symm, fun g v => by
        have hg : ujMat ε g ∈ UJset ε := g.2
        change U.symm ((I i).σ (ujMat ε g) v) = (I i).ρ (ujMat ε g) (U.symm v)
        apply U.injective
        rw [LinearIsometryEquiv.apply_symm_apply, hUρ _ hg, LinearIsometryEquiv.apply_symm_apply]⟩
    have hρt : GlobalTheory.Orb.IsTempered μ (ujRep hρU) := isTempered_of_unitEquiv hσρ hσt
    have hrep : (I i).rep = ujRep hρU := rfl
    have hρδ : IsUnitEquiv (ujRep hρU) (ujRep hδ) := by
      by_contra hne
      have h0 := hf.trace_other (I i).H (ujRep hρU)
        (GlobalTheory.Orb.isUnitaryRep_repVia hρU (fun g => g.2) GlobalTheory.HCChar.continuous_ujMat)
        (GlobalTheory.Orb.isTopIrreducible_repVia hρU (fun g => g.2) ujMat_onto hρi) hρt hne
      exact htr0 (hrep ▸ h0.2)
    obtain ⟨A, hA⟩ := hρδ
    refine GlobalTheory.ClassificationConsequences.hasInfChar_of_uEquiv ⟨A, fun g hg v => ?_⟩ hχ
    obtain ⟨g', rfl⟩ := ujMat_onto g hg
    exact hA g' v
  · exact absurd (GlobalTheory.T.pseudocoefficient_trace_vanishes hC n ε μ X (ujRep hδ) f hf (I i) ha).2 htr0
end GlobalTheory.TraceInfChar
end
end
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
set_option maxHeartbeats 1000000
theorem solution : GlobalTheory.Published.LanglandsClassification → GlobalTheory.Published.HarishChandraCharacters → ∀ (n : ℕ) (ε : Fin n → Bool) (χ : Fin n → ℂ) (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] (δ : Matrix (Fin n) (Fin n) ℂ → (X →L[ℂ] X)) (hδ : IsURepOn (UJset ε) δ), HasInfChar ε χ δ → ∀ (μ : Measure (UJ ε)) [μ.IsHaarMeasure] (f : UJ ε → ℂ), IsPseudoCoeff (ujMat ε) μ (ujRep hδ) f → ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] (π : Matrix (Fin n) (Fin n) ℂ → (V →L[ℂ] V)) (hπ : IsIrrAdm ε π) (c : ℂ), HasTrace (repOp (groupRep ε hπ.2.1.1) μ f) c → c ≠ 0 → HasInfChar ε χ π := by
  first | exact @GlobalTheory.TraceInfChar.hasInfChar_of_trace_ne_zero | exact GlobalTheory.TraceInfChar.hasInfChar_of_trace_ne_zero | (intros; apply GlobalTheory.TraceInfChar.hasInfChar_of_trace_ne_zero <;> assumption)
