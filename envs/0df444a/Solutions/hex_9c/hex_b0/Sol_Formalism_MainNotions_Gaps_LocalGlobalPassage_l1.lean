-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LocalGlobalPassage.l1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:32:47.566346+00:00
-- url     : https://prove2.me/submissions/729985a4-32ab-492b-ae66-1d1057a3896c

import Definitions.hex_d6.hex_db.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ExampleSatisfiesConditionsAtFive
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_2d.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndexDeterminant_NegLogValuation
import Definitions.hex_4d.hex_56.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_ThreeForms
import Definitions.hex_27.hex_bb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBasisOfPid
import Definitions.hex_0e.hex_13.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightParameterMemUnitInterval
import Theorems.hex_01.hex_1d.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_val_alg
import Theorems.hex_4c.hex_45.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_descent
import Theorems.hex_99.hex_35.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_coe_algO
import Theorems.hex_f2.hex_1a.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_approx
import Theorems.hex_38.hex_44.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_bc_smulR
import Theorems.hex_8d.hex_37.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_bc_mem_locC
import Theorems.hex_38.hex_e4.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_exists_factor
import Theorems.hex_ed.hex_99.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_mem_of_mem_localization_restrictScalars
import Theorems.hex_84.hex_2b.Thm_Formalism_EigenvalueLevelCeiling_ThreeFormsAlt_exists_pow_smul_eq_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_42.hex_91.Thm_Formalism_HermitianLatticesTheory_locBasic_locS_inf
import Theorems.hex_e3.hex_cd.Thm_Formalism_HermitianLatticesTheory_locBasic_locS_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LocalGlobalPassage
open Formalism.HermitianLatticesTheory (lidx localization₂ locLen locS)
variable {R K F : Type} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup F] [Module K F] [Module R F] [IsScalarTower R K F] (v : HeightOneSpectrum R)
namespace Formalism.MainNotions.Gaps.LocalGlobalPassage
theorem _root_.solution : LengthLocalizationLeCompletion (K := K) (F := F) v := by
  intro A T W hfin
  set Ah := locC (K := K) v A ⊓ (locKC v W).restrictScalars (v.adicCompletionIntegers K) with hAh
  set Th := locC (K := K) v T ⊓ (locKC v W).restrictScalars (v.adicCompletionIntegers K) with hTh
  set A' := localization₂ v.asIdeal (A ⊓ W.restrictScalars R) with hA'
  set B' := localization₂ v.asIdeal (A ⊓ W.restrictScalars R ⊓ T) with hB'
  have hW : ∀ x ∈ A', x ∈ W := fun x hx =>
    mem_of_mem_localization_restrictScalars v W (Formalism.HermitianLatticesTheory.locBasic_locS_mono _ inf_le_right hx)
  have hmem : ∀ x ∈ A', bcC (K := K) v x ∈ Ah := fun x hx =>
    ⟨bc_mem_locC v A (Formalism.HermitianLatticesTheory.locBasic_locS_mono _ inf_le_left hx), Submodule.subset_span ⟨x, hW x hx, rfl⟩⟩
  let g : A' → (Ah ⧸ Th.comap Ah.subtype) := fun x => Submodule.Quotient.mk ⟨bcC (K := K) v x, hmem x x.2⟩
  have g_add : ∀ x y, g (x + y) = g x + g y := by
    intro x y
    have e : (⟨bcC (K := K) v ((x + y : A') : F), hmem _ (x + y).2⟩ : Ah) =
        ⟨bcC (K := K) v (x : F), hmem x x.2⟩ + ⟨bcC (K := K) v (y : F), hmem y y.2⟩ :=
      Subtype.ext (map_add (bcC (K := K) v) (x : F) (y : F))
    show Submodule.Quotient.mk _ = _
    rw [e]
    rfl
  have g_zero : g 0 = 0 := by
    have e : (⟨bcC (K := K) v ((0 : A') : F), hmem _ (0 : A').2⟩ : Ah) = 0 :=
      Subtype.ext (map_zero (bcC (K := K) v))
    show Submodule.Quotient.mk _ = _
    rw [e]
    rfl
  have g_smul : ∀ (r : R) x, g (r • x) = algebraMap R (v.adicCompletionIntegers K) r • g x := by
    intro r x
    have e : (⟨bcC (K := K) v ((r • x : A') : F), hmem _ (r • x).2⟩ : Ah) =
        algebraMap R (v.adicCompletionIntegers K) r • ⟨bcC (K := K) v (x : F), hmem x x.2⟩ :=
      Subtype.ext (bc_smulR (K := K) v r (x : F))
    show Submodule.Quotient.mk _ = _
    rw [e]
    rfl
  have g_ker : ∀ x y, g x = g y → ((x : F) - (y : F)) ∈ B' := by
    intro x y h
    have h1 := (Submodule.Quotient.eq _).1 h
    have h2 : bcC (K := K) v (x : F) - bcC (K := K) v (y : F) ∈ Th := h1
    rw [← map_sub] at h2
    have h3 := descent v T _ h2.1
    have h4 : ((x : F) - (y : F)) ∈ A' := A'.sub_mem x.2 y.2
    have h5 : ((x : F) - (y : F)) ∈ locS v.asIdeal.primeCompl (A ⊓ W.restrictScalars R) ⊓
        locS v.asIdeal.primeCompl T := ⟨h4, h3⟩
    rw [← Formalism.HermitianLatticesTheory.locBasic_locS_inf] at h5
    exact h5

  obtain ⟨π, hπ⟩ := v.intValuation_exists_uniformizer
  have hπm : algebraMap R (v.adicCompletionIntegers K) π ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one, coe_algO, val_alg,
      HeightOneSpectrum.valuation_of_algebraMap, hπ, ← WithZero.exp_zero]
    intro h
    have := WithZero.exp_injective h
    omega
  obtain ⟨n, hn⟩ := Formalism.EigenvalueLevelCeiling.ThreeFormsAlt.exists_pow_smul_eq_zero (v.adicCompletionIntegers K) _ hπm
    (Ah ⧸ Th.comap Ah.subtype) (Module.length_ne_top_iff.1 hfin)
  have hact : ∀ (c : v.adicCompletionIntegers K), ∃ r : R, ∀ q : (Ah ⧸ Th.comap Ah.subtype),
      c • q = algebraMap R (v.adicCompletionIntegers K) r • q := by
    intro c
    obtain ⟨r, hr⟩ := approx v c n
    obtain ⟨d', hd'⟩ := exists_factor v hπ n (c - algebraMap R (v.adicCompletionIntegers K) r) hr
    refine ⟨r, fun q => ?_⟩
    have e : c = algebraMap R (v.adicCompletionIntegers K) r +
        d' * algebraMap R (v.adicCompletionIntegers K) π ^ n := by
      rw [mul_comm, ← hd']; ring
    conv_lhs => rw [e]
    rw [add_smul, mul_smul, hn, smul_zero, add_zero]
  let Φ : Submodule R (A' ⧸ B'.comap A'.subtype) → Submodule (v.adicCompletionIntegers K) (Ah ⧸ Th.comap Ah.subtype) :=
    fun N =>
    { carrier := g '' (N.comap (B'.comap A'.subtype).mkQ : Set A')
      zero_mem' := ⟨0, Submodule.zero_mem _, g_zero⟩
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x + y, Submodule.add_mem _ hx hy, g_add x y⟩
      smul_mem' := by
        rintro c _ ⟨x, hx, rfl⟩
        obtain ⟨r, hr⟩ := hact c
        exact ⟨r • x, Submodule.smul_mem _ r hx, by rw [g_smul, hr]⟩ }
  have hΦ : StrictMono Φ := by
    refine strictMono_of_le_iff_le fun N N' => ⟨fun h => ?_, fun h => ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, Submodule.comap_mono h hx, rfl⟩
    · intro q hq
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      have h1 : g x ∈ Φ N := ⟨x, hq, rfl⟩
      obtain ⟨y, hy, hxy⟩ := h h1
      have h2 := g_ker y x hxy
      have h3 : (Submodule.Quotient.mk y : A' ⧸ B'.comap A'.subtype) = Submodule.Quotient.mk x :=
        (Submodule.Quotient.eq _).2 h2
      rw [← h3]
      exact hy
  rw [Module.length_eq_height, Module.length_eq_height]
  exact (Order.height_le_height_apply_of_strictMono Φ hΦ ⊤).trans (Order.height_mono le_top)
end Formalism.MainNotions.Gaps.LocalGlobalPassage
