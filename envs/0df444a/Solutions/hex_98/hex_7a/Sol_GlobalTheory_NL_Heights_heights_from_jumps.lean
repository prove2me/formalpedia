-- Prove2me | solution 1 for GlobalTheory.NL.Heights.heights_from_jumps
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:08:43.264672+00:00
-- url     : https://prove2.me/submissions/c639c973-6d83-4076-822a-f03acac99d28

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_7f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NBasisLoc
import Definitions.hex_33.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionXQFrobenius
import Definitions.hex_05.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLevelExpansionAtRootOfUnity
import Definitions.hex_e4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachWeierstrassTestAndDensity
import Definitions.hex_e9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionsSpanFullLattice
import Definitions.hex_41.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineFrobeniusBijOnLettersDirectSum
import Definitions.hex_8a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionBasisDivisibility
import Definitions.hex_bd.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeExpansionsStdBelowLevel
import Definitions.hex_60.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeEqFiltrationSumAtLevel
import Definitions.hex_3d.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeHeightsFromHodgeJumps
import Theorems.hex_58.hex_d3.Thm_GlobalTheory_NL_FullLevel_full_lat
import Theorems.hex_85.hex_9f.Thm_GlobalTheory_NL_Heights_bdd_of_gens
import Theorems.hex_e6.hex_d8.Thm_GlobalTheory_NL_Heights_conv_low
import Theorems.hex_ad.hex_d4.Thm_GlobalTheory_NL_Heights_exists_primitive
import Theorems.hex_45.hex_54.Thm_GlobalTheory_NL_Heights_full_of_std
import Theorems.hex_77.hex_5c.Thm_GlobalTheory_NL_Heights_indep_const
import Theorems.hex_9a.hex_46.Thm_GlobalTheory_NL_Heights_indep_lead
import Theorems.hex_1a.hex_5a.Thm_GlobalTheory_NL_Heights_inv_pole_bound
import Theorems.hex_c6.hex_46.Thm_GlobalTheory_NL_Heights_low_of_mem
import Theorems.hex_26.hex_8a.Thm_GlobalTheory_NL_Heights_mem_iff_roots
import Theorems.hex_04.hex_27.Thm_GlobalTheory_NL_Heights_mem_latSpan
import Theorems.hex_70.hex_30.Thm_GlobalTheory_NL_Heights_mem_of_low
import Theorems.hex_d7.hex_e8.Thm_GlobalTheory_NL_Heights_pole_bound
import Theorems.hex_0a.hex_46.Thm_GlobalTheory_NL_Heights_pow_pow_pred
import Theorems.hex_b7.hex_40.Thm_GlobalTheory_NL_IoXQ_main
import Theorems.hex_70.hex_69.Thm_GlobalTheory_NL_LatFil_lat_eq_fil
import Theorems.hex_77.hex_6e.Thm_GlobalTheory_NL_LatLow_lat_low
import Theorems.hex_cb.hex_b0.Thm_GlobalTheory_NL_LevInj_card_emb
import Theorems.hex_7b.hex_00.Thm_GlobalTheory_NL_LevInj_expansion_basis
import Theorems.hex_f7.hex_92.Thm_GlobalTheory_NL_LevInj_lift_smul
import Theorems.hex_74.hex_bd.Thm_GlobalTheory_NL_LevInj_rank_le
import Theorems.hex_9a.hex_3a.Thm_GlobalTheory_NL_N_basis
import Theorems.hex_eb.hex_67.Thm_GlobalTheory_NL_PhiD_phi_letters
import Theorems.hex_a4.hex_14.Thm_GlobalTheory_NL_Points_points
import Theorems.hex_09.hex_b6.Thm_GlobalTheory_NL_WDiv_weierstrass_dense
import Theorems.hex_08.hex_b5.Thm_GlobalTheory_NL_lev_at_root_of_unity
import Theorems.hex_c1.hex_e6.Thm_GlobalTheory_Per_LetterDim_tied_letter_component_finrank
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.Heights
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000
theorem solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F), P5 D HW F := by
  intro D HW F Cm l _ K s LL h T Mi hi hT hJ
  set W := (HW l).W K s LL h with hW
  let C := Cm l
  have hp : ((D.loc l).PD K).p = l := (D.loc l).PD_p K
  obtain ⟨nb⟩ := GlobalTheory.NL.N_basis D HW F l K s LL h T hT
  have hunit : IsUnit (algebraMap (AA K LL) W.EE W.Q) := by
    have h0 := ((GlobalTheory.NL.IoXQ.main D HW F l K s LL h).2.2.2.2.2.2 0).2
    simpa using h0
  have hdiv := (GlobalTheory.NL.WDiv.weierstrass_dense D HW l K s LL h).1
  have hfull := GlobalTheory.NL.FullLevel.full_lat D HW F Cm l K s LL h T hT
  have hstd := GlobalTheory.NL.LatLow.lat_low D HW F Cm l K s LL h T hT
  have hinj := GlobalTheory.NL.LevInj.expansion_basis D HW F Cm l K s LL h T hT
  have hlev := GlobalTheory.NL.lev_at_root_of_unity D HW l K s LL h
  have hpts := GlobalTheory.NL.Points.points D HW l K s LL h
  have hlat := GlobalTheory.NL.LatFil.lat_eq_fil D HW F Cm l K s LL h T hT
  have hsm : ∀ (i : Let K) (ζ : ↥LL.1) (a : AA K LL) (x : ↥(W.N T)),
      ex C h T i ζ (a • x) = conv (W.lev i ζ a) (ex C h T i ζ x) := fun i ζ =>
    GlobalTheory.NL.LevInj.lift_smul W T i ζ _ ((C.C K s LL h).tie.levN_eq T i ζ)
  have hφ : ∀ (i : Let K) (ζ : ↥LL.1), IsPrimitiveRoot ζ (l ^ s) →
      ∀ (x : ↥(W.N T)) (k : ℕ) (hk : W.Q ^ k • W.φD T x ∈ W.N T) (j : ℤ),
      ex C h T i ζ ⟨_, hk⟩ j = conv ((W.lev i ζ W.Q) ^ k) (fun j => (l : ↥LL.1) ^ j •
        φVB ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) (ex C h T (i - 1) (ζ ^ l) x j)) j := by
    intro i ζ hprim x k hk j
    have h1 := (C.C K s LL h).tie.levB_φ T hT i ζ ⟨s, by rw [hp]; exact hprim⟩ x k hk j
    rw [map_pow, hp] at h1
    exact h1
  have hneg : ∀ (i : Let K) (ζ : ↥LL.1), IsPrimitiveRoot ζ (l ^ s) → ∀ (x : ↥(W.N T)), ∀ k < (0 : ℤ),
      φVB ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) (ex C h T (i - 1) (ζ ^ l) x k) = 0 := by
    intro i ζ hζ x k hk
    rw [((hstd (i - 1) (ζ ^ l) (pow_pow_pred h.1 hζ) _).1 (mem_latSpan _ x)).2 k hk, map_zero]
  have hQ : ∀ (i : Let K) (ζ : ↥LL.1), IsPrimitiveRoot ζ (l ^ s) →
      ∃ w : PowerSeries ↥LL.1, IsUnit w ∧ W.lev i ζ W.Q = PowerSeries.X * w := fun i ζ hζ =>
    ((hlev i ζ ⟨s, hζ⟩).2.2.2.1 hζ).1
  have hQ' : ∀ (i : Let K) (ζ : ↥LL.1), IsPrimitiveRoot ζ (l ^ s) → PowerSeries.X ∣ W.lev i ζ W.Q :=
    fun i ζ hζ => by
      obtain ⟨w, -, hw⟩ := hQ i ζ hζ
      exact ⟨w, hw⟩
  have hφ0 : ∀ (i : Let K) (ζ : ↥LL.1), IsPrimitiveRoot ζ (l ^ s) →
      ∀ (x : ↥(W.N T)) (m : ℕ) (hx : W.Q ^ m • W.φD T x ∈ W.N T), ∀ j < (m : ℤ),
      ex C h T i ζ ⟨_, hx⟩ j = 0 := by
    intro i ζ hζ x m hx j hj
    rw [hφ i ζ hζ x m hx j]
    refine conv_low (b := 0) (pow_dvd_pow_of_dvd (hQ' i ζ hζ) m) (fun k hk => ?_) j (by omega)
    simp only [hneg i ζ hζ x k hk, smul_zero]
  have hconst : ∀ (i : Let K) (ζ : ↥LL.1) τ, Pt (HW l) h i ζ τ → ∀ a : ℤ,
      a ∉ Set.Icc (-(Mi i : ℤ)) (hi i) →
      FilAt ((D.loc l).PD K) T τ (a + 1) = FilAt ((D.loc l).PD K) T τ a := by
    intro i ζ τ hτ a ha
    have h1 : FildR ((D.loc l).PD K) T.ρ τ (a + 1) = FildR ((D.loc l).PD K) T.ρ τ a := by
      by_contra hne
      exact ha (hJ τ i (hpts.2.1 i ζ τ hτ).2.1 a hne)
    unfold FilAt
    rw [h1]
  refine ⟨fun i => ?_, fun i => ?_, ?_⟩
  · refine pole_bound W T hunit nb (fun _ ζ => IsPrimitiveRoot ζ (l ^ s)) hdiv (ex C h T) hsm
      (Lat C h T) (fun i ζ hζ y k => (((hinj i ζ ⟨s, hζ⟩ (hfull i ζ hζ)).2 _ nb).2.2 y k).1)
      (Di (HW l) h T i) i (Mi i) ((C.C K s LL h).tie.levB_mem T i) (fun ζ hζ => ?_) (hφ0 i)
    obtain ⟨τ, hτ⟩ := hpts.1 i ζ hζ
    exact mem_of_low _ _ (FilAt ((D.loc l).PD K) T τ) _ (hlat i ζ τ hτ) (hfull i ζ hζ) (Mi i)
      fun a ha => hconst i ζ τ hτ a fun hm => absurd hm.1 (not_le.2 ha)
  · refine inv_pole_bound W T hunit nb (fun _ ζ => IsPrimitiveRoot ζ (l ^ s)) hdiv
      ((C.C K s LL h).tie.levB T) hsm i (hi i) (hQ' i) (fun ζ hζ y => ?_) (hφ0 i) (fun ζ hζ m hx => ?_)
    · obtain ⟨τ, hτ⟩ := hpts.1 i ζ hζ
      exact low_of_mem _ _ (FilAt ((D.loc l).PD K) T τ) _ (hlat i ζ τ hτ)
        (bdd_of_gens _ (fun j => (C.C K s LL h).tie.levB_supp T i ζ (nb j)) _
          ((hinj i ζ ⟨s, hζ⟩ (hfull i ζ hζ)).2 _ nb).2.1) (hi i)
        (fun a ha => hconst i ζ τ hτ a fun hm => absurd hm.2 (not_le.2 ha)) _ (mem_latSpan _ y)
    · obtain ⟨w, hw, hw'⟩ := hQ i ζ hζ
      have h1 := pow_pow_pred h.1 hζ
      haveI := LL.2
      haveI : IsFractionRing ↥(OL LL) ↥LL.1 :=
        integralClosure.isFractionRing_of_finite_extension ℚ_[l] ↥LL.1
      have hr : Module.finrank ↥(OL LL) ↥T.L.T ≤ Module.finrank ↥LL.1 ↥(Di (HW l) h T i) := by
        rw [(GlobalTheory.Per.LetterDim.tied_letter_component_finrank l _ _ (D.locT l) K LL T.V T.ρ).1
          (GlobalTheory.NL.LevInj.card_emb W) hT]
        exact GlobalTheory.NL.LevInj.rank_le T
      have h2 := indep_const (fun j => ex C h T (i - 1) (ζ ^ l) (nb j)) (hstd (i - 1) (ζ ^ l) h1)
        (fun j => mem_latSpan _ (nb j))
        ((hinj (i - 1) (ζ ^ l) (exists_primitive Fact.out h1) (full_of_std (hstd (i - 1) (ζ ^ l) h1))).2
          _ nb).2.1 _ ((GlobalTheory.NL.PhiD.phi_letters D HW l K s LL h T hT).1 i).surjOn hr
      exact indep_lead hw m (l : ↥LL.1) (fun j k => φVB ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V)
        (ex C h T (i - 1) (ζ ^ l) (nb j) k)) (fun j => hneg i ζ hζ (nb j)) h2 _ _ hw'
        fun j => hφ i ζ hζ (nb j) m (hx j) m
  · refine mem_iff_roots W T hunit nb fun k a ha => hdiv k a fun i ζ hζ => ha i ζ ⟨?_, ⟨s, ?_⟩, ?_⟩
    · obtain ⟨x, -, hx, -⟩ := (hlev i ζ ⟨s, hζ⟩).1
      refine ⟨x + 1, ?_⟩
      rw [map_add, map_one]
      exact eq_sub_iff_add_eq.1 hx
    · rw [hp]
      exact hζ.pow_eq_one
    · exact (hlev i ζ ⟨s, hζ⟩).2.2.2.2.2.1.2 hζ
