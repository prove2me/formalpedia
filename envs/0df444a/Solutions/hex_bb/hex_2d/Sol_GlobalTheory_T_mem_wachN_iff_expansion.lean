-- Prove2me | solution 1 for GlobalTheory.T.mem_wachN_iff_expansion
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:24:55.356748+00:00
-- url     : https://prove2.me/submissions/4838da82-d18f-436b-92b2-0d8b9959886e

import Mathlib
import Definitions.hex_31.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemWachNIffExpansion
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_d1.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemWachNIffExpansionStatement
import Theorems.hex_1a.hex_67.Thm_GlobalTheory_NL_EvdR_exists_ev_dR
import Theorems.hex_42.hex_2f.Thm_GlobalTheory_NL_FullLevel_full_of_span
import Theorems.hex_b7.hex_40.Thm_GlobalTheory_NL_IoXQ_main
import Theorems.hex_cb.hex_b0.Thm_GlobalTheory_NL_LevInj_card_emb
import Theorems.hex_cb.hex_90.Thm_GlobalTheory_NL_LevInj_card_eq_rank
import Theorems.hex_ad.hex_56.Thm_GlobalTheory_NL_LevInj_coeff_smul_hahn
import Theorems.hex_39.hex_af.Thm_GlobalTheory_NL_LevInj_conv_C
import Theorems.hex_0c.hex_7e.Thm_GlobalTheory_NL_LevInj_conv_X_pow
import Theorems.hex_7d.hex_8c.Thm_GlobalTheory_NL_LevInj_conv_single
import Theorems.hex_58.hex_29.Thm_GlobalTheory_NL_LevInj_indep_of_span
import Theorems.hex_f7.hex_92.Thm_GlobalTheory_NL_LevInj_lift_smul
import Theorems.hex_74.hex_bd.Thm_GlobalTheory_NL_LevInj_rank_le
import Theorems.hex_9a.hex_3a.Thm_GlobalTheory_NL_N_basis
import Theorems.hex_a4.hex_14.Thm_GlobalTheory_NL_Points_points
import Theorems.hex_09.hex_b6.Thm_GlobalTheory_NL_WDiv_weierstrass_dense
import Theorems.hex_f7.hex_3c.Thm_GlobalTheory_NL_WachModulePoleQuotient_mem_N_iff_of_points
import Theorems.hex_08.hex_b5.Thm_GlobalTheory_NL_lev_at_root_of_unity
import Theorems.hex_65.hex_94.Thm_GlobalTheory_Per_LetterDim_finite_Dcris
import Theorems.hex_c1.hex_e6.Thm_GlobalTheory_Per_LetterDim_tied_letter_component_finrank
import Theorems.hex_12.hex_2a.Thm_GlobalTheory_T_wach_image_deRham_plus_component_level
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
noncomputable section
namespace GlobalTheory.NL.FullLevel
set_option maxHeartbeats 1600000
theorem full_lat : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; let E := ((F l).E K s LL h).tie; let C := Cm l; ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → ∀ (i : Let K) (ζ : ↥LL.1), IsPrimitiveRoot ζ (l ^ s) → Full (Di (HW l) h T i) (Lat C h T i ζ) := by
  intro D HW F Cm l _ K s LL h W E C T hT i ζ hζ
  obtain ⟨h1, h2, -, -, hc⟩ := Points.points D HW l K s LL h
  obtain ⟨τ, hτ⟩ := h1 i ζ hζ
  obtain ⟨-, -, ι, hι⟩ := h2 i ζ τ hτ
  obtain ⟨Ψ, -, hspan, hΨ⟩ := GlobalTheory.T.wach_image_deRham_plus_component_level D HW F Cm l K s LL h T hT i ζ τ ι hι
  obtain ⟨ev, hev, -, ht, -⟩ := EvdR.exists_ev_dR D l K LL s ι
  have := GlobalTheory.Per.LetterDim.finite_Dcris ((D.loc l).PD K) T.ρ hT
  have : Module.Finite ↥LL.1 ↥(Di (HW l) h T i) :=
    Module.Finite.of_injective (Submodule.inclusion (inf_le_left : Di (HW l) h T i ≤ Dcris _ T.ρ))
      (Submodule.inclusion_injective _)
  refine full_of_span ((D.loc l).PD K) T ι (Di (HW l) h T i)
    ((GlobalTheory.Per.LetterDim.tied_letter_component_finrank l _ _ (D.locT l) K LL T.V T.ρ).1 hc hT _)
    (ex C h T i ζ) (fun x k => (C.C K s LL h).tie.levB_mem T i ζ x k)
    (fun x => (C.C K s LL h).tie.levB_supp T i ζ x) (tS (D.loc l) s) ht ev hev Ψ (fun z hz => ?_) hΨ
  obtain ⟨m, b, x, -, hx⟩ := hspan z hz
  exact ⟨m, b, x, hx⟩
end GlobalTheory.NL.FullLevel
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace GlobalTheory.NL.LevInj
section Series
variable {L M : Type} [Field L] [AddCommGroup M] [Module L M]
theorem core {H A N : Type} [AddCommGroup H] [Module (PowerSeries L) H] [CommRing A] [AddCommGroup N]
    [Module A N] (c : H →+ (ℤ → M)) (hinj : Function.Injective c)
    (hc : ∀ (e : PowerSeries L) (y : H), c (e • y) = conv e (c y))
    (lev : A →+* PowerSeries L) (ex : N →+ (ℤ → M)) (Ex : N → H) (hEx : ∀ x, c (Ex x) = ex x)
    (hsm : ∀ a x, ex (a • x) = conv (lev a) (ex x))
    (D : Submodule L M) (hF : Full D (latSpan ex)) (r : ℕ) (hr : r ≤ Module.finrank L D)
    (nb : Module.Basis (Fin r) A N) :
    (∀ e : Fin r → PowerSeries L, ∑ j, conv (e j) (ex (nb j)) = 0 → e = 0) ∧
    (∀ f ∈ (latSpan ex : Submodule L (ℤ → M)), ∃ e : Fin r → PowerSeries L, f = ∑ j, conv (e j) (ex (nb j))) ∧
    ∀ (y : N) (k : ℕ), (∃ f ∈ (latSpan ex : Submodule L (ℤ → M)), ∀ j : ℤ, ex y j = f (j - k)) ↔
      ∀ j, nb.repr y j ∈ (Ideal.span {(PowerSeries.X : PowerSeries L) ^ k}).comap lev := by
  set u : Fin r → H := fun j => Ex (nb j) with hu
  have hsum : ∀ e : Fin r → PowerSeries L, c (∑ j, e j • u j) = ∑ j, conv (e j) (ex (nb j)) := by
    intro e
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hc, hEx]
  have hy : ∀ y, Ex y = ∑ j, lev (nb.repr y j) • u j := by
    intro y
    apply hinj
    rw [hsum, hEx]
    conv_lhs => rw [← nb.sum_repr y, map_sum]
    exact Finset.sum_congr rfl fun j _ => hsm _ _
  have h2 : ∀ f ∈ (latSpan ex : Submodule L (ℤ → M)), ∃ e : Fin r → PowerSeries L,
      f = c (∑ j, e j • u j) := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨e, x, rfl⟩ := hf
      refine ⟨fun j => e * lev (nb.repr x j), ?_⟩
      rw [← hEx, ← hc, hy, Finset.smul_sum]
      simp only [mul_smul]
    | zero => exact ⟨0, by simp⟩
    | add f g _ _ hf hg =>
      obtain ⟨e, rfl⟩ := hf
      obtain ⟨e', rfl⟩ := hg
      exact ⟨e + e', by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add]⟩
    | smul s f _ hf =>
      obtain ⟨e, rfl⟩ := hf
      refine ⟨fun j => PowerSeries.C s * e j, ?_⟩
      rw [← conv_C, ← hc, Finset.smul_sum]
      simp only [mul_smul]
  have hli : LinearIndependent (PowerSeries L) u := by
    obtain ⟨d, hd⟩ := exists_linearIndependent_of_le_finrank hr
    have hd' : LinearIndependent L (fun a => (d a : M)) := hd.map' D.subtype (Submodule.ker_subtype _)
    obtain ⟨m, hm⟩ := hF
    have hw : ∀ a, (Pi.single (m : ℤ) (d a : M) : ℤ → M) ∈ (latSpan ex : Submodule L (ℤ → M)) := by
      intro a
      refine hm _ (fun k => ?_) (fun k hk => Pi.single_eq_of_ne hk.ne _)
      by_cases hk : k = m
      · subst hk
        simp
      · rw [Pi.single_eq_of_ne hk]
        exact D.zero_mem
    choose E hE using fun a => h2 _ (hw a)
    refine indep_of_span u (fun a => ∑ j, E a j • u j) ?_ fun a =>
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    rw [Fintype.linearIndependent_iff]
    intro g hg a
    ext n
    have h1 := congrFun (congrArg c hg) ((m : ℤ) + n)
    rw [map_sum, map_zero, Finset.sum_apply] at h1
    simp only [hc, ← hE, conv_single, Pi.zero_apply] at h1
    simpa using Fintype.linearIndependent_iff.1 hd' _ h1 a
  refine ⟨fun e he => ?_, fun f hf => ?_, fun y k => ⟨?_, fun h => ?_⟩⟩
  · rw [← hsum] at he
    funext j
    exact Fintype.linearIndependent_iff.1 hli e (hinj (he.trans (map_zero c).symm)) j
  · obtain ⟨e, rfl⟩ := h2 f hf
    exact ⟨e, hsum e⟩
  · rintro ⟨f, hf, hk⟩ j
    obtain ⟨e, rfl⟩ := h2 f hf
    have h3 : Ex y = (PowerSeries.X : PowerSeries L) ^ k • ∑ j, e j • u j := by
      apply hinj
      funext j
      rw [hc, conv_X_pow, hEx, hk]
    rw [hy, Finset.smul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h3
    simp only [← mul_smul, ← sub_smul] at h3
    have h4 := Fintype.linearIndependent_iff.1 hli _ h3 j
    rw [Ideal.mem_comap, Ideal.mem_span_singleton]
    exact ⟨e j, sub_eq_zero.1 h4⟩
  · simp only [Ideal.mem_comap, Ideal.mem_span_singleton] at h
    choose e he using h
    refine ⟨c (∑ j, e j • u j), ?_, fun j => ?_⟩
    · rw [hsum]
      exact Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨e j, nb j, rfl⟩
    · refine Eq.trans ?_ (conv_X_pow (L := L) k _ j)
      rw [← hc, ← hEx, hy, Finset.smul_sum]
      simp only [he, mul_smul]
end Series
end GlobalTheory.NL.LevInj
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace GlobalTheory.NL.LevInj
section Series
variable {L M : Type} [Field L] [AddCommGroup M] [Module L M]
theorem core' {A N : Type} [CommRing A] [AddCommGroup N] [Module A N]
    (lev : A →+* PowerSeries L) (ex : N →+ (ℤ → M)) (hb : ∀ x, ∃ m : ℤ, ∀ k < m, ex x k = 0)
    (hsm : ∀ a x, ex (a • x) = conv (lev a) (ex x))
    (D : Submodule L M) (hF : Full D (latSpan ex)) (r : ℕ) (hr : r ≤ Module.finrank L D)
    (nb : Module.Basis (Fin r) A N) :
    (∀ e : Fin r → PowerSeries L, ∑ j, conv (e j) (ex (nb j)) = 0 → e = 0) ∧
    (∀ f ∈ (latSpan ex : Submodule L (ℤ → M)), ∃ e : Fin r → PowerSeries L, f = ∑ j, conv (e j) (ex (nb j))) ∧
    ∀ (y : N) (k : ℕ), (∃ f ∈ (latSpan ex : Submodule L (ℤ → M)), ∀ j : ℤ, ex y j = f (j - k)) ↔
      ∀ j, nb.repr y j ∈ (Ideal.span {(PowerSeries.X : PowerSeries L) ^ k}).comap lev := by
  letI : Module (PowerSeries L) (HahnModule ℤ L M) := Module.compHom _ (HahnSeries.ofPowerSeries ℤ L)
  let c : HahnModule ℤ L M →+ (ℤ → M) :=
    AddMonoidHom.mk' (fun y => ((HahnModule.of L).symm y).coeff) (fun _ _ => rfl)
  have hbd : ∀ x, BddBelow (Function.support (ex x)) := fun x => by
    obtain ⟨m, hm⟩ := hb x
    exact ⟨m, fun k hk => not_lt.1 fun h => hk (hm k h)⟩
  exact core c (fun a b h => (HahnModule.of L).symm.injective (HahnSeries.ext h))
    (fun e y => coeff_smul_hahn e y) lev ex
    (fun x => HahnModule.of L (HahnSeries.ofSuppBddBelow (ex x) (hbd x))) (fun _ => rfl) hsm D hF r hr nb
end Series
end GlobalTheory.NL.LevInj
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace GlobalTheory.NL.LevInj
theorem expansion_basis : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; let E := ((F l).E K s LL h).tie; let C := Cm l; ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → ∀ (i : Let K) (ζ : ↥LL.1), (∃ j : ℕ, IsPrimitiveRoot ζ (l ^ j)) → Full (Di (HW l) h T i) (Lat C h T i ζ) → (∀ (a : AA K LL) (x : ↥(W.N T)), ex C h T i ζ (a • x) = conv (W.lev i ζ a) (ex C h T i ζ x)) ∧ ∀ (r : ℕ) (nb : Module.Basis (Fin r) (AA K LL) ↥(W.N T)), (∀ e : Fin r → PowerSeries ↥LL.1, ∑ j, conv (e j) (ex C h T i ζ (nb j)) = 0 → e = 0) ∧ (∀ f ∈ Lat C h T i ζ, ∃ e : Fin r → PowerSeries ↥LL.1, f = ∑ j, conv (e j) (ex C h T i ζ (nb j))) ∧ ∀ (y : ↥(W.N T)) (k : ℕ), (∃ f ∈ Lat C h T i ζ, ∀ j : ℤ, ex C h T i ζ y j = f (j - k)) ↔ ∀ j, nb.repr y j ∈ van W i ζ k := by
  intro D HW F Cm l _ K s LL h W E C T hT i ζ _ hF
  have hsm : ∀ (a : AA K LL) (x : ↥(W.N T)), ex C h T i ζ (a • x) = conv (W.lev i ζ a) (ex C h T i ζ x) :=
    lift_smul W T i ζ _ ((C.C K s LL h).tie.levN_eq T i ζ)
  refine ⟨hsm, fun r nb => ?_⟩
  haveI := LL.2
  haveI : IsFractionRing ↥(OL LL) ↥LL.1 := integralClosure.isFractionRing_of_finite_extension ℚ_[l] ↥LL.1
  have hr : r ≤ Module.finrank ↥LL.1 ↥(Di (HW l) h T i) := by
    rw [card_eq_rank W T hT r nb,
      (GlobalTheory.Per.LetterDim.tied_letter_component_finrank l _ _ (D.locT l) K LL T.V T.ρ).1 (card_emb W) hT]
    exact rank_le T
  exact core' (levRing W i ζ) ((C.C K s LL h).tie.levB T i ζ) ((C.C K s LL h).tie.levB_supp T i ζ)
    hsm _ hF r hr nb
end GlobalTheory.NL.LevInj
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
namespace GlobalTheory.NL.WachModulePoleQuotient
set_option maxHeartbeats 1000000
theorem mem_N_iff_expansion : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; let C := Cm l; ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → ∀ (k : ℕ) (x : W.DD T) (hx : W.Q ^ k • x ∈ W.N T), x ∈ W.N T ↔ ∀ (i : Let K) (ζ : ↥LL.1), IsPrimitiveRoot ζ (l ^ s) → ∃ f ∈ Lat C h T i ζ, ∀ j : ℤ, ex C h T i ζ ⟨W.Q ^ k • x, hx⟩ j = f (j - k) := by
  intro D HW F Cm l _ K s LL h W C T hT k x hx
  obtain ⟨nb⟩ := GlobalTheory.NL.N_basis D HW F l K s LL h T hT
  refine mem_N_iff_of_points W T nb (fun i ζ => IsPrimitiveRoot ζ (l ^ s)) _ k x hx ?_ ?_ ?_ ?_
  · intro i ζ hζ
    exact ((GlobalTheory.NL.LevInj.expansion_basis D HW F Cm l K s LL h T hT i ζ ⟨s, hζ⟩
      (GlobalTheory.NL.FullLevel.full_lat D HW F Cm l K s LL h T hT i ζ hζ)).2 _ nb).2.2 _ k
  · intro i ζ hζ
    obtain ⟨⟨w, _, hw⟩, -⟩ := (GlobalTheory.NL.lev_at_root_of_unity D HW l K s LL h i ζ ⟨s, hζ⟩).2.2.2.1 hζ
    exact ⟨w, hw⟩
  · exact (GlobalTheory.NL.WDiv.weierstrass_dense D HW l K s LL h).1 k
  · have h0 := ((GlobalTheory.NL.IoXQ.main D HW F l K s LL h).2.2.2.2.2.2 0).2
    simpa using h0
end GlobalTheory.NL.WachModulePoleQuotient
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; let C := Cm l; ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → ∀ (k : ℕ) (x : W.DD T) (hx : W.Q ^ k • x ∈ W.N T), x ∈ W.N T ↔ ∀ (i : Let K) (ζ : ↥LL.1), IsPrimitiveRoot ζ (l ^ s) → ∃ f ∈ Lat C h T i ζ, ∀ j : ℤ, ex C h T i ζ ⟨W.Q ^ k • x, hx⟩ j = f (j - k) := by
  first | exact @GlobalTheory.NL.WachModulePoleQuotient.mem_N_iff_expansion | exact GlobalTheory.NL.WachModulePoleQuotient.mem_N_iff_expansion | (intros; apply GlobalTheory.NL.WachModulePoleQuotient.mem_N_iff_expansion <;> assumption)
