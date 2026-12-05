-- Prove2me | solution 1 for GlobalTheory.T.wachLattice_expansions_std_below_level
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:26:28.022575+00:00
-- url     : https://prove2.me/submissions/09e8724c-640d-4d30-ac0b-06081f4ceb37

import Mathlib
import Definitions.hex_bd.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeExpansionsStdBelowLevel
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_8c.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeExpansionsStdBelowLevelStatement
import Theorems.hex_18.hex_3c.Thm_GlobalTheory_ExpImage_EmbFil_emb_mem_fil_zero
import Theorems.hex_36.hex_1d.Thm_GlobalTheory_NL_AtZero_lower
import Theorems.hex_70.hex_f5.Thm_GlobalTheory_NL_AtZero_std_of_lower
import Theorems.hex_1a.hex_67.Thm_GlobalTheory_NL_EvdR_exists_ev_dR
import Theorems.hex_42.hex_2f.Thm_GlobalTheory_NL_FullLevel_full_of_span
import Theorems.hex_b7.hex_40.Thm_GlobalTheory_NL_IoXQ_main
import Theorems.hex_c7.hex_3b.Thm_GlobalTheory_NL_LatLow_std_step
import Theorems.hex_85.hex_30.Thm_GlobalTheory_NL_Model_ex_smul
import Theorems.hex_54.hex_ba.Thm_GlobalTheory_NL_PerS_core
import Theorems.hex_a4.hex_14.Thm_GlobalTheory_NL_Points_points
import Theorems.hex_36.hex_39.Thm_GlobalTheory_NL_SandArb_sandwich
import Theorems.hex_65.hex_94.Thm_GlobalTheory_Per_LetterDim_finite_Dcris
import Theorems.hex_c1.hex_e6.Thm_GlobalTheory_Per_LetterDim_tied_letter_component_finrank
import Theorems.hex_17.hex_ee.Thm_GlobalTheory_T_crystallineFrobenius_bijOn_letters_directSum
import Theorems.hex_c9.hex_85.Thm_GlobalTheory_T_wachExpansionLattice_full_descends
import Theorems.hex_12.hex_2f.Thm_GlobalTheory_T_wachExpansionLattice_graded_of_level_le
import Theorems.hex_46.hex_58.Thm_GlobalTheory_T_wachLevel_expansion_at_root_of_unity
import Theorems.hex_bc.hex_0f.Thm_GlobalTheory_exists_isPt_primitiveRoot
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
noncomputable section
namespace GlobalTheory.NL.AtZero
section Series
variable {L M ι : Type} [Field L] [AddCommGroup M] [Module L M]
theorem uniform_supp {A N : Type} [CommRing A] [AddCommGroup N] [Module A N] [Module.Finite A N]
    (ex : N →+ ℤ → M) (lev : A → PowerSeries L) (hs : ∀ x, ∃ m : ℤ, ∀ k < m, ex x k = 0)
    (hsm : ∀ a x, ex (a • x) = conv (lev a) (ex x)) : ∃ m₀ : ℤ, ∀ x, ∀ k < m₀, ex x k = 0 := by
  obtain ⟨s, hsp⟩ := Module.Finite.fg_top (R := A) (M := N)
  choose m hm using hs
  obtain ⟨b, hb⟩ := (s.finite_toSet.image m).bddBelow
  refine ⟨b, fun x => ?_⟩
  have hx : x ∈ Submodule.span A (s : Set N) := hsp ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx => exact fun k hk => hm x k (lt_of_lt_of_le hk (hb ⟨x, hx, rfl⟩))
  | zero => intro k _; simp
  | add x y _ _ hx hy => intro k hk; simp [hx k hk, hy k hk]
  | smul a x _ hx =>
    intro k hk
    rw [hsm]
    apply finsum_eq_zero_of_forall_eq_zero
    intro j
    rw [hx _ (by omega), smul_zero]
end Series
end GlobalTheory.NL.AtZero
end
end
section
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
namespace GlobalTheory.NL.PerS
set_option synthInstance.maxHeartbeats 200000
theorem image : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; let E := ((F l).E K s LL h).tie; let C := Cm l; ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → ∀ (i : Let K) (ζ : ↥LL.1) τ ι, Comp (HW l) h i ζ τ ι → ∃ Ψ : ↥(W.N T) → T.V ⊗[ℚ_[l]] (D.loc l).R.BdR, (∀ x, Ψ x ∈ FilV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) 0) ∧ (∀ z ∈ FilV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) 0, ∃ (m : ℕ) (b : Fin m → (D.loc l).R.BdR) (x : Fin m → ↥(W.N T)), (∀ j, b j ∈ ((D.loc l).PD K).Fil 0) ∧ z - ∑ j, mulVR T (b j) (Ψ (x j)) ∈ compKer T ι) ∧ ∀ (x : ↥(W.N T)) (a : ℕ), (∀ r : ℤ, r < -(a : ℤ) → ex C h T i ζ x r = 0) → ∃ c : ℤ, ∀ M : ℕ, mulVR T (tS (D.loc l) s ^ a) (Ψ x) - ∑ r ∈ Finset.range M, mulVR T (tS (D.loc l) s ^ r) (ιV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) (ex C h T i ζ x ((r : ℤ) - (a : ℤ)))) ∈ compKer T ι ⊔ FilV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) ((M : ℤ) - c) := by
  intro D HW F Cm l _ K s LL h W E C T hT i ζ τ ι hcomp
  obtain ⟨m, hS1, hS2⟩ := GlobalTheory.NL.SandArb.sandwich D HW F l K s LL h T hT
  obtain ⟨hX, -, hinj, -⟩ := GlobalTheory.NL.IoXQ.main D HW F l K s LL h
  have hι0 : ∀ c, ι c ∈ ((D.loc l).PD (Formalism.MainNotions.LocalSituation.botExt l)).Fil 0 := fun c =>
    GlobalTheory.ExpImage.EmbFil.emb_mem_fil_zero l (D.loc l) (D.locA l) (D.locT l) LL ι c
  have hι : ∀ c, ι c ∈ ((D.loc l).PD K).Fil 0 := fun c =>
    (Set.ext_iff.1 ((D.loc l).PD_Fil (Formalism.MainNotions.LocalSituation.botExt l) K 0) (ι c)).1 (hι0 c)
  exact core (Cm l) h T hT i ζ τ ι hcomp hι m hinj _ (congrArg (fun z => inclR LL z ^ m) hX) hS1 hS2
end GlobalTheory.NL.PerS
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.wach_image_deRham_plus_component_level : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; let E := ((F l).E K s LL h).tie; let C := Cm l; ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → ∀ (i : Let K) (ζ : ↥LL.1) τ ι, Comp (HW l) h i ζ τ ι → ∃ Ψ : ↥(W.N T) → T.V ⊗[ℚ_[l]] (D.loc l).R.BdR, (∀ x, Ψ x ∈ FilV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) 0) ∧ (∀ z ∈ FilV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) 0, ∃ (m : ℕ) (b : Fin m → (D.loc l).R.BdR) (x : Fin m → ↥(W.N T)), (∀ j, b j ∈ ((D.loc l).PD K).Fil 0) ∧ z - ∑ j, mulVR T (b j) (Ψ (x j)) ∈ compKer T ι) ∧ ∀ (x : ↥(W.N T)) (a : ℕ), (∀ r : ℤ, r < -(a : ℤ) → ex C h T i ζ x r = 0) → ∃ c : ℤ, ∀ M : ℕ, mulVR T (tS (D.loc l) s ^ a) (Ψ x) - ∑ r ∈ Finset.range M, mulVR T (tS (D.loc l) s ^ r) (ιV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) (ex C h T i ζ x ((r : ℤ) - (a : ℤ)))) ∈ compKer T ι ⊔ FilV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) ((M : ℤ) - c) := by
  first | exact @GlobalTheory.NL.PerS.image | exact GlobalTheory.NL.PerS.image | (intros; apply GlobalTheory.NL.PerS.image <;> assumption)
end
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
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.wach_expansions_span_full_lattice : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; let E := ((F l).E K s LL h).tie; let C := Cm l; ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → ∀ (i : Let K) (ζ : ↥LL.1), IsPrimitiveRoot ζ (l ^ s) → Full (Di (HW l) h T i) (Lat C h T i ζ) := by
  first | exact @GlobalTheory.NL.FullLevel.full_lat | exact GlobalTheory.NL.FullLevel.full_lat | (intros; apply GlobalTheory.NL.FullLevel.full_lat <;> assumption)
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
noncomputable section
namespace GlobalTheory.NL.AtZero
theorem lat_one_std : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; let E := ((F l).E K s LL h).tie; let C := Cm l; ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → ∀ i : Let K, Std (Di (HW l) h T i) (Lat C h T i 1) := by
  intro D HW F Cm l _ K s LL h W E C T hT i
  have down : ∀ (n : ℕ) (i : Let K) (ζ : ↥LL.1), IsPrimitiveRoot ζ (l ^ n) →
      Full (Di (HW l) h T (i + n)) (Lat C h T (i + n) ζ) → Full (Di (HW l) h T i) (Lat C h T i 1) := by
    intro n
    induction n with
    | zero =>
      intro i ζ hζ hF
      obtain rfl : ζ = 1 := by simpa using hζ
      simpa using hF
    | succ n ih =>
      intro i ζ hζ hF
      have h1 := GlobalTheory.T.wachExpansionLattice_full_descends D HW F Cm l K s LL h T hT _ ζ ⟨_, hζ⟩ hF
      have e : i + ((n + 1 : ℕ) : Let K) - 1 = i + n := by push_cast; ring
      rw [e] at h1
      exact ih i (ζ ^ l) (hζ.pow (pow_pos (Fact.out : l.Prime).pos _) (pow_succ' l n)) h1
  obtain ⟨ζ, -, -, hζ⟩ := GlobalTheory.exists_isPt_primitiveRoot (HW l) h i
  have hF := down s i ζ hζ (GlobalTheory.T.wach_expansions_span_full_lattice D HW F Cm l K s LL h T hT _ ζ hζ)
  have hG := GlobalTheory.T.wachExpansionLattice_graded_of_level_le D HW F Cm l K s LL h T hT i 1 (one_pow _) hF
  haveI : Module.Finite (AA K LL) ↥(W.N T) := Module.Finite.iff_fg.2 (W.N_fg T)
  obtain ⟨m₀, hm₀⟩ := uniform_supp ((C.C K s LL h).tie.levB T i 1) (W.lev i 1)
    ((C.C K s LL h).tie.levB_supp T i 1) (Model.ex_smul C h T i 1)
  exact std_of_lower (ex C h T i 1) _ (fun x k => (C.C K s LL h).tie.levB_mem T i 1 x k) m₀ hm₀
    (lower C h T hT i) hF hG
end GlobalTheory.NL.AtZero
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.wach_lattice_eq_std_powerSeries_at_zero : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; let E := ((F l).E K s LL h).tie; let C := Cm l; ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → ∀ i : Let K, Std (Di (HW l) h T i) (Lat C h T i 1) := by
  first | exact @GlobalTheory.NL.AtZero.lat_one_std | exact GlobalTheory.NL.AtZero.lat_one_std | (intros; apply GlobalTheory.NL.AtZero.lat_one_std <;> assumption)
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL GlobalTheory.NL.Model
noncomputable section
namespace GlobalTheory.NL.LatLow
set_option maxHeartbeats 2000000
theorem lat_low : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; let E := ((F l).E K s LL h).tie; let C := Cm l; ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → ∀ (i : Let K) (ζ : ↥LL.1), ζ ^ (l ^ (s - 1)) = 1 → Std (Di (HW l) h T i) (Lat C h T i ζ) := by
  intro D HW F Cm l hl K s LL h W E C T hT
  have hp : ((D.loc l).PD K).p = l := (D.loc l).PD_p K
  have main : ∀ (j : ℕ) (i : Let K) (ζ : ↥LL.1), ζ ^ (l ^ j) = 1 → ζ ^ (l ^ (s - 1)) = 1 →
      Std (Di (HW l) h T i) (Lat C h T i ζ) := by
    intro j
    induction j with
    | zero =>
      intro i ζ h1 _
      obtain rfl : ζ = 1 := by simpa using h1
      exact GlobalTheory.T.wach_lattice_eq_std_powerSeries_at_zero D HW F Cm l K s LL h T hT i
    | succ j ih =>
      intro i ζ h1 h2
      have hprim : ∃ j : ℕ, IsPrimitiveRoot ζ (l ^ j) := by
        obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow hl.out).1 (orderOf_dvd_of_pow_eq_one h1)
        exact ⟨r, hr ▸ IsPrimitiveRoot.orderOf ζ⟩
      have ih' := ih (i - 1) (ζ ^ l) (by rw [← pow_mul, ← pow_succ', h1])
        (by rw [← pow_mul, mul_comm, pow_mul, h2, one_pow])
      have hQ : IsUnit (W.lev i ζ W.Q) :=
        ((GlobalTheory.T.wachLevel_expansion_at_root_of_unity D HW l K s LL h i ζ hprim).2.2.1 h2).2
      have hΦ := (GlobalTheory.T.crystallineFrobenius_bijOn_letters_directSum D HW l K s LL h T hT).1 i
      have hc : (l : ↥LL.1) ≠ 0 := Nat.cast_ne_zero.2 hl.out.ne_zero
      refine std_step (W.N T) (W.φD T) W.Q (MonoidHomClass.toMonoidHom (W.lev i ζ)) hQ
        ((C.C K s LL h).tie.levB T i ζ) ((C.C K s LL h).tie.levB T (i - 1) (ζ ^ l))
        (Di (HW l) h T i) (Di (HW l) h T (i - 1)) (l : ↥LL.1) hc _ hΦ
        ((C.C K s LL h).tie.levB_mem T i ζ) ((C.C K s LL h).tie.levB_supp T i ζ)
        (ex_smul C h T i ζ) (W.N_φ T) (W.N_φinv T) ?_ ih'
      intro x m hx
      funext k
      have := (C.C K s LL h).tie.levB_φ T hT i ζ (by rw [hp]; exact hprim) x m hx k
      rw [hp] at this
      exact this
  intro i ζ hζ
  exact main (s - 1) i ζ hζ hζ
end GlobalTheory.NL.LatLow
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; let E := ((F l).E K s LL h).tie; let C := Cm l; ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → ∀ (i : Let K) (ζ : ↥LL.1), ζ ^ (l ^ (s - 1)) = 1 → Std (Di (HW l) h T i) (Lat C h T i ζ) := by
  first | exact @GlobalTheory.NL.LatLow.lat_low | exact GlobalTheory.NL.LatLow.lat_low | (intros; apply GlobalTheory.NL.LatLow.lat_low <;> assumption)
