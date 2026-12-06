-- Prove2me | solution 1 for GlobalTheory.T.global_of_artin_reciprocity
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:19:31.830878+00:00
-- url     : https://prove2.me/submissions/a4b8f269-9b89-42a5-adb5-d490e03f2cba

import Mathlib
import Definitions.hex_29.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GlobalOfArtinReciprocity
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_98.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GlobalOfArtinReciprocityStatement
import Theorems.hex_e9.hex_4b.Thm_GlobalTheory_CutCore_del_ne_zero
import Theorems.hex_f9.hex_9c.Thm_GlobalTheory_CutCore_exists_fin_unr
import Theorems.hex_4d.hex_fc.Thm_GlobalTheory_CutCore_exists_length_quot
import Theorems.hex_1b.hex_a1.Thm_GlobalTheory_CutCore_lenCob_mono
import Theorems.hex_9d.hex_d1.Thm_GlobalTheory_CutCore_length_cocRho_le
import Theorems.hex_92.hex_24.Thm_GlobalTheory_CutCore_length_quot_eq_zero_iff
import Theorems.hex_39.hex_8b.Thm_GlobalTheory_CutCore_sum_fin_ite
import Theorems.hex_a9.hex_91.Thm_GlobalTheory_CutTrivIne_main
import Theorems.hex_52.hex_08.Thm_GlobalTheory_LenUnitPow_natCast_ne_zero
import Theorems.hex_74.hex_18.Thm_GlobalTheory_LenUnitPow_natCast_not_isUnit
import Theorems.hex_42.hex_2d.Thm_GlobalTheory_StepGlobalPf_atQ
import Theorems.hex_b6.hex_7d.Thm_GlobalTheory_StepGlobalPf_atS
import Theorems.hex_b4.hex_9e.Thm_GlobalTheory_StepGlobalPf_noChiOff
import Theorems.hex_3d.hex_0b.Thm_GlobalTheory_StepGlobalPf_unrOut
import Theorems.hex_18.hex_2b.Thm_GlobalTheory_T_cutCongruenceVal_eq_heckeValueIdealOffSupportVal
import Theorems.hex_04.hex_a4.Thm_GlobalTheory_T_finiteQuotientCocycleSpan_rho_char_le_cocycles
import Theorems.hex_21.hex_35.Thm_GlobalTheory_T_length_coboundaries_among_block_cocycles_le
import Theorems.hex_e4.hex_ca.Thm_GlobalTheory_T_length_cyclotomic_block_cocycles_le_sha
import Theorems.hex_3b.hex_35.Thm_GlobalTheory_T_length_heckeQuotient_le_cocycleSpan_determinant
import Theorems.hex_40.hex_f2.Thm_GlobalTheory_T_lengths_modulo_submodule_agree
import Theorems.hex_43.hex_cb.Thm_GlobalTheory_UnramHom_length_le_classNumber
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
namespace GlobalTheory.CutCore
variable {D : D7} (i : D.nd.Loc)
variable (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i) (Xs : Set (D.nd.X i))
  (S : IdempotentChoiceData D.nd i)
set_option maxHeartbeats 1000000
theorem length_cocChi_le (hA : GlobalTheory.Published.GlobalArtinReciprocity) (eχ : ℕ) (hr : GoodR D.nd i r) (hS : GoodCongruenceObjects D.nd r ρ π S) (hπ : π ∈ Xs)
    (hU : UnrOut i r Xs)
    (hSv : ∀ v ∈ D.nd.S i, (QuadAt i r Xs v ∧ IsUnit (D.nd.zeta i v - 1)) ∨ PolyAt i r Xs π v)
    (hQ : ∀ v ∈ D.nd.Q i, QuadAt i r Xs v) (c : Fin D.R.t)
    (hH : ∀ w (hw : w ∈ placesOver D.host.E (D.nd.l i)), HfChar i w hw)
    (hL : ∀ w (hw : w ∈ placesOver D.host.E (D.nd.l i)),
      LocBound i w hw r Xs (chiRatO D.nd i ((c : ℕ) + 1)) eχ) :
    Module.length (D.nd.O i) ↥(cocChi i r S Xs c) ≤
      (((placesOver D.host.E (D.nd.l i)).ncard * eχ : ℕ) : ℕ∞) * lenQ i ((D.nd.l i : ℕ) : D.nd.O i) +
        ((2 * lenQ i (del51 D.nd S S.π') + lenQ i ((D.nd.l i : ℕ) : D.nd.O i) *
            (if (c : ℕ) = 0 then ((padicValNat (D.nd.l i) (hE D.host) : ℕ) : ℕ∞)
              else Formalism.GaloisCohomology.shaLen (D.nd.ldat (D.nd.l i)) ((c : ℕ) : ℤ))) +
          ∑ q ∈ D.nd.Q i, lenQ i (D.nd.zeta i q - 1)) := by
  obtain ⟨C, hC, hfin, hunr, hlen⟩ := exists_fin_unr i r ρ π Xs S eχ hr hS hπ hU hSv hQ c hL
  refine hlen.trans (add_le_add le_rfl (add_le_add ?_ le_rfl))
  have hZ := hC.trans ((GlobalTheory.T.finiteQuotientCocycleSpan_rho_char_le_cocycles D i r ρ π Xs S hr hS hπ).2 c)
  by_cases hc : (c : ℕ) = 0
  · rw [if_pos hc]
    rw [hc, zero_add] at hZ hfin
    refine (GlobalTheory.UnramHom.length_le_classNumber hA D i C hZ fun v => ?_).trans le_add_self
    by_cases hv : v ∈ placesOver D.host.E (D.nd.l i)
    · exact GlobalTheory.CutTrivIne.main D i C v hv fun f hf => (hH v hv).2 (hfin f hf v hv)
    · exact hunr v hv
  · rw [if_neg hc]
    have h2 : 2 ≤ (c : ℕ) + 1 := by omega
    have ht : (c : ℕ) + 1 ≤ D.R.t := c.2
    have h := GlobalTheory.T.length_cyclotomic_block_cocycles_le_sha D i ((c : ℕ) + 1) C hZ h2 ht
      (fun f hf w hw => (hH w hw).1 _ (Finset.mem_Icc.mpr ⟨h2, ht⟩) (hfin f hf w hw)) hunr
    rw [Nat.add_sub_cancel] at h
    exact h.trans (add_le_add ((lenCob_mono i _ hC).trans
      ((GlobalTheory.T.length_coboundaries_among_block_cocycles_le D i r ρ π Xs S hr hS hπ).2 c)) le_rfl)
end GlobalTheory.CutCore
end
section
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
namespace GlobalTheory.CutCore
variable {D : D7} (i : D.nd.Loc)
variable (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i) (Xs : Set (D.nd.X i))
  (S : IdempotentChoiceData D.nd i)
set_option maxHeartbeats 1000000
theorem main : GlobalTheory.Published.GlobalArtinReciprocity → GlobalCore := by
  intro hA D i r ρ π Xs eρ eχ S hr hS hZ hπ hN hU hSv hQ hl hsel hsha
  classical
  obtain ⟨L, hL⟩ := exists_length_quot (GlobalTheory.LenUnitPow.natCast_ne_zero (D.nd.l i) (O := D.nd.O i))
  have hL0 : L ≠ 0 := by
    rintro rfl
    exact GlobalTheory.LenUnitPow.natCast_not_isUnit (D.nd.l i) (O := D.nd.O i) (length_quot_eq_zero_iff.mp hL)
  obtain ⟨d, hd⟩ := exists_length_quot (del_ne_zero i r ρ π S hS)
  obtain ⟨s, hs⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt hsel)
  have hz : ∀ q ∈ D.nd.Q i, lenQ i (D.nd.zeta i q - 1) = ((lenQ i (D.nd.zeta i q - 1)).toNat : ℕ∞) := by
    intro q hq
    obtain ⟨n, hn⟩ := exists_length_quot (sub_ne_zero.mpr (hQ q hq).2)
    rw [lenQ, hn, ENat.toNat_coe]
  set z : HeightOneSpectrum (𝓞 D.host.E) → ℕ := fun q => (lenQ i (D.nd.zeta i q - 1)).toNat with hzdef
  set g : ℕ → ℕ := fun e => (Formalism.GaloisCohomology.shaLen (D.nd.ldat (D.nd.l i)) (e : ℤ)).toNat with hg
  have hg' : ∀ e ∈ Finset.Ioo 0 D.R.t, Formalism.GaloisCohomology.shaLen (D.nd.ldat (D.nd.l i)) (e : ℤ) = (g e : ℕ∞) :=
    fun e he => (ENat.coe_toNat (hsha e he).ne).symm
  have ht : 0 < D.R.t := D.R.t_odd.pos
  set n := (placesOver D.host.E (D.nd.l i)).ncard with hn
  set h := padicValNat (D.nd.l i) (hE D.host) with hh
  have hρ := length_cocRho_le i r ρ π Xs S eρ hr hS hπ hU fun w hw => (hl w hw).2.1
  have hχ : ∀ c : Fin D.R.t, Module.length (D.nd.O i) ↥(cocChi i r S Xs c) ≤
      ((n * eχ * L + ((2 * d + L * (if (c : ℕ) = 0 then h else g c)) + ∑ q ∈ D.nd.Q i, z q) : ℕ) : ℕ∞) := by
    intro c
    refine (length_cocChi_le i r ρ π Xs S hA eχ hr hS hπ hU hSv (fun v hv => (hQ v hv).1) c
      (fun w hw => (hl w hw).1) fun w hw => (hl w hw).2.2 _
        (Finset.mem_Icc.mpr ⟨Nat.le_add_left _ _, c.2⟩)).trans (le_of_eq ?_)
    rw [Finset.sum_congr rfl hz, lenQ, lenQ, hL, hd]
    by_cases hc : (c : ℕ) = 0
    · rw [if_pos hc, if_pos hc]
      push_cast
      rfl
    · rw [if_neg hc, if_neg hc, hg' c (Finset.mem_Ioo.mpr ⟨Nat.pos_of_ne_zero hc, c.2⟩)]
      push_cast
      rfl
  rw [lenQ, lenQ, hL, hd, ← hs] at hρ
  have htot := (GlobalTheory.T.length_heckeQuotient_le_cocycleSpan_determinant D i r ρ π Xs S hr hS hπ hZ hN).trans
    (add_le_add hρ (Finset.sum_le_sum fun c _ => hχ c))
  rw [← Nat.cast_sum, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add] at htot
  have hnat := ENat.toNat_le_of_le_coe htot
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    ← Finset.mul_sum, sum_fin_ite ht] at hnat
  have hvd : D.nd.vdel i = (d : ℚ) / L := by
    rw [← hS.2.2.2.2.2.2.2.2.2.2.1.2.2.2, lenUnit, hL, hd, ENat.toNat_coe, ENat.toNat_coe]
  have hsp : Br.sPi D.loc D.nbr i ρ π = (s : ℚ) / L := by
    rw [Br.sPi, lenUnit, hL, ← hs, ENat.toNat_coe, ENat.toNat_coe]
  have hsh : ∑ e ∈ Finset.Ioo 0 D.R.t, (D.what₂.shaLen (D.nd.l i) e : ℚ) =
      ((∑ e ∈ Finset.Ioo 0 D.R.t, g e : ℕ) : ℚ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun e he =>
      D.nd.sha_eq _ e (Finset.mem_Ioo.mp he).1 (Finset.mem_Ioo.mp he).2 _ (hg' e he)
  have hzq : ∑ q ∈ D.nd.Q i,
      lenUnit (O := D.nd.O i) (D.nd.l i) (D.nd.O i ⧸ Ideal.span {D.nd.zeta i q - 1}) =
        ((∑ q ∈ D.nd.Q i, z q : ℕ) : ℚ) / L := by
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [lenUnit, hL, ENat.toNat_coe]
    rfl
  rw [hvd, hsp, hsh, hzq, vccOff, lenUnit, hL, ENat.toNat_coe]
  have hLq : (0 : ℚ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL0
  generalize (Module.length (D.nd.O i) (D.nd.O i ⧸ ccOff i Xs π)).toNat = a at hnat
  generalize ∑ e ∈ Finset.Ioo 0 D.R.t, g e = G at hnat
  generalize ∑ q ∈ D.nd.Q i, z q = Z at hnat
  have hq : (a : ℚ) ≤ _ := Nat.cast_le.mpr hnat
  rw [div_le_iff₀ hLq, Ranks.nV]
  push_cast at hq ⊢
  have hd0 : (0 : ℚ) ≤ ((D.R.r : ℚ) + D.R.t) * d := by positivity
  field_simp
  nlinarith [hq, hd0]
end GlobalTheory.CutCore
end
section
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass
namespace GlobalTheory.StepGlobalPf
variable {D : D7} (i : D.nd.Loc)
variable (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
set_option maxHeartbeats 1000000
theorem main : GlobalTheory.Published.GlobalArtinReciprocity → StepGlobal := by
  intro hA D i r ρ π Xs eρ eχ hr _ _ hG4 hG5 hG5x hG6 hDec _ _ hS hZ hπ hl hsel hsha
  obtain ⟨S, hS⟩ := hS
  rw [GlobalTheory.T.cutCongruenceVal_eq_heckeValueIdealOffSupportVal]
  exact GlobalTheory.CutCore.main hA D i r ρ π Xs eρ eχ S hr hS hZ hπ (noChiOff i r Xs hG6) (unrOut i r ρ π Xs hG4 hDec)
    (atS i r π Xs hG5 hG5x) (atQ i r Xs hG5 hG5x)
    (fun w hw => ⟨(hl w hw).1, (GlobalTheory.T.lengths_modulo_submodule_agree.2 D i w hw r Xs _ _ eρ).1 (hl w hw).2.1,
      fun c hc => (GlobalTheory.T.lengths_modulo_submodule_agree.2 D i w hw r Xs _ _ eχ).1 ((hl w hw).2.2 c hc)⟩) hsel hsha
end GlobalTheory.StepGlobalPf
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass
set_option maxHeartbeats 1000000
theorem solution : GlobalTheory.Published.GlobalArtinReciprocity → StepGlobal := by
  first | exact @GlobalTheory.StepGlobalPf.main | exact GlobalTheory.StepGlobalPf.main | (intros; apply GlobalTheory.StepGlobalPf.main <;> assumption)
