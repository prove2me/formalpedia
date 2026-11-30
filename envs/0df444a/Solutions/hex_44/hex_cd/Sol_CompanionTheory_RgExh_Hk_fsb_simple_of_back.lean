-- Prove2me | solution 1 for CompanionTheory.RgExh.Hk.fsb_simple_of_back
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:13:05.314121+00:00
-- url     : https://prove2.me/submissions/e9314bbe-7c1d-4236-a662-107b5379b382

import Definitions.hex_20.hex_25.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_HeckeAlgebraActions_BackStable
import Definitions.hex_c0.hex_b3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_InfinitesimalCharacterStatementStatement
import Definitions.hex_a4.hex_36.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_HeckeAlgebraActions_SimpleBackwardTransfer_FwdSimpleOfb
import Theorems.hex_a2.hex_55.Thm_CompanionTheory_RgExh_Hk_fsb_hasChar_inj
import Theorems.hex_42.hex_d8.Thm_CompanionTheory_RgExh_Hk_fsb_hasChar_surj
import Theorems.hex_22.hex_49.Thm_CompanionTheory_RgExh_Hk_fsb_tensVd_apply
import Theorems.hex_b4.hex_8f.Thm_CompanionTheory_RgExh_Hk_fsb_aeval_map
import Theorems.hex_e5.hex_7d.Thm_CompanionTheory_RgExh_Hk_fsb_gen_map
import Theorems.hex_64.hex_0a.Thm_GlobalTheory_CompanionTheory_RgExhHecke_StepCharPf_PolyFn_pow
import Theorems.hex_b7.hex_cd.Thm_GlobalTheory_CompanionTheory_RgExhHecke_StepCharPf_PolyFn_sub
import Theorems.hex_e6.hex_13.Thm_GlobalTheory_CompanionTheory_RgExhHecke_StepCharPf_Rs_ext
import Theorems.hex_d0.hex_c4.Thm_GlobalTheory_CompanionTheory_RgExhHecke_StepCharPf_Rs_pow
import Theorems.hex_21.hex_0e.Thm_GlobalTheory_CompanionTheory_RgExhHecke_StepCharPf_Rs_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Finset
namespace CompanionTheory.RgExh.Hk
open Formalism.REAL (GlRel qdet)
open ReciprocityTheory.ChartRestriction.DS.Lap.Capelli (tensVd eeVd)
variable {n : ℕ}
section maps
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
end maps
private theorem exists_mem_backSub_compLeft_eq_of_surjective (hD : DualFacts) (S Q : GMod n) (χ' : Fin n → ℂ) (s : Fin n) (z : ℂ)
    (hz : χ' s = z) (h1 : ∀ t, t ≠ s → χ' t ≠ z) (hS : HasChar S χ') (f : S.V →ₗ[ℂ] Q.V)
    (hs : Function.Surjective f) (hf : ∀ a b v, f (S.E a b v) = Q.E a b (f v)) (y : Fin n → Q.V)
    (hy : y ∈ backSub Q z) : ∃ x ∈ backSub S z, f.compLeft (Fin n) x = y := by
  obtain ⟨K, hK⟩ := (hD n S χ' hS).1
  have hP : Polynomial.aeval (omD S)
      ((List.ofFn fun t => (Polynomial.X - Polynomial.C (-χ' t - cn n))).prod ^ K) = 0 := by
    rw [map_pow, map_list_prod, List.map_ofFn]
    have hfun : (⇑(Polynomial.aeval (omD S)) ∘ fun t => Polynomial.X - Polynomial.C (-χ' t - cn n)) =
        fun t => omD S - (-χ' t - cn n) • 1 := by
      funext t
      rw [Function.comp_apply, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    rw [hfun]
    exact hK
  rw [List.prod_ofFn, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s), hz, mul_pow] at hP
  have hcop : IsCoprime (Polynomial.X - Polynomial.C (-z - cn n))
      (∏ t ∈ Finset.univ.erase s, (Polynomial.X - Polynomial.C (-χ' t - cn n))) := by
    apply IsCoprime.prod_right
    intro t ht
    apply Polynomial.isCoprime_X_sub_C_of_isUnit_sub
    apply Ne.isUnit
    intro h0
    apply h1 t (Finset.ne_of_mem_erase ht)
    linear_combination h0
  generalize (∏ t ∈ Finset.univ.erase s, (Polynomial.X - Polynomial.C (-χ' t - cn n))) = R at hP hcop
  have hy' := hy
  rw [backSub, Module.End.mem_maxGenEigenspace] at hy'
  obtain ⟨k, hk⟩ := hy'
  obtain ⟨A', B', hAB⟩ := hcop.pow (m := k) (n := K)
  choose x0 hx0 using fun d => hs (y d)
  have hx0' : f.compLeft (Fin n) x0 = y := by
    funext d
    rw [LinearMap.compLeft_apply, Function.comp_apply, hx0]
  refine ⟨Polynomial.aeval (omD S) (B' * R ^ K) x0, ?_, ?_⟩
  · rw [backSub, Module.End.mem_maxGenEigenspace]
    refine ⟨K, ?_⟩
    have e1 : (omD S - (-z - cn n) • 1) ^ K =
        Polynomial.aeval (omD S) ((Polynomial.X - Polynomial.C (-z - cn n)) ^ K) := by
      rw [map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    rw [e1, ← Module.End.mul_apply, ← map_mul,
      show (Polynomial.X - Polynomial.C (-z - cn n)) ^ K * (B' * R ^ K) =
        B' * ((Polynomial.X - Polynomial.C (-z - cn n)) ^ K * R ^ K) by ring,
      map_mul, hP, mul_zero, LinearMap.zero_apply]
  · rw [fsb_aeval_map S Q f hf, hx0']
    have e3 : Polynomial.aeval (omD Q) ((Polynomial.X - Polynomial.C (-z - cn n)) ^ k) y = 0 := by
      have e4 : Polynomial.aeval (omD Q) ((Polynomial.X - Polynomial.C (-z - cn n)) ^ k) =
          (omD Q - (-z - cn n) • 1) ^ k := by
        rw [map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
      rw [e4]
      exact hk
    calc Polynomial.aeval (omD Q) (B' * R ^ K) y
        = Polynomial.aeval (omD Q) (A' * (Polynomial.X - Polynomial.C (-z - cn n)) ^ k + B' * R ^ K) y := by
          rw [map_add, LinearMap.add_apply,
            map_mul (Polynomial.aeval (omD Q)) A' ((Polynomial.X - Polynomial.C (-z - cn n)) ^ k),
            Module.End.mul_apply, e3, map_zero, zero_add]
      _ = y := by rw [hAB, map_one, Module.End.one_apply]
private theorem apply_mem_of_mem_backSub_of_iso_simple (hD : DualFacts) (X S : GMod n) (χ' : Fin n → ℂ) (s : Fin n) (z : ℂ)
    (hz : χ' s = z) (hX : IsSimple X) (hS : HasChar S χ') (h2 : ∀ r, χ' r ≠ z - 1)
    (hB : ∀ a b, ∀ x ∈ backSub S z, (tensD S).E a b x ∈ backSub S z)
    (hI : Iso (back S z hB) X) (Z : Submodule ℂ S.V) (hZ : ∀ a b, ∀ x ∈ Z, S.E a b x ∈ Z) (hZb : Z ≠ ⊥) :
    ∀ g ∈ backSub S z, ∀ d, g d ∈ Z := by
  obtain ⟨e, he⟩ := hI
  have hZc : HasChar (S.sub Z hZ) χ' :=
    fsb_hasChar_inj (S.sub Z hZ) S Z.subtype (fun a b v => rfl) Z.injective_subtype χ' hS
  haveI : Nontrivial (S.sub Z hZ).V := Submodule.nontrivial_iff_ne_bot.mpr hZb
  have hne := (hD n (S.sub Z hZ) χ' hZc).2.2 s inferInstance (fun r => by rw [hz]; exact h2 r)
  rw [hz] at hne
  obtain ⟨g0, hg0, hg0ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hmem : Z.subtype.compLeft (Fin n) g0 ∈ backSub S z :=
    fsb_gen_map (S.sub Z hZ) S Z.subtype (fun a b v => rfl) _ g0 hg0
  let W : Submodule ℂ ↥(backSub S z) := (Submodule.pi Set.univ fun _ => Z).comap (backSub S z).subtype
  have hWmem : ∀ x : ↥(backSub S z), x ∈ W ↔ ∀ d, (x : Fin n → S.V) d ∈ Z := by
    intro x
    simp only [W, Submodule.mem_comap, Submodule.mem_pi, Set.mem_univ, true_implies, Submodule.subtype_apply]
  have hWinv : ∀ a b, ∀ x ∈ W, (back S z hB).E a b x ∈ W := by
    intro a b x hx
    have hx : ∀ d, (x : Fin n → S.V) d ∈ Z := (hWmem x).mp hx
    refine (hWmem ((back S z hB).E a b x)).mpr fun d => ?_
    show (tensVd S.E a b (x : Fin n → S.V)) d ∈ Z
    rw [fsb_tensVd_apply S a b]
    split_ifs
    · exact Z.sub_mem (hZ a b _ (hx d)) (hx a)
    · simpa using hZ a b _ (hx d)
  let W' : Submodule ℂ X.V := W.comap (e.symm : X.V →ₗ[ℂ] (back S z hB).V)
  have hW'mem : ∀ x : X.V, x ∈ W' ↔ e.symm x ∈ W := fun x => Iff.rfl
  have key : ∀ a b (x : X.V), e.symm (X.E a b x) = (back S z hB).E a b (e.symm x) := by
    intro a b x
    apply e.injective
    rw [he, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have hW'inv : ∀ a b, ∀ x ∈ W', X.E a b x ∈ W' := by
    intro a b x hx
    rw [hW'mem, key]
    exact hWinv a b _ hx
  rcases hX.2 W' hW'inv with h | h
  · exfalso
    apply hg0ne
    have hw : (⟨_, hmem⟩ : ↥(backSub S z)) ∈ W := by
      rw [hWmem]
      intro d
      exact (g0 d).2
    have hw' : e ⟨_, hmem⟩ ∈ W' :=
      (hW'mem _).mpr (Eq.mpr (congrArg (fun x => x ∈ W) (e.symm_apply_apply _)) hw)
    rw [h, Submodule.mem_bot] at hw'
    have hw0 : (⟨_, hmem⟩ : ↥(backSub S z)) = 0 := e.injective (hw'.trans (map_zero e).symm)
    funext d
    apply Subtype.ext
    exact congrFun (congrArg Subtype.val hw0) d
  · intro g hg d
    have hw' : e ⟨g, hg⟩ ∈ W' := by rw [h]; trivial
    have hw2 : (⟨g, hg⟩ : ↥(backSub S z)) ∈ W :=
      Eq.mp (congrArg (fun x => x ∈ W) (e.symm_apply_apply ⟨g, hg⟩)) ((hW'mem _).mp hw')
    exact (hWmem ⟨g, hg⟩).mp hw2 d
end CompanionTheory.RgExh.Hk
end
end

set_option autoImplicit false
noncomputable section
open Finset
open CompanionTheory CompanionTheory.RgExh CompanionTheory.RgExh.Hk
open Formalism.REAL (GlRel qdet)
open ReciprocityTheory.ChartRestriction.DS.Lap.Capelli (tensVd eeVd)
variable {n : ℕ}
namespace CompanionTheory.RgExh.Hk
theorem _root_.solution (hD : DualFacts) (X S : GMod n) (χ' : Fin n → ℂ) (s : Fin n) (z : ℂ) (hz : χ' s = z)
    (hX : IsSimple X) (hS : HasChar S χ') (h1 : ∀ t, t ≠ s → χ' t ≠ z) (h2 : ∀ r, χ' r ≠ z - 1)
    (hB : ∀ a b, ∀ x ∈ backSub S z, (tensD S).E a b x ∈ backSub S z)
    (hI : Iso (back S z hB) X) : IsSimple S := by
  haveI hnt : Nontrivial ↥(backSub S z) := by
    obtain ⟨e, -⟩ := hI
    haveI := hX.1
    exact e.symm.injective.nontrivial
  refine ⟨?_, fun Z hZ => ?_⟩
  · obtain ⟨⟨g, hg⟩, hne⟩ := exists_ne (0 : ↥(backSub S z))
    have hg0 : g ≠ 0 := fun h0 => hne (Subtype.ext h0)
    obtain ⟨d, hd⟩ := Function.ne_iff.mp hg0
    exact ⟨⟨g d, 0, hd⟩⟩
  · by_cases hZb : Z = ⊥
    · exact Or.inl hZb
    · right
      by_contra hZt
      have hA := apply_mem_of_mem_backSub_of_iso_simple hD X S χ' s z hz hX hS h2 hB hI Z hZ hZb
      have hQc : HasChar (fsbQuot S Z hZ) χ' :=
        fsb_hasChar_surj S (fsbQuot S Z hZ) Z.mkQ (fun a b v => rfl) (Submodule.mkQ_surjective Z) χ' hS
      obtain ⟨v, -, hv⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hZt)
      haveI : Nontrivial (fsbQuot S Z hZ).V :=
        ⟨⟨Submodule.Quotient.mk v, 0, fun h0 => hv ((Submodule.Quotient.mk_eq_zero Z).mp h0)⟩⟩
      have hne := (hD n (fsbQuot S Z hZ) χ' hQc).2.2 s inferInstance (fun r => by rw [hz]; exact h2 r)
      rw [hz] at hne
      obtain ⟨y, hy, hyne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      obtain ⟨x, hx, hxy⟩ := exists_mem_backSub_compLeft_eq_of_surjective hD S (fsbQuot S Z hZ) χ' s z hz h1 hS Z.mkQ
        (Submodule.mkQ_surjective Z) (fun a b v => rfl) y hy
      apply hyne
      rw [← hxy]
      funext d
      show Z.mkQ (x d) = 0
      exact (Submodule.Quotient.mk_eq_zero Z).mpr (hA x hx d)
end CompanionTheory.RgExh.Hk
