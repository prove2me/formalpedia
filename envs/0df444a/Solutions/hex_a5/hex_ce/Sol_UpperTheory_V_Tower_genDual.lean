-- Prove2me | solution 1 for UpperTheory.V.Tower.genDual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:38:12.642323+00:00
-- url     : https://prove2.me/submissions/0a262c98-b864-442d-9377-0f9c3a77dc23

import Mathlib
import Definitions.hex_bc.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_XTwApplyApply
import Definitions.hex_42.hex_76.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_nakayama
import Definitions.hex_e0.hex_87.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_CokLen
import Definitions.hex_ab.hex_f3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_CokerDual
import Definitions.hex_6e.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_GenDual
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_6a.hex_40.Thm_P2M_UpperTheory_V_abelian__nakayama_9eaafcd1b9e3
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_5c.hex_9f.Thm_UpperTheory_V_PropA_cokL
import Theorems.hex_13.hex_5f.Thm_UpperTheory_V_Tower_cokerDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d


section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Tower
private theorem span_of_length_le {A : Type} [CommRing A] (n : ℕ) :
    ∀ (V : Type) [AddCommGroup V] [Module A V], Module.length A V ≤ n →
      ∃ s : Fin n → V, Submodule.span A (Set.range s) = ⊤ := by
  induction n with
  | zero =>
    intro V _ _ h
    have h0 : Module.length A V = 0 := by simpa using h
    have : Subsingleton V := Module.length_eq_zero_iff.1 h0
    exact ⟨fun _ => 0, Subsingleton.elim _ _⟩
  | succ n ih =>
    intro V _ _ h
    rcases subsingleton_or_nontrivial V with hV | hV
    · exact ⟨fun _ => 0, Subsingleton.elim _ _⟩
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    set P : Submodule A V := Submodule.span A {v} with hP
    have hadd : Module.length A V = Module.length A P + Module.length A (V ⧸ P) :=
      Module.length_eq_add_of_exact P.subtype P.mkQ P.injective_subtype P.mkQ_surjective
        (LinearMap.exact_subtype_mkQ P)
    have hP1 : 1 ≤ Module.length A P := by
      rw [Order.one_le_iff_ne_zero, Ne, Module.length_eq_zero_iff]
      intro hs
      exact hv (congrArg Subtype.val (Subsingleton.elim
        (⟨v, Submodule.mem_span_singleton_self v⟩ : P) 0))
    have hq : Module.length A (V ⧸ P) ≤ n := by
      have h2 : Module.length A (V ⧸ P) + 1 ≤ (n : ℕ∞) + 1 := by
        calc Module.length A (V ⧸ P) + 1 ≤ Module.length A (V ⧸ P) + Module.length A P := by gcongr
          _ = Module.length A V := by rw [hadd, add_comm]
          _ ≤ (n : ℕ∞) + 1 := by simpa using h
      exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 h2
    obtain ⟨t, ht⟩ := ih (V ⧸ P) hq
    choose s hs using fun i => P.mkQ_surjective (t i)
    refine ⟨Fin.cons v s, ?_⟩
    rw [Fin.range_cons, Submodule.span_insert, ← hP, ← Submodule.map_mkQ_eq_top, Submodule.map_span,
      ← Set.range_comp, ← ht]
    congr 2
    exact funext hs
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Tower
namespace UpperTheory.V.Tower
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (M : Type) [AddCommGroup M] [Module ℤ_[l] M] (R : ℕ), (∀ m : M, ∃ r : ℕ, (l : ℤ_[l]) ^ r • m = 0) →
        (GenLE ℤ_[l] (M →ₗ[ℤ_[l]] QZ l) R ↔ Module.length ℤ_[l] (Submodule.torsionBy ℤ_[l] M (l : ℤ_[l])) ≤ R) := by
  intro l _ M _ _ R hM
  have hc := UpperTheory.V.Tower.cokerDual l M ((l : ℤ_[l]) • (1 : Module.End ℤ_[l] M))
    ((l : ℤ_[l]) • (1 : Module.End ℤ_[l] (M →ₗ[ℤ_[l]] QZ l))) (fun x φ => by simp)
  have hk : LinearMap.ker ((l : ℤ_[l]) • (1 : Module.End ℤ_[l] M))
      = Submodule.torsionBy ℤ_[l] M (l : ℤ_[l]) := by
    ext m; simp
  rw [hk] at hc
  rw [← hc]
  constructor
  · intro h
    exact UpperTheory.V.PropA.cokL l _ R h
  · intro h
    set I : Ideal ℤ_[l] := Ideal.span {(l : ℤ_[l])} with hI
    haveI : IsPrecomplete I ℤ_[l] := by
      rw [hI, ← PadicInt.maximalIdeal_eq_span_p]
      infer_instance
    haveI : IsHausdorff I (M →ₗ[ℤ_[l]] QZ l) := by
      refine ⟨fun x hx => LinearMap.ext fun m => ?_⟩
      obtain ⟨r, hr⟩ := hM m
      have h1 := hx r
      rw [SModEq.zero, hI, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
        Submodule.mem_smul_pointwise_iff_exists] at h1
      obtain ⟨y, -, rfl⟩ := h1
      rw [LinearMap.smul_apply, ← map_smul, hr, map_zero, LinearMap.zero_apply]
    set N : Submodule ℤ_[l] (M →ₗ[ℤ_[l]] QZ l) :=
      LinearMap.range ((l : ℤ_[l]) • (1 : Module.End ℤ_[l] (M →ₗ[ℤ_[l]] QZ l))) with hN
    have hNI : N = I • (⊤ : Submodule ℤ_[l] (M →ₗ[ℤ_[l]] QZ l)) := by
      ext x
      rw [hI, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists, hN]
      simp
    obtain ⟨t, ht⟩ := span_of_length_le R ((M →ₗ[ℤ_[l]] QZ l) ⧸ N) h
    choose s hs using fun i => N.mkQ_surjective (t i)
    have h2 : Submodule.span ℤ_[l] (Set.range s) = ⊤ := by
      refine (UpperTheory.V.abelian₂.nakayama ℤ_[l] I _).1 R s ?_
      rw [← hNI, sup_comm, ← Submodule.map_mkQ_eq_top, Submodule.map_span, ← Set.range_comp, ← ht]
      congr 2
      exact funext hs
    refine ⟨Fintype.linearCombination ℤ_[l] s, ?_⟩
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, h2]
end UpperTheory.V.Tower
