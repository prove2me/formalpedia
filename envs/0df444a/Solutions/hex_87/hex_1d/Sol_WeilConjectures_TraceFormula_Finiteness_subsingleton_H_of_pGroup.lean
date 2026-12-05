-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.subsingleton_H_of_pGroup
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:08:54.010786+00:00
-- url     : https://prove2.me/submissions/fb0f612c-c082-434f-9a7b-37babe9cffd5

import Mathlib
import Definitions.hex_ef.hex_16.Def_WeilConjectures_TraceFormula_FinitenessCdFieldPGroupInd
import Theorems.hex_13.hex_fc.Thm_WeilConjectures_TraceFormula_Finiteness_eq_LCmap
import Theorems.hex_82.hex_39.Thm_WeilConjectures_TraceFormula_Finiteness_exists_descent
import Theorems.hex_e5.hex_76.Thm_WeilConjectures_TraceFormula_Finiteness_exists_fixed_ne_zero
import Theorems.hex_41.hex_13.Thm_WeilConjectures_TraceFormula_Finiteness_injective_of_map_one_ne_zero
import Theorems.hex_a3.hex_a8.Thm_WeilConjectures_TraceFormula_Finiteness_injective_secVal
import Theorems.hex_a7.hex_ec.Thm_WeilConjectures_TraceFormula_Finiteness_iota_const
import Theorems.hex_ee.hex_ff.Thm_WeilConjectures_TraceFormula_Finiteness_natCard_cokernel_lt

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.subsingleton_H_of_pGroup`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.GaloisCech WeilConjectures.Etale.LocConstU

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable (E M : Type) [Field E] [Field M] [Algebra E M] [FiniteDimensional E M] [IsGalois E M]

set_option maxHeartbeats 1600000 in

/-- Cohomological dimension over a field with ℓ-group Galois trivialization -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] (hP : IsPGroup ℓ Gal(M/E))
    (hK : ∀ m, Subsingleton ((constZN (SpecK E) ℓ).H (m + 2))) :
    ∀ (n : ℕ) (N : SmallEtaleAbelianSheaf (SpecK E)) (A : Ab.{1}) [Finite (ToType A)],
      Nat.card (ToType A) ≤ n → Nonempty ((restr (jM E M)).obj N ≅ LC A) → ℓ • 𝟙 N = 0 →
      ∀ m, Subsingleton (N.H (m + 2)) := by
  intro n
  induction n with
  | zero =>
    intro N A _ hA
    have : 0 < Nat.card (ToType A) := Nat.card_pos
    omega
  | succ n ih =>
    intro N A _ hA ⟨e⟩ hℓN m
    rcases subsingleton_or_nontrivial (ToType A) with hsub | hnt
    ·
      have hz : IsZero ((restr (jM E M)).obj N) := by
        refine IsZero.of_iso ?_ e
        exact isZero_of_subsingleton_sections fun U ↦
          inferInstanceAs (Subsingleton (LocallyConstant U.left (ToType A)))
      exact subsingleton_H_of_isZero (isZero_of_isZero_restr E M hz) _
    ·
      have hℓsec : ∀ (U : (SpecK E).Etale) (s : ToType (N.obj.obj (op U))), ℓ • s = 0 := by
        intro U s
        have h := nsmul_hom_app' (𝟙 N) ℓ U s
        rw [hℓN] at h
        exact h.symm
      have : Finite (ToType (N.obj.obj (op (etaleObj E M)))) :=
        Finite.of_injective _ (injective_secVal E M e)
      have hntS : Nontrivial (ToType (N.obj.obj (op (etaleObj E M)))) := by
        obtain ⟨a, ha⟩ := exists_ne (0 : ToType A)
        refine ⟨⟨secOf E M e a, 0, fun h ↦ ha ?_⟩⟩
        rw [← secVal_secOf E M e a, h, secVal_zero]
      obtain ⟨v, hv0, hvP⟩ := exists_fixed_ne_zero E M ℓ hP N hntS (hℓsec _)
      obtain ⟨b, hb⟩ := exists_descent E E M N v hvP
      have hbℓ : ℓ • b = 0 := hℓsec _ b
      let ι := iota E N ℓ b hbℓ

      let φ : LC (X := SpecK M) (ZN.{0} ℓ) ⟶ LC A :=
        (restrLCIso (jM E M) (ZN.{0} ℓ)).inv ≫ (restr (jM E M)).map ι ≫ e.hom
      let f := lcHomAt (ptM M) φ
      have hφ : φ = LCmap f := eq_LCmap (ptM M) φ
      have hf1 : f (ULift.up 1) = secVal E M e v := by
        change toLCf (φ.hom.app (op (termObj (SpecK M))) (LocallyConstant.const _ (ULift.up 1)))
          (ptM M) = _
        change toLCf (e.hom.hom.app (op (termObj (SpecK M)))
          (ι.hom.app (op (W0 E M)) (LocallyConstant.const _ (ULift.up 1)))) (ptM M) = _
        rw [iota_const, gHom_one]
        have ht : (etaleObjSelfIsTerminal E).from (W0 E M) = iW E M ≫ etaleHom E E M :=
          (etaleObjSelfIsTerminal E).hom_ext _ _
        rw [ht, op_comp, Functor.map_comp, ConcreteCategory.comp_apply, hb]
        rfl
      have hfinj : Function.Injective f := by
        refine injective_of_map_one_ne_zero ℓ f ?_
        rw [hf1]
        intro h
        exact hv0 (injective_secVal E M e (h.trans (secVal_zero E M e).symm))

      have hmonoLC : Mono (LCmap (X := SpecK M) f) := by
        refine mono_of_injective _ fun U s t hst ↦ ?_
        apply LocallyConstant.ext
        intro y
        exact hfinj (congrArg (fun g : LocallyConstant U.left (ToType A) ↦ g y) hst)
      have hres : (restr (jM E M)).map ι =
          (restrLCIso (jM E M) (ZN.{0} ℓ)).hom ≫ LCmap f ≫ e.inv := by
        rw [← hφ]
        simp [φ]
      have hmonoR : Mono ((restr (jM E M)).map ι) := by
        rw [hres]
        infer_instance
      have : (smallEtalePushforward (jM E M)).IsRightAdjoint := ⟨_, ⟨restrAdj (jM E M)⟩⟩
      have hmono : Mono ι := by
        have hnat := (restrAdj (jM E M)).unit.naturality ι
        have : Mono ((restrAdj (jM E M)).unit.app (LC (X := SpecK E) (ZN.{0} ℓ))) :=
          mono_unit_restrAdj (jM E M) (surjective_jM E M) _
        have h2 : Mono ((smallEtalePushforward (jM E M)).map ((restr (jM E M)).map ι)) :=
          inferInstance
        have : Mono (ι ≫ (restrAdj (jM E M)).unit.app N) := by
          simp only [Functor.id_obj, Functor.id_map, Functor.comp_obj] at hnat
          rw [hnat]
          exact @mono_comp _ _ _ _ _ _ this _ h2
        exact mono_of_mono ι ((restrAdj (jM E M)).unit.app N)

      let S := ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
      have hS : S.ShortExact :=
        { exact := ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel ι) }

      have : PreservesColimitsOfSize.{0, 0} (restr (jM E M)) :=
        (restrAdj (jM E M)).leftAdjoint_preservesColimits
      let e' : (restr (jM E M)).obj (cokernel ι) ≅ LC (cokernel f) :=
        PreservesCokernel.iso (restr (jM E M)) ι ≪≫
          cokernel.mapIso _ _ (restrLCIso (jM E M) (ZN.{0} ℓ)) e (by rw [hres]; simp) ≪≫
          cokernelLCIso f
      have : Finite (ToType (cokernel f)) :=
        Finite.of_equiv _ (AddCommGrpCat.cokernelIsoQuotient f).addCommGroupIsoToAddEquiv.toEquiv.symm
      have : Fact (1 < ℓ) := ⟨(Fact.out : ℓ.Prime).one_lt⟩
      have hlt := natCard_cokernel_lt f hfinj inferInstance
      have hℓN' : ℓ • 𝟙 (cokernel ι) = 0 := by
        rw [← cancel_epi (cokernel.π ι), Preadditive.comp_nsmul, Category.comp_id,
          Limits.comp_zero, ← Category.id_comp (cokernel.π ι), ← Preadditive.nsmul_comp, hℓN,
          Limits.zero_comp]
      have h3 : Subsingleton ((cokernel ι).H (m + 2)) :=
        ih (cokernel ι) (cokernel f) (by omega) ⟨e'⟩ hℓN' m
      have h1 : Subsingleton ((LC (X := SpecK E) (ZN.{0} ℓ)).H (m + 2)) := by
        have := hK m
        exact subsingleton_H_of_iso (constIsoLC (X := SpecK E) (ZN.{0} ℓ)).symm (m + 2)
      exact subsingleton_H_middle hS (m + 2)

end WeilConjectures.TraceFormula.Finiteness
end

end
