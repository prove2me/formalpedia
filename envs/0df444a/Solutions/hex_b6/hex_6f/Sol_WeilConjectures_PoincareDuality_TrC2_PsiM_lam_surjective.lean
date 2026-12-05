-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TrC2.PsiM_lam_surjective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T23:20:11.497659+00:00
-- url     : https://prove2.me/submissions/a74910f6-b3f8-4291-8128-bdccc3b82300

import Mathlib
import Definitions.hex_5c.hex_3d.Def_WeilConjectures_CurveTrace_PerfectOpenConstructibleBoundsHeavy2
import Definitions.hex_ff.hex_49.Def_WeilConjectures_Etale_ConstructibleTorsionStratification
import Definitions.hex_d8.hex_dc.Def_WeilConjectures_Etale_FiniteEtaleSplittingHeavy2
import Definitions.hex_24.hex_57.Def_WeilConjectures_PoincareDuality_CurveDualityTraceHeavy3
import Definitions.hex_d4.hex_f7.Def_WeilConjectures_TraceFormula_FinitenessTraceHeavy3
import Theorems.hex_05.hex_22.Thm_WeilConjectures_PoincareDuality_TrC2_pushAdj_counit_eq_trace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TrC2.PsiM_lam_surjective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

lemma nsmul_id_kernel_eq_zero {X : Scheme.{0}} {M F : SmallEtaleAbelianSheaf X} (p : M ⟶ F)
    (n : ℕ) (hM : n • 𝟙 M = 0) : n • 𝟙 (kernel p) = 0 := by
  have e : n • kernel.ι p = kernel.ι p ≫ (n • 𝟙 M) := by
    rw [Preadditive.comp_nsmul, Category.comp_id]
  rw [← cancel_mono (kernel.ι p), Preadditive.nsmul_comp, Category.id_comp, zero_comp, e, hM,
    comp_zero]

section Hc

variable {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i]

lemma hc_exact_g {F M : SmallEtaleAbelianSheaf (openCompl i).toScheme} (p : M ⟶ F) (hp : Epi p)
    (r : ℕ) (x : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj F) r)
    (hx : x.comp ((shriek (jCompl i)).mapExtAddHom F (kernel p) 1
      (shortExact_kernel p hp).extClass) rfl = 0) :
    ∃ x₂, hcMap i p r x₂ = x := by
  have hS' := (shortExact_kernel p hp).map_of_exact (shriek (jCompl i))
  rw [Functor.mapExtAddHom_apply, Ext.mapExactFunctor_extClass] at hx
  obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ _ hS' x rfl hx
  exact ⟨x₂, hx₂⟩

lemma hcMap_surjective_of_epi {F M : SmallEtaleAbelianSheaf (openCompl i).toScheme} (p : M ⟶ F)
    (hp : Epi p) (r : ℕ)
    (hv : Subsingleton (SmallEtaleCohomology Xb ((shriek (jCompl i)).obj (kernel p)) (r + 1))) :
    Function.Surjective (hcMap i p r) := fun x =>
  hc_exact_g i p hp r x (@Subsingleton.elim _ hv _ _)

end Hc

section Dual

variable {Xb Zc : Scheme.{0}}
  (i : Zc ⟶ Xb)
  [IsClosedImmersion i]

end Dual

end WeilConjectures.PoincareDuality
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.ConstKill

open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.ExtQ WeilConjectures.P1Proper.Torsor0A5G

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

lemma lam_nsmul_eq_zero (ν : ℕ) : (ℓ ^ (ν + 1)) • 𝟙 (Lam.{0} ℓ ν) = 0 := by
  ext ⟨a⟩
  simp only [AddCommGrpCat.hom_nsmul, AddCommGrpCat.hom_id, AddMonoidHom.nsmul_apply,
    AddMonoidHom.id_apply, AddCommGrpCat.hom_zero, AddMonoidHom.zero_apply]
  apply ULift.ext
  change (ℓ ^ (ν + 1)) • (a : ZMod (ℓ ^ (ν + 1))) = 0
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

end WeilConjectures.PoincareDuality.ConstKill
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.TrC2

open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.FinPush WeilConjectures.PoincareDuality.ExtQ

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Transport

variable {X X'' D : Scheme.{0}} (i : D ⟶ X) [IsClosedImmersion i] (f : X'' ⟶ X) [IsFinite f]
  [AlgebraicGeometry.Etale (pullback.fst (jCompl i) f)] [IsFinite (pullback.fst (jCompl i) f)]

lemma epsM_eq (M : Ab.{1}) : epsM i f M =
    (smallEtalePushforward (pullback.fst (jCompl i) f)).map (kap i f M).inv ≫
      TraceFormula.Finiteness.trace (pullback.fst (jCompl i) f) (const (openCompl i).toScheme M) := by
  rw [epsM, pushAdj_counit_eq_trace]

end Transport

section C2

variable {K : Type} [Field K] [IsAlgClosed K]
  {Cb : Scheme.{0}} [IsIntegral Cb] (c : Cb ⟶ Spec (.of K)) [IsProper c]
  [SmoothOfRelativeDimension 1 c] {D : Scheme.{0}} (i : D ⟶ Cb) [IsClosedImmersion i]
  [IsFinite (i ≫ c)]

include c in

/-- The cohomology map of the trace of a finite étale cover is surjective in degree two -/
theorem _root_.solution (hℓ : (ℓ : K) ≠ 0) {X'' : Scheme.{0}} (f : X'' ⟶ Cb) [IsFinite f]
    [AlgebraicGeometry.Etale (pullback.fst (jCompl i) f)] [IsFinite (pullback.fst (jCompl i) f)]
    [Surjective (pullback.fst (jCompl i) f)] (ν : ℕ) :
    Function.Surjective (PsiM i f (Lam.{0} ℓ ν) 2) := by
  haveI : NeZero (ℓ ^ (ν + 1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  haveI : Finite (ToType (Lam.{0} ℓ ν)) := by
    change Finite (ULift (ZMod (ℓ ^ (ν + 1)))); infer_instance
  have hΛ : IsFiniteLocallyConstant (const (openCompl i).toScheme (Lam.{0} ℓ ν)) :=
    isFiniteLocallyConstant_constant _ _
  have hΛN : (ℓ ^ (ν + 1)) • 𝟙 (const (openCompl i).toScheme (Lam.{0} ℓ ν)) = 0 := by
    rw [← ExtQ.F_map_nsmul, ConstKill.lam_nsmul_eq_zero, CategoryTheory.Functor.map_zero]
  have : (restr (pullback.fst (jCompl i) f)).Additive := Functor.additive_of_preserves_binary_products _
  have hM : (ℓ ^ (ν + 1)) • 𝟙 ((smallEtalePushforward (pullback.fst (jCompl i) f)).obj ((restr (pullback.fst (jCompl i) f)).obj
      (const (openCompl i).toScheme (Lam.{0} ℓ ν)))) = 0 := by
    rw [← CategoryTheory.Functor.map_id, ← CategoryTheory.Functor.map_id,
      ← Functor.map_nsmul, ← Functor.map_nsmul, hΛN, CategoryTheory.Functor.map_zero,
      CategoryTheory.Functor.map_zero]
  let p := TraceFormula.Finiteness.trace (pullback.fst (jCompl i) f) (const (openCompl i).toScheme (Lam.{0} ℓ ν))
  have hP := isFiniteLocallyConstant_pushforward_finiteEtale (pullback.fst (jCompl i) f) (isFiniteLocallyConstant_restr (pullback.fst (jCompl i) f) hΛ)
  have hK := isFiniteLocallyConstant_kernel p hP hΛ
  have hn : ((ℓ ^ (ν + 1) : ℕ) : K) ≠ 0 := by
    rw [Nat.cast_pow]
    exact pow_ne_zero _ hℓ
  have hsurj : Function.Surjective (hcMap i p 2) :=
    hcMap_surjective_of_epi i p (TraceFormula.Finiteness.epi_trace (pullback.fst (jCompl i) f) inferInstance _) 2
      (CurveTrace.open_constructible_Hc_vanishing (openCompl i) c (kernel p)
        (isConstructibleTorsion_of_isFiniteLocallyConstant hK) _ hn
        (nsmul_id_kernel_eq_zero _ _ hM) 3 (by decide))
  intro z
  obtain ⟨w, rfl⟩ := hsurj z
  refine ⟨PhiM i f _ 2 (Sheaf.H.map ((shriek (jCompl i)).map (inv ((smallEtalePushforward
    (pullback.fst (jCompl i) f)).map (kap i f (Lam.{0} ℓ ν)).inv))) 2 w), ?_⟩
  simp only [PsiM, AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.symm_apply_apply]
  rw [← Sheaf.H.map_comp_apply, ← Functor.map_comp, epsM_eq, ← Category.assoc, IsIso.inv_hom_id,
    Category.id_comp]
  rfl

end C2

end WeilConjectures.PoincareDuality.TrC2
end

end
