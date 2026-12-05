-- Prove2me | solution 1 for WeilConjectures.Etale.finiteChart_traceSplit
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T08:10:15.450994+00:00
-- url     : https://prove2.me/submissions/f68fab07-6a9a-4b6a-8b12-08652dc97610

import Mathlib
import Theorems.hex_a0.hex_f3.Thm_WeilConjectures_Etale_finiteChart_traceSplit_chartRead
import Theorems.hex_cd.hex_2b.Thm_WeilConjectures_Etale_finiteChart_traceSplit_constLevels
import Theorems.hex_13.hex_9c.Thm_WeilConjectures_Etale_finiteChart_traceSplit_idRead
import Theorems.hex_54.hex_72.Thm_WeilConjectures_Etale_finiteChart_traceSplit_native

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.finiteChart_traceSplit`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.Etale.TorsionColim
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option Elab.async false

/-- Splitting of the trace on a chart through a finite flat map -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {X : Scheme.{0}} (g : X ⟶ Spec (.of K)) [IsProper g]
    (hproj : LocallyProjective K g) (d : ℕ) [SmoothOfRelativeDimension d g]
    (T : GeneratorTraces ℓ (𝟙 X) d)
    (hT : ∀ ⦃W : Scheme.{0}⦄ (ι : W ⟶ X) [IsOpenImmersion ι] (D : ChartDatum K d (𝟙 X) g ι) (ν : ℕ),
      T.tr ι ν = chartBaseTrace ℓ hℓ d (𝟙 X) g hproj ι D ν)
    (f : X ⟶ X) [IsFinite f] [Flat f] [LocallyOfFinitePresentation f] (hf : f ≫ g = g) (ν : ℕ)
    {W W' : Scheme.{0}} (ι : W ⟶ X) [IsOpenImmersion ι] (ι' : W' ⟶ X) [IsOpenImmersion ι']
    (D : ChartDatum K d (𝟙 X) g ι) (b : W' ⟶ W) [IsFinite b] [Flat b] [LocallyOfFinitePresentation b]
    [TopologicalSpace.NoetherianSpace W'] (hpb : IsPullback ι' b f ι)
    (a' : Model (b ≫ D.u)) [IsFinite a'.p] (ha' : LocallyProjective K a'.p) :
    ∃ C : (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).obj
          ((shriek (𝟙 W' ≫ ι')).obj (const W' (Lam.{0} ℓ ν))) ⟶
        (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).obj
          ((shriek (𝟙 W') ⋙ higherDirectImage b 0 ⋙ shriek ι).obj (const W' (Lam.{0} ℓ ν))),
      C ≫ (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).map
          ((sq10Exchange (𝟙 W') ι' b f ι hpb).app (const W' (Lam.{0} ℓ ν))) =
        o4e8HF f ((shriek (𝟙 W' ≫ ι')).obj (const W' (Lam.{0} ℓ ν))) d ∧
      o4e8ψ ℓ ι' d ν ≫ C ≫ (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).map
          ((shriek ι).map ((qfTraceConst (openFiniteModel (𝟙 W') b)).app (Lam.{0} ℓ ν)) ≫
            etaleAug ι (Lam.{0} ℓ ν)) ≫
        (properLevelIso X (2 * d)).inv.app (const X (Lam.{0} ℓ ν)) ≫ T.tr (𝟙 X) ν =
      T.tr (ι' ≫ 𝟙 X) ν := by
  haveI : TopologicalSpace.NoetherianSpace W := D.noeth
  have hu : D.u ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))) = ι ≫ g := by
    rw [D.hu, Category.id_comp]
  have fac' : (𝟙 W' ≫ ι') ≫ g = b ≫ ι ≫ g := by
    calc (𝟙 W' ≫ ι') ≫ g = ι' ≫ (f ≫ g) := by rw [hf, Category.id_comp]
      _ = b ≫ ι ≫ g := by rw [← Category.assoc, hpb.w, Category.assoc]
  have fac'' : (𝟙 W' ≫ ι') ≫ g = (𝟙 W' ≫ b) ≫ ι ≫ g := by rw [fac', Category.id_comp]
  have afac : a'.j ≫ a'.p = (𝟙 W' ≫ b) ≫ D.u := by rw [Category.id_comp]; exact a'.fac
  have hu' : (b ≫ D.u) ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))) =
      ι' ≫ 𝟙 X ≫ g := by
    rw [Category.assoc, hu, ← Category.assoc, ← hpb.w, Category.assoc, hf, Category.id_comp]

  obtain ⟨C₀, hC₀, hK₀⟩ := finiteChart_traceSplit_native ℓ hℓ g hproj d f hf ν ι ι' D b hpb a' ha' hu fac'' afac
  have hK₁ := finiteChart_traceSplit_constLevels ℓ hℓ g hproj d ν ι ι' D b a' ha' hu fac'' afac C₀ (by have hk := hK₀; exact hk)
  have s1 := finiteChart_traceSplit_idRead ℓ hℓ g hproj d T hT ν ι D hu
  have s3 := finiteChart_traceSplit_chartRead ℓ hℓ g hproj d T hT ν ι ι' D b a' ha' hu hu' fac' fac'' afac

  refine ⟨C₀, by have hk := hC₀; exact hk, ?_⟩

  rw [s3, ← hK₁, ← s1, Functor.map_comp, Category.assoc]

  rfl

end WeilConjectures.Etale
end

end
