-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.compactH_coequalizer_bounded
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:11:41.884957+00:00
-- url     : https://prove2.me/submissions/7116fc68-7056-4347-9432-d39b2267656b

import Mathlib
import Theorems.hex_b9.hex_9e.Thm_WeilConjectures_PoincareDuality_TraceFK_compactH_surjective_of_epi_bounded

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.compactH_coequalizer_bounded`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale CategoryTheory.Preadditive
namespace WeilConjectures.PoincareDuality.TraceFK
private theorem cofork_of_exact {A B C : Ab.{1}} {a b : A ⟶ B} {q : B ⟶ C}
    (hq : a ≫ q = b ≫ q) (he : ∀ x : B, q x = 0 → ∃ y : A, (a - b) y = x)
    (hs : Function.Surjective q) : Nonempty (IsColimit (Cofork.ofπ q hq)) := by
  let S := ShortComplex.mk (a - b) q (by rw [Preadditive.sub_comp, hq, sub_self])
  have hS : S.Exact := (ShortComplex.ab_exact_iff S).2 he
  have : Epi S.g := (AddCommGrpCat.epi_iff_surjective _).2 hs
  exact ⟨isColimitCoforkOfCokernelCofork hS.gIsCokernel⟩

variable (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
  (hℓ : (ℓ : K) ≠ 0) {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
  (p : P ⟶ Spec (.of K)) [IsProper p] (hproj : TraceFormula.Additivity.LocallyProjective K p)
  (d : ℕ) [SmoothOfRelativeDimension d (j ≫ p)]

include hℓ p hproj in

/-- Top compactly supported cohomology preserves coequalizers -/
theorem _root_.solution {F G : SmallEtaleAbelianSheaf U} {a b : F ⟶ G}
    (c : Cofork a b) (hc : IsColimit c)
    (N : ℕ) (hFν : ℓ ^ N • 𝟙 F = 0) (hGν : ℓ ^ N • 𝟙 G = 0) :
    Nonempty (IsColimit (Cofork.ofπ ((compactH j (2 * d)).map c.π)
      (by rw [← Functor.map_comp, ← Functor.map_comp, c.condition] :
        (compactH j (2 * d)).map a ≫ (compactH j (2 * d)).map c.π =
          (compactH j (2 * d)).map b ≫ (compactH j (2 * d)).map c.π))) := by
  let H := compactH j (2 * d)
  have : H.Additive := inferInstanceAs
    ((shriek j ⋙ Sheaf.functorH.{1, 1} (smallEtaleSiteTopology P) (2 * d)).Additive)
  have hzero : (a - b) ≫ c.π = 0 := by
    rw [Preadditive.sub_comp, c.condition, sub_self]
  let S := ShortComplex.mk (a - b) c.π hzero
  have hc' : IsColimit (CokernelCofork.ofπ S.g S.zero) := by
    have he := isColimitCokernelCoforkOfCofork (hc.ofIsoColimit (Cofork.isoCoforkOfπ c))
    simpa only [cokernelCoforkOfCofork_ofπ] using he
  have hS : S.Exact := ShortComplex.exact_of_g_is_cokernel _ hc'
  haveI : Epi c.π := epi_of_isColimit_cofork hc
  let k := kernel.lift c.π (a - b) hzero
  haveI : Epi k := hS.epi_kernelLift
  have hsK := compactH_surjective_of_epi_bounded j p hproj d ℓ hℓ k N hFν
  have hsC := compactH_surjective_of_epi_bounded j p hproj d ℓ hℓ c.π N hGν
  have hseq : (ShortComplex.mk (kernel.ι c.π) c.π (kernel.condition c.π)).ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _) }
  haveI := RfShriek.preservesFiniteLimits_shriek j
  have hs' := hseq.map_of_exact (shriek j)
  refine cofork_of_exact (a := H.map a) (b := H.map b) (q := H.map c.π)
    (by rw [← H.map_comp, ← H.map_comp, c.condition]) ?_ hsC
  have hm : H.map a - H.map b = H.map (a - b) := (Functor.map_sub H).symm
  rw [hm]
  intro x hx
  have hx' : x ∈ (Sheaf.H.map ((shriek j).map c.π) (2 * d)).ker := hx
  have hRange := map_f_range hs' (2 * d)
  change (Sheaf.H.map ((shriek j).map (kernel.ι c.π)) (2 * d)).range =
    (Sheaf.H.map ((shriek j).map c.π) (2 * d)).ker at hRange
  rw [← hRange] at hx'
  obtain ⟨y, hy⟩ := hx'
  obtain ⟨z, rfl⟩ := hsK y
  refine ⟨z, ?_⟩
  change H.map (a - b) z = x
  have hk : k ≫ kernel.ι c.π = a - b := kernel.lift_ι _ _ _
  rw [← hk, H.map_comp, ConcreteCategory.comp_apply]
  exact hy

end WeilConjectures.PoincareDuality.TraceFK
end

end
