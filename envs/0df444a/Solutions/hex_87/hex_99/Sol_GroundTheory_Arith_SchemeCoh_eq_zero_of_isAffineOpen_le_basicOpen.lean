-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.eq_zero_of_isAffineOpen_le_basicOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T11:58:12.277486+00:00
-- url     : https://prove2.me/submissions/51f8f0db-d093-459b-a1a0-9eb826f962e8

import Mathlib
import Definitions.hex_60.hex_f0.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalIdeal
import Definitions.hex_75.hex_27.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalLimit
import Definitions.hex_e1.hex_65.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_SupportMore
import Definitions.hex_9c.hex_b9.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasExtInstances
import Definitions.hex_f8.hex_e8.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ZariskiLocal
import Theorems.hex_7a.hex_5b.Thm_P2M_GroundTheory_Arith_SchemeCoh_quotPow__app_eq_zero_iff_9b0cba3c1633
import Theorems.hex_fa.hex_77.Thm_P2M_GroundTheory_Arith_SchemeCoh_surjective_quotPow__app_5df44955eae8


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits IsLocalRing MonoidalCategory
universe u
noncomputable section
attribute [local instance] algebraOfOver
variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A] (X : Scheme.{u})
  [X.Over (Spec (.of A))]
variable {X}
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution {V : X.Opens} (hV : IsAffineOpen V) {a : A}
    (ha : a ∈ maximalIdeal A) (hVa : V ≤ X.basicOpen (algebraMap A Γ(X, ⊤) a)) (n : ℕ)
    (t : Γ(fibreQuot A X n, V)) : t = 0 := by
  obtain ⟨u, rfl⟩ := surjective_quotPowπ_app (maximalIdeal A) (𝟙_ X.Modules) hV n t
  rw [quotPowπ_app_eq_zero_iff _ _ hV]
  have hunit : IsUnit (toFunctions V (a ^ (n + 1))) := by
    rw [map_pow]
    refine IsUnit.pow _ ?_
    have h := X.toRingedSpace.isUnit_res_basicOpen (algebraMap A Γ(X, ⊤) a)
    have e : toFunctions V a = X.presheaf.map (homOfLE hVa).op
        (X.presheaf.map (homOfLE (X.basicOpen_le (algebraMap A Γ(X, ⊤) a))).op
          (algebraMap A Γ(X, ⊤) a)) := by
      change (X.presheaf.map (homOfLE le_top).op).hom _ = _
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl
    rw [e]
    exact h.map _
  have htop : Ideal.map (toFunctions V) (maximalIdeal A ^ (n + 1)) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ (Ideal.pow_mem_pow ha _)) hunit
  rw [htop, Submodule.top_smul]
  exact Submodule.mem_top
end GroundTheory.Arith.SchemeCoh
