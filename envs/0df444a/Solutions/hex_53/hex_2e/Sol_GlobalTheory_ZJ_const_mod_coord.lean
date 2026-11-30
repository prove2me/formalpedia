-- Prove2me | solution 1 for GlobalTheory.ZJ.const_mod_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:28:49.243448+00:00
-- url     : https://prove2.me/submissions/1867783a-12d3-4df1-8352-0f7f3b729bd8

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_e9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KbIsAlgClosedAndConj
import Definitions.hex_85.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AlgHomEqOfReductionEqOfCoordsEq
import Definitions.hex_e2.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClassicalPointEqOfReductionCoords
import Theorems.hex_65.hex_a2.Thm_GlobalTheory_ZJ_sub_const_mem_span
import Theorems.hex_97.hex_85.Thm_GlobalTheory_ZJ_exists_stalk_hom
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
noncomputable section
open GlobalTheory GlobalTheory.ZJ
namespace GlobalTheory.ZJ
theorem _root_.solution {G Z : Scheme.{0}} (q : G ⟶ Z) (W : G.Opens) (w : G) (hw : w ∈ W) {g : ℕ}
    (u : Fin g → Γ(G, W))
    (hc : IsLocalRing.maximalIdeal (G.presheaf.stalk w) =
      Ideal.span (Set.range fun i => (G.presheaf.germ W w hw).hom (u i)) ⊔
      ((IsLocalRing.maximalIdeal (Z.presheaf.stalk (q w))).map (q.stalkMap w).hom).radical)
    {L k : Type} [CommRing L] [IsLocalRing L] [_root_.IsReduced L]
    [Field k] (hk : ∀ x : k, x ≠ 0 → ∃ n : ℕ, 1 ≤ n ∧ x ^ n = 1)
    (κ : k →+* L) (ε : L →+* k) (hεκ : ∀ x, ε (κ x) = x) (hu : ∀ x, ε x ≠ 0 → IsUnit x)
    (m : Sp L ⟶ W.toScheme) (hm : (m ≫ W.ι) (IsLocalRing.closedPoint L) = w)
    (t : Sp k ⟶ Z) (ht : m ≫ W.ι ≫ q = spMap κ ≫ t) (I : Ideal L)
    (hI : I = Ideal.span (Set.range fun i => (ptVal W m).hom (u i))) :
    spMap (Ideal.Quotient.mk I) ≫ m ≫ W.ι =
      spMap (Ideal.Quotient.mk I) ≫ spMap κ ≫ spMap ε ≫ m ≫ W.ι := by
  obtain ⟨ψ, hψ, h1, h2⟩ := exists_stalk_hom W w hw (L := .of L) m hm
  have hκε : spMap ε ≫ spMap κ = 𝟙 _ := by
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext x
    exact hεκ x
  have h3 : q.stalkMap w ≫ ψ =
      q.stalkMap w ≫ ψ ≫ CommRingCat.ofHom ε ≫ CommRingCat.ofHom κ := by
    apply Spec.map_injective
    rw [← cancel_mono (Z.fromSpecStalk (q w))]
    simp only [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk]
    rw [reassoc_of% h1, ht, reassoc_of% hκε]
  have h4 : ∀ x ∈ (IsLocalRing.maximalIdeal (Z.presheaf.stalk (q w))).map (q.stalkMap w).hom,
      ψ.hom x = 0 := by
    intro x hx
    have : (IsLocalRing.maximalIdeal (Z.presheaf.stalk (q w))).map (q.stalkMap w).hom ≤ RingHom.ker ψ.hom := by
      rw [Ideal.map_le_iff_le_comap]
      intro r hr
      have e : ψ.hom ((q.stalkMap w).hom r) = κ (ε (ψ.hom ((q.stalkMap w).hom r))) :=
        congr(($h3).hom r)
      change ψ.hom ((q.stalkMap w).hom r) = 0
      by_cases h0 : ε (ψ.hom ((q.stalkMap w).hom r)) = 0
      · rw [e, h0, map_zero]
      · exact absurd (IsUnit.of_map _ _ (IsUnit.of_map _ _ (hu _ h0))) hr
    exact this hx
  have h5 := sub_const_mem_span hk κ ε hεκ hu ψ.hom _ _ h4 hc
  rw [← h1]
  simp only [← Category.assoc, ← Spec.map_comp]
  congr 2
  ext a
  change Ideal.Quotient.mk I (ψ.hom a) = Ideal.Quotient.mk I (κ (ε (ψ.hom a)))
  rw [Ideal.Quotient.eq, hI, ← h2]
  exact h5 a
end GlobalTheory.ZJ
