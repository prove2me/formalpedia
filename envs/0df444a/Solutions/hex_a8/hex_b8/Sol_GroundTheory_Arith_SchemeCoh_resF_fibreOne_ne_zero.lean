-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.resF_fibreOne_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T11:58:16.053487+00:00
-- url     : https://prove2.me/submissions/8b82890b-e658-449b-b5f7-0cf4388c09e5

import Mathlib
import Definitions.hex_60.hex_f0.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalIdeal
import Definitions.hex_75.hex_27.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalLimit
import Definitions.hex_e1.hex_65.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_SupportMore
import Definitions.hex_9c.hex_b9.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasExtInstances
import Definitions.hex_f8.hex_e8.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ZariskiLocal
import Theorems.hex_90.hex_b8.Thm_GroundTheory_Arith_SchemeCoh_not_mem_basicOpen_of_mem_closedFibre
import Theorems.hex_00.hex_35.Thm_GroundTheory_Arith_SchemeCoh_resF_app
import Theorems.hex_7a.hex_5b.Thm_P2M_GroundTheory_Arith_SchemeCoh_quotPow__app_eq_zero_iff_9b0cba3c1633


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
theorem _root_.solution {x : X} (hx : x ∈ closedFibre (A := A) X) {W : X.Opens} (hxW : x ∈ W)
    (n : ℕ) : resF (fibreQuot A X n) (le_top : W ≤ ⊤) (fibreOne A X n) ≠ 0 := by
  intro h0
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hxW W.2
  replace hVW : V ≤ W := hVW
  have h1 : (quotPowπ (maximalIdeal A) (𝟙_ X.Modules) n).app V
      (resF (𝟙_ X.Modules) (le_top : V ≤ ⊤) (show Γ(𝟙_ X.Modules, ⊤) from (1 : Γ(X, ⊤)))) = 0 := by
    have e1 := resF_app (quotPowπ (maximalIdeal A) (𝟙_ X.Modules) n) (le_top : V ≤ ⊤)
      (show Γ(𝟙_ X.Modules, ⊤) from (1 : Γ(X, ⊤)))
    have e2 := resF_resF (fibreQuot A X n) (le_top : W ≤ ⊤) hVW (fibreOne A X n)
    rw [h0, map_zero] at e2
    exact e1.symm.trans e2.symm
  rw [quotPowπ_app_eq_zero_iff _ _ hV] at h1
  have h2 : (1 : Γ(X, V)) ∈ Ideal.map (toFunctions V) (maximalIdeal A ^ (n + 1)) := by
    have e : resF (𝟙_ X.Modules) (le_top : V ≤ ⊤) (show Γ(𝟙_ X.Modules, ⊤) from (1 : Γ(X, ⊤))) =
        (show Γ(𝟙_ X.Modules, V) from (1 : Γ(X, V))) := map_one (restrictTop V)
    rw [e] at h1
    refine Submodule.smul_induction_on (p := fun y : Γ(𝟙_ X.Modules, V) =>
      (show Γ(X, V) from y) ∈ Ideal.map (toFunctions V) (maximalIdeal A ^ (n + 1))) h1
      (fun a ha m _ => ?_) (fun x y hx hy => Ideal.add_mem _ hx hy)
    exact Ideal.mul_mem_right _ _ ha
  have hle : Ideal.map (toFunctions V) (maximalIdeal A ^ (n + 1)) ≤
      (maximalIdeal (X.presheaf.stalk x)).comap (X.presheaf.germ V x hxV).hom := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
    have ha' : a ∈ maximalIdeal A := Ideal.pow_le_self (Nat.succ_ne_zero n) ha
    intro hu
    apply not_mem_basicOpen_of_mem_closedFibre hx ha'
    have hb : x ∈ X.basicOpen (toFunctions V a) := (X.mem_basicOpen (toFunctions V a) x hxV).2 hu
    change x ∈ X.basicOpen (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op
      (algebraMap A Γ(X, ⊤) a)) at hb
    rw [X.basicOpen_res] at hb
    exact hb.2
  have h3 := hle h2
  rw [Ideal.mem_comap, map_one] at h3
  exact (maximalIdeal.isMaximal _).ne_top ((Ideal.eq_top_iff_one _).2 h3)
end GroundTheory.Arith.SchemeCoh
