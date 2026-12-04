-- Prove2me | solution 1 for GroundTheory.ProfCoh.cohomologyMapAlong_mackeyFamily_cohomologyRes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:31:40.332717+00:00
-- url     : https://prove2.me/submissions/170e9a0d-c9da-4dae-9cf4-ac7f198091c6

import Mathlib
import Definitions.hex_09.hex_97.Def_GroundTheory_ProfiniteCohomology_MackeyFormula_CompactSupport
import Definitions.hex_7c.hex_b2.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_InnerConj
import Definitions.hex_bd.hex_ce.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_Descent
import Definitions.hex_29.hex_2e.Def_GroundTheory_ProfiniteCohomology_PoitouTate_PtCompactDualMapEqZeroOfPtCompactToGlobalEqZero
import Definitions.hex_46.hex_9f.Def_GroundTheory_ProfiniteCohomology_PoitouTate_PoitouTateInfinite_DescentMaps
import Definitions.hex_de.hex_75.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_ShaDescent
import Theorems.hex_35.hex_4a.Thm_GroundTheory_ProfCoh_cohomologyInnerConj_apply
import Theorems.hex_13.hex_e4.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_comp_apply_of_eq
import Theorems.hex_68.hex_28.Thm_GroundTheory_ProfCoh_cohomologyMap_cohomologyMapAlong_apply
import Theorems.hex_48.hex_2a.Thm_GroundTheory_ProfCoh_cohomologyRes_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
noncomputable section
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] [∀ v, CompactSpace (Hv v)] (φ : ∀ v, Hv v →ₜ* G)
  (V : OpenSubgroup G) (A : Rep.{u} k G) [IsDiscreteRep A]
omit [∀ v, CompactSpace (Hv v)]
namespace GroundTheory.ProfCoh
theorem _root_.solution (p : MackeyIndex V φ) (n : ℕ) (y : cohomology A n) :
    (cohomologyMapAlong (mackeyFamily V φ p).toMonoidHom (continuous_toMonoidHom (mackeyFamily V φ p)) (𝟙 _) n).hom
        ((cohomologyRes A (V : Subgroup G) n).hom y) =
      (cohomologyMap (mackeyTranslateMor φ V A p) n).hom
        ((cohomologyRes (Rep.res (φ p.1).toMonoidHom A)
          (mackeySubgroup (V : Subgroup G) (φ p.1).toMonoidHom p.2.out) n).hom
          ((cohomologyMapAlong (φ p.1).toMonoidHom (continuous_toMonoidHom (φ p.1)) (𝟙 _) n).hom y)) := by
  set x := p.2.out

  let φ' : mackeySubgroup (V : Subgroup G) (φ p.1).toMonoidHom x →* G :=
    (φ p.1).toMonoidHom.comp (mackeySubgroup (V : Subgroup G) (φ p.1).toMonoidHom x).subtype
  have hφ' : Continuous φ' :=
    (continuous_toMonoidHom (φ p.1)).comp (continuous_subgroup_subtype _)
  let g' : Rep.res φ' A ⟶ Rep.res (mackeyFamily V φ p).toMonoidHom (Rep.res (V : Subgroup G).subtype A) :=
    Rep.ofHom ⟨A.ρ x, fun h => by
      ext a
      change A.ρ x (A.ρ ((φ p.1) (h : Hv p.1)) a) = A.ρ (x * (φ p.1) (h : Hv p.1) * x⁻¹) (A.ρ x a)
      rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
      congr 2
      group⟩

  let c : (V : Subgroup G) →* G := (innerConjHom x).comp (V : Subgroup G).subtype
  have hc : Continuous c := (continuous_innerConjHom x).comp (continuous_subgroup_subtype _)
  let g₁ : Rep.res c A ⟶ Rep.res (V : Subgroup G).subtype A :=
    Rep.ofHom ⟨A.ρ x, fun h => by
      ext a
      change A.ρ x (A.ρ (x⁻¹ * (h : G) * x) a) = A.ρ (h : G) (A.ρ x a)
      rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
      congr 2
      group⟩
  have s1 : (cohomologyRes A (V : Subgroup G) n).hom y =
      (cohomologyMapAlong c hc g₁ n).hom y := by
    conv_lhs => rw [← cohomologyInnerConj_apply A n x y]
    exact cohomologyMapAlong_comp_apply_of_eq (V : Subgroup G).subtype (continuous_subgroup_subtype _)
      (innerConjHom x) (continuous_innerConjHom x) c hc (fun _ => rfl) (innerConjMor A x) (𝟙 _) g₁
      (fun _ => rfl) n y
  have s2 := cohomologyMapAlong_comp_apply_of_eq (mackeyFamily V φ p).toMonoidHom
    (continuous_toMonoidHom (mackeyFamily V φ p)) c hc φ' hφ' (fun h => by
      change x⁻¹ * (x * (φ p.1) (h : Hv p.1) * x⁻¹) * x = (φ p.1) (h : Hv p.1)
      group) g₁ (𝟙 _) g' (fun _ => rfl) n y

  have s3 := cohomologyMap_cohomologyMapAlong_apply
    (mackeySubgroup (V : Subgroup G) (φ p.1).toMonoidHom x).subtype (continuous_subgroup_subtype _)
    (𝟙 _) (mackeyTranslateMor φ V A p) n
    ((cohomologyMapAlong (φ p.1).toMonoidHom (continuous_toMonoidHom (φ p.1)) (𝟙 _) n).hom y)
  have s4 := cohomologyMapAlong_comp_apply_of_eq
    (mackeySubgroup (V : Subgroup G) (φ p.1).toMonoidHom x).subtype (continuous_subgroup_subtype _)
    (φ p.1).toMonoidHom (continuous_toMonoidHom (φ p.1)) φ' hφ' (fun _ => rfl) (𝟙 _)
    (𝟙 _ ≫ mackeyTranslateMor φ V A p) g' (fun _ => rfl) n y
  rw [s1, s2, cohomologyRes_eq, s3, s4]
end GroundTheory.ProfCoh
