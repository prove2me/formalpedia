-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh_tateCompactDualityMap___886d2086827d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:32:10.71159+00:00
-- url     : https://prove2.me/submissions/60da963f-d968-4d49-a0e6-da7a418ede6a

import Mathlib
import Definitions.hex_2f.hex_e3.Def_GroundTheory_ProfiniteCohomology_RealPlaces_DevissageDefs
import Definitions.hex_d7.hex_02.Def_GroundTheory_ProfiniteCohomology_RealPlaces_DevissageNatural
import Theorems.hex_ac.hex_98.Thm_GroundTheory_ProfCoh_map_eq_of_add_neg_one_pow_smul_eq_zero
import Theorems.hex_8a.hex_eb.Thm_GroundTheory_ProfCoh_resFunctor_map_naturality
import Theorems.hex_7c.hex_f5.Thm_GroundTheory_ProfCoh_tateCompactDualityMap_apply
import Theorems.hex_e1.hex_a2.Thm_GroundTheory_ProfCoh_tensorHom_dualEvalPairing
import Theorems.hex_e6.hex_ad.Thm_P2M_GroundTheory_ProfCoh_tateCompactCup_tateCompact__add_tateCompactCup___9a6debb5ca0d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory Limits GroundTheory.GroupCoh
universe u
attribute [local instance 2000] Rep.hV2
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G)
  {κ : Type u} {F : κ → Type u} [∀ w, Group (F w)] [∀ w, TopologicalSpace (F w)]
  [∀ w, IsTopologicalGroup (F w)] [∀ w, Fintype (F w)] (ψ : ∀ w, F w →ₜ* G)
  (D : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep D] {N : ℕ}
  {S : ShortComplex (Rep.{u} (ULift.{u} ℤ) G)} [IsDiscreteRep S.X₁] [IsDiscreteRep S.X₂]
  [IsDiscreteRep S.X₃] [Finite S.X₁] [Finite S.X₂] [Finite S.X₃]
namespace GroundTheory.ProfCoh
theorem _root_.solution {n : ℕ} (t : tateCompactCohomologyRes φ ψ D (n + 1) →+ ZMod N)
    (hS : S.ShortExact) (hT : (dualShortComplex D S).ShortExact) {r s : ℕ}
    (h₁ : r + 1 + s = n + 1) (h₀ : r + (s + 1) = n + 1) (q : cohomology S.X₃ r)
    (y : tateCompactCohomologyRes φ ψ (dualRep D S.X₁) s) :
    tateCompactDualityMap φ ψ D h₁ t S.X₁ ((δ hS r (r + 1) rfl).hom q) y =
      (-(-1 : ℤ) ^ s) • tateCompactDualityMap φ ψ D h₀ t S.X₃ q ((tateCompactδRes φ ψ hT s).hom y) := by
  have key := tateCompactCup_tateCompactδ_add_tateCompactCup_δ φ ψ
    (SAᵥ := fun v => (dualShortComplex D S).map (Rep.resFunctor (φ v).toMonoidHom))
    (fun _ => 𝟙 _)
    (SAᵣ := fun w => (dualShortComplex D S).map (Rep.resFunctor (ψ w).toMonoidHom))
    (fun _ => 𝟙 _) (C := D) (Cᵥ := fun v => Rep.res (φ v).toMonoidHom D) (c := fun _ => 𝟙 _)
    (Cᵣ := fun w => Rep.res (ψ w).toMonoidHom D) (cr := fun _ => 𝟙 _)
    (dualEvalPairing D S.X₃) (dualEvalPairing D S.X₂) (dualEvalPairing D S.X₁)
    (fun v => (Rep.resFunctor (φ v).toMonoidHom).map (dualEvalPairing D S.X₃))
    (fun v => (Rep.resFunctor (φ v).toMonoidHom).map (dualEvalPairing D S.X₂))
    (fun v => (Rep.resFunctor (φ v).toMonoidHom).map (dualEvalPairing D S.X₁))
    (fun w => (Rep.resFunctor (ψ w).toMonoidHom).map (dualEvalPairing D S.X₃))
    (fun w => (Rep.resFunctor (ψ w).toMonoidHom).map (dualEvalPairing D S.X₂))
    (fun w => (Rep.resFunctor (ψ w).toMonoidHom).map (dualEvalPairing D S.X₁))
    (fun v => resFunctor_map_comp_id (φ v).toMonoidHom _)
    (fun v => resFunctor_map_comp_id (φ v).toMonoidHom _)
    (fun v => resFunctor_map_comp_id (φ v).toMonoidHom _)
    (fun w => resFunctor_map_comp_id (ψ w).toMonoidHom _)
    (fun w => resFunctor_map_comp_id (ψ w).toMonoidHom _)
    (fun w => resFunctor_map_comp_id (ψ w).toMonoidHom _)
    (tensorHom_dualEvalPairing D S.g) (tensorHom_dualEvalPairing D S.f).symm
    (fun v => resFunctor_map_naturality (φ v).toMonoidHom _ _ _ _ (tensorHom_dualEvalPairing D S.g))
    (fun v => (resFunctor_map_naturality (φ v).toMonoidHom _ _ _ _
      (tensorHom_dualEvalPairing D S.f)).symm)
    (fun w => resFunctor_map_naturality (ψ w).toMonoidHom _ _ _ _ (tensorHom_dualEvalPairing D S.g))
    (fun w => (resFunctor_map_naturality (ψ w).toMonoidHom _ _ _ _
      (tensorHom_dualEvalPairing D S.f)).symm)
    hT (fun v => (Rep.shortExact_res (φ v).toMonoidHom).2 hT)
    (fun w => (Rep.shortExact_res (ψ w).toMonoidHom).2 hT) hS
    (show s + 1 + r = n + 1 by omega) (show s + (r + 1) = n + 1 by omega) y q
  rw [tateCompactDualityMap_apply, tateCompactDualityMap_apply]
  exact map_eq_of_add_neg_one_pow_smul_eq_zero t s key
end GroundTheory.ProfCoh
