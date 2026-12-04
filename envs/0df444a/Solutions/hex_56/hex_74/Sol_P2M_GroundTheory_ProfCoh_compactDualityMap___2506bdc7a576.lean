-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh_compactDualityMap___2506bdc7a576
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:00:45.760465+00:00
-- url     : https://prove2.me/submissions/9f3b952a-d925-488d-93f1-8e96925641be

import Mathlib
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
import Definitions.hex_25.hex_9e.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Devissage
import Theorems.hex_ac.hex_98.Thm_GroundTheory_ProfCoh_map_eq_of_add_neg_one_pow_smul_eq_zero
import Theorems.hex_b8.hex_6a.Thm_GroundTheory_ProfCoh_compactDualityMap_apply
import Theorems.hex_8a.hex_eb.Thm_GroundTheory_ProfCoh_resFunctor_map_naturality
import Theorems.hex_e1.hex_a2.Thm_GroundTheory_ProfCoh_tensorHom_dualEvalPairing
import Theorems.hex_d6.hex_9c.Thm_P2M_GroundTheory_ProfCoh_compactCup_compact__add_compactCup___e9c00a19dc03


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
open CategoryTheory MonoidalCategory Limits
universe u
attribute [local instance 2000] Rep.hV2
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] (φ : ∀ v, Hv v →ₜ* G) (D : Rep.{u} (ULift.{u} ℤ) G)
  [IsDiscreteRep D] {N : ℕ}
variable {S : ShortComplex (Rep.{u} (ULift.{u} ℤ) G)} [IsDiscreteRep S.X₁] [IsDiscreteRep S.X₂]
  [IsDiscreteRep S.X₃] [Finite S.X₁] [Finite S.X₂] [Finite S.X₃]
namespace GroundTheory.ProfCoh
theorem _root_.solution {n : ℕ} (t : compactCohomologyRes φ D (n + 1) →+ ZMod N) (hS : S.ShortExact)
    (hT : (dualShortComplex D S).ShortExact) {r s : ℕ} (h₁ : r + 1 + s = n + 1)
    (h₀ : r + (s + 1) = n + 1) (q : cohomology S.X₃ r)
    (y : compactCohomologyRes φ (dualRep D S.X₁) s) :
    compactDualityMap φ D h₁ t S.X₁ ((δ hS r (r + 1) rfl).hom q) y =
      (-(-1 : ℤ) ^ s) • compactDualityMap φ D h₀ t S.X₃ q ((compactδRes φ hT s).hom y) := by
  have key := compactCup_compactδ_add_compactCup_δ φ
    (SAᵥ := fun v => (dualShortComplex D S).map (Rep.resFunctor (φ v).toMonoidHom))
    (fun _ => 𝟙 _) (C := D) (Cᵥ := fun v => Rep.res (φ v).toMonoidHom D) (c := fun _ => 𝟙 _)
    (dualEvalPairing D S.X₃) (dualEvalPairing D S.X₂) (dualEvalPairing D S.X₁)
    (fun v => (Rep.resFunctor (φ v).toMonoidHom).map (dualEvalPairing D S.X₃))
    (fun v => (Rep.resFunctor (φ v).toMonoidHom).map (dualEvalPairing D S.X₂))
    (fun v => (Rep.resFunctor (φ v).toMonoidHom).map (dualEvalPairing D S.X₁))
    (fun v => resFunctor_map_comp_id (φ v).toMonoidHom _)
    (fun v => resFunctor_map_comp_id (φ v).toMonoidHom _)
    (fun v => resFunctor_map_comp_id (φ v).toMonoidHom _)
    (tensorHom_dualEvalPairing D S.g) (tensorHom_dualEvalPairing D S.f).symm
    (fun v => resFunctor_map_naturality (φ v).toMonoidHom _ _ _ _ (tensorHom_dualEvalPairing D S.g))
    (fun v => (resFunctor_map_naturality (φ v).toMonoidHom _ _ _ _
      (tensorHom_dualEvalPairing D S.f)).symm)
    hT (fun v => (Rep.shortExact_res (φ v).toMonoidHom).2 hT) hS
    (show s + 1 + r = n + 1 by omega) (show s + (r + 1) = n + 1 by omega) y q
  rw [compactDualityMap_apply, compactDualityMap_apply]
  exact map_eq_of_add_neg_one_pow_smul_eq_zero t s key
end GroundTheory.ProfCoh
