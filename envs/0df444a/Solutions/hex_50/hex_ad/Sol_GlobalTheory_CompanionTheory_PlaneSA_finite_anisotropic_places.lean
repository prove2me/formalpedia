-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.finite_anisotropic_places
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:17:38.712152+00:00
-- url     : https://prove2.me/submissions/2db43787-b999-48fc-940a-e4178ad97d98

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_4c.hex_9d.Def_GroundTheory_AutomorphicForms_HermitianNormLocal
import Definitions.hex_6c.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionRamifiedPlacesFinite
import Theorems.hex_c0.hex_74.Thm_GlobalTheory_CompanionTheory_PlaneSA_exists_isotropic_of_sq_sub_mul_sq
import Theorems.hex_19.hex_f8.Thm_GroundTheory_Automorphic_eventually_exists_sq_sub_mul_sq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA
namespace GlobalTheory.CompanionTheory.PlaneSA
theorem _root_.solution {F : Type} [Field F] [NumberField F] (d β : F)
    (hd : ∀ r : F, r ^ 2 ≠ d) (hβ : β ≠ 0) :
    {u : Pl F | ∀ x : Q d β (Kp u), qn x = 0 → x = 0}.Finite := by
  have hB := GroundTheory.Automorphic.eventually_exists_sq_sub_mul_sq hd hβ
  rw [Filter.eventually_cofinite] at hB
  refine ((Set.finite_univ (α := InfinitePlace F)).image Sum.inl |>.union (hB.image Sum.inr)).subset ?_
  rintro (w | v) hu
  · exact Or.inl ⟨w, Set.mem_univ _, rfl⟩
  · refine Or.inr ⟨v, ?_, rfl⟩
    rintro ⟨x, y, hxy⟩
    obtain ⟨q, hq0, hq⟩ := exists_isotropic_of_sq_sub_mul_sq (F := F) (K := Kp (Sum.inr v : Pl F))
      (d := d) (β := β) (x := x) (y := y) hxy
    exact hq (hu q hq0)
end GlobalTheory.CompanionTheory.PlaneSA
