-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N1.consequence_two_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T21:33:34.949799+00:00
-- url     : https://prove2.me/submissions/64277ccb-bcc6-4b66-aec0-b3a29dcabdbd

import Definitions.hex_f9.hex_28.Def_Formalism_WachLatticeTwists_WachProductBases_NontrivialWachExample
import Definitions.hex_b1.hex_9c.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_SaturationIntersectionHolds
import Definitions.hex_b6.hex_ed.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_ConsequenceTwoTop
import Theorems.hex_b7.hex_c3.Thm_Formalism_RepresentationBoundsCohomology_N1_consequence_two_triangular
import Theorems.hex_76.hex_e0.Thm_Formalism_RepresentationBoundsCohomology_N1_affineLine_localAcyclicity_of_strictHenselian_points
import Theorems.hex_09.hex_62.Thm_Formalism_RepresentationBoundsCohomology_N1_consequence_two_global


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N1
open Formalism.CoboundaryTransfers Finset
namespace Formalism.RepresentationBoundsCohomology.N1
theorem _root_.solution : TopDegreeTriangularConsequence := by
  intro O A R _ _ _ _ _ B M D P _ _ _ _ _ _ _ _ W u y Sx ρ κ _ t γR locA loc γl n a hGQ hγt hmod
    hbij hγls hlocs hlocγ hQt hP4 hP4e hP5 hS d hd
  let Ll : ρ → Submodule O P := fun x => (Submodule.span R (Set.range (n x))).restrictScalars O
  let Ly : ρ → Submodule O P := fun x =>
    ((Submodule.span R (Set.range (n x))).comap (t ^ y • (LinearMap.id : P →ₗ[R] P))).restrictScalars O
  refine consequence_two_global O A D W.N W.γ B.Q y _ ρ (fun _ => P) loc γl Ll Ly hlocγ hP5 ?_ ?_ ?_ d hd
  · rintro d ⟨k, hk⟩
    obtain ⟨x', hx', h⟩ := affineLine_localAcyclicity_of_strictHenselian_points O A B M D W k hGQ d hk
    refine ⟨k, ?_⟩
    have : W.γ d = d + B.X • x' := by rw [← h]; abel
    rw [this, smul_add, smul_comm]
    exact W.N.add_mem hk (W.N.smul_mem _ hx')
  · intro d hd x
    obtain ⟨v, hv, hQ⟩ := hQt x
    obtain ⟨vi, hvi⟩ := hv.exists_left_inv
    show t ^ y • loc x d ∈ Submodule.span R (Set.range (n x))
    have h1 := hP4 x _ hd
    rw [hlocs x _ d ⟨y, hd⟩, map_pow, hQ, mul_pow, mul_smul] at h1
    have h2 : t ^ y • loc x d = vi ^ y • (v ^ y • t ^ y • loc x d) := by
      rw [smul_smul, ← mul_pow, hvi, one_pow, one_smul]
    rw [h2]
    exact Submodule.smul_mem _ _ h1
  · intro x v hv
    exact consequence_two_triangular O R P t u γR (γl x) κ (n x) (a x) y Sx hγt (hγls x) hmod hbij (hP4e x) (hS x)
      v hv
end Formalism.RepresentationBoundsCohomology.N1
