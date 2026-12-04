-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ScalarFramePf.betaP_symm_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:56:57.490495+00:00
-- url     : https://prove2.me/submissions/ad1aa4dd-1da9-4c98-9314-61d00bd2a3d1

import Mathlib
import Definitions.hex_e5.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfA
import Definitions.hex_2b.hex_c3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfB
import Theorems.hex_43.hex_78.Thm_Formalism_L2_SG_Pf_ScalarFramePf_betaP_symm_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ScalarFramePf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc ValuativeRel
variable {D : D7} (Z : LocDat D) (p : PlF D)
namespace Formalism.L2.SG.Pf.ScalarFramePf
theorem _root_.solution (β : (VS D).V ≃ₗ[D.host.E] (VS D).V) (Λ : Submodule (𝓞 D.host.E) (VS D).V)
    (hβ : ∀ v ∈ Λ, β.symm v ∈ Λ) {x : Vp D p} (hx : x ∈ lattice₂ D Z.M p Λ) :
    (betaP p β).symm x ∈ lattice₂ D Z.M p Λ := by
  unfold lattice₂ at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v, hv, rfl⟩ := hy
    rw [betaP_symm_bc]
    exact Submodule.subset_span ⟨β.symm v, hβ v hv, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy =>
    have e : (betaP p β).symm (c • y) = c • (betaP p β).symm y := LinearMapClass.map_smul_of_tower _ c y
    rw [e]
    exact Submodule.smul_mem _ c hy
end Formalism.L2.SG.Pf.ScalarFramePf
