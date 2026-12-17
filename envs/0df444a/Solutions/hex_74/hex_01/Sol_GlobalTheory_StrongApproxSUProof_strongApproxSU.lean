-- Prove2me | solution 1 for GlobalTheory.StrongApproxSUProof.strongApproxSU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:11:32.600029+00:00
-- url     : https://prove2.me/submissions/57e7b3c0-6524-4084-98c8-7fc0f3300a10

import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_92.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemClosureSpecialUnitarySupportedAtPlacesStatement
import Definitions.hex_aa.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemClosureRationalPointsUnitaryGroupStatement
import Definitions.hex_a8.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryFixingPlaneComplementMemClosureStatement
import Definitions.hex_15.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicPlacesStatement
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncationSpecialUnitaryMemClosureStrongApproxStatement
import Definitions.hex_4c.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsTailTer
import Theorems.hex_ca.hex_12.Thm_GlobalTheory_T_exists_isotropic_places_alt
import Theorems.hex_2d.hex_91.Thm_GlobalTheory_T_mem_closure_rational_points_unitary_group
import Theorems.hex_a0.hex_7d.Thm_GlobalTheory_T_mem_closure_specialUnitarySupportedAtPlaces
import Theorems.hex_7f.hex_00.Thm_GlobalTheory_T_specialUnitary_fixing_plane_complement_mem_closure
import Theorems.hex_42.hex_94.Thm_GlobalTheory_T_truncation_specialUnitary_mem_closure_strongApprox


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published
open scoped TensorProduct
open GlobalTheory GlobalTheory.StrongApproxSUProof
namespace GlobalTheory.StrongApproxSUProof
theorem _root_.solution : StrongApproxSU := by
  intro F E _ _ _ _ _ σ hcm M J hM hJ S₁ S₂ ε hε hnc g hg
  have h3 := GlobalTheory.T.truncation_specialUnitary_mem_closure_strongApprox GlobalTheory.T.specialUnitary_fixing_plane_complement_mem_closure GlobalTheory.T.exists_isotropic_places_alt F E σ hcm M J hM hJ S₁ S₂ ε hε hnc
  refine closure_minimal ?_ isClosed_closure (GlobalTheory.T.mem_closure_specialUnitarySupportedAtPlaces F E σ hcm M J hJ g hg)
  rintro x ⟨T₁, T₂, η, hη, hx⟩
  refine closure_minimal ?_ isClosed_closure (GlobalTheory.T.mem_closure_rational_points_unitary_group F E σ hcm M J hJ T₁ T₂ η hη x hx)
  rintro y ⟨γ, hγ, hy⟩
  exact h3 T₁ T₂ η hη γ hγ y hy
end GlobalTheory.StrongApproxSUProof
