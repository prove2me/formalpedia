-- Prove2me | solution 1 for LateralTheory.E.LeafExcPf.LeafConePush_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:11:36.489595+00:00
-- url     : https://prove2.me/submissions/823139e8-7c2a-4cc8-bf81-cfb2f75c694d

import Definitions.hex_ee.hex_de.Def_Development_EtaleCohomology_EtaleSheaves_ConeExcision_ExcisionOfConePush
import Definitions.hex_e4.hex_60.Def_Development_EtaleCohomology_EtaleSheaves_ConeExcision_ExcisionOfCokernel
import Theorems.hex_42.hex_e8.Thm_LateralTheory_E_LeafExcPf_cone_coker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafExcPf
namespace LateralTheory.E.LeafExcPf
theorem _root_.solution (hCok : LeafCokIso) : LeafConePush := by
  intro hA1 R _ F K' L' K L a u v b w ha hb hpo n
  have e1 := Equiv.ofBijective _ (cone_coker hA1 R F a ha n)
  have e2 := Equiv.ofBijective _ (cone_coker hA1 R F b hb n)
  have := hCok R a u v b w hpo
  have e3 := Equiv.ofBijective _ (hA1 R (cokernel.map a b u v w) F n)

  have e : HK R (mappingCone a) F n ≃ HK R (mappingCone b) F n := (e1.symm.trans e3.symm).trans e2
  exact ⟨fun h => e.symm.injective.subsingleton, fun h => e.injective.subsingleton⟩
end LateralTheory.E.LeafExcPf
