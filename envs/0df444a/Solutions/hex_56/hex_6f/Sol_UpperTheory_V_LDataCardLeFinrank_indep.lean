-- Prove2me | solution 1 for UpperTheory.V.LDataCardLeFinrank.indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:56:15.964175+00:00
-- url     : https://prove2.me/submissions/5fb9fdaf-c13b-4952-bb2d-ec2705e390dc

import Mathlib
import Definitions.hex_80.hex_ef.Def_Development_AutomorphicArithmetic_CharacterBoxes_ExistsPageN
import Definitions.hex_14.hex_be.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_NonemptyH0GlobalEquivGaloisImage
import Definitions.hex_4d.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_InfUnram
import Definitions.hex_d3.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_ShaInfl
import Definitions.hex_de.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_VLenIndep
import Definitions.hex_98.hex_42.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_ImageConj
import Definitions.hex_2c.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_GalTransport
import Definitions.hex_fb.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_PlaceTransport
import Definitions.hex_4b.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_ShaAbsRes
import Definitions.hex_8e.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_ShaLenEqShaInv
import Theorems.hex_7e.hex_ed.Thm_UpperTheory_V_LDataCardLeFinrank_shaLen_congr
import Theorems.hex_53.hex_c2.Thm_UpperTheory_V_LDataCardLeFinrank_imageConj
import Theorems.hex_0b.hex_b2.Thm_UpperTheory_V_LDataCardLeFinrank_local_H0_length_eq_sum
import Theorems.hex_08.hex_97.Thm_UpperTheory_V_LDataCardLeFinrank_vLenIndep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.GaloisCohomology
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.LDataCardLeFinrank
namespace UpperTheory.V.LDataCardLeFinrank
theorem _root_.solution : Indep := fun F Ω _ _ _ _ _ l _ D D' e => by
  refine ⟨shaLen_congr (RingEquiv.refl F) D D' e, (vLenIndep F Ω l D D' e).2, ?_⟩
  have hS := (vLenIndep F Ω l D D' e).1
  rw [local_H0_length_eq_sum, local_H0_length_eq_sum]
  refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun v => by rw [hS]) _ _ fun v => ?_
  rw [(imageConj F Ω l v.1 _ _ (D.hA v) (D'.hA ⟨v.1, hS ▸ v.2⟩)).1]
  rfl
end UpperTheory.V.LDataCardLeFinrank
