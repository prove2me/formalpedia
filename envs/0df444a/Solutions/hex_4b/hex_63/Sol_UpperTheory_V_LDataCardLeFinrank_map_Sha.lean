-- Prove2me | solution 1 for UpperTheory.V.LDataCardLeFinrank.map_Sha
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:21:35.961261+00:00
-- url     : https://prove2.me/submissions/2d9d4d98-ba2a-4d8f-89c1-eea7af8f19ef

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
import Theorems.hex_ac.hex_bf.Thm_KStar_Schema_IsCost_map
import Theorems.hex_d0.hex_1b.Thm_ReciprocityTheory_Gal_continuous_toGS
import Theorems.hex_3b.hex_e8.Thm_UpperTheory_V_LDataCardLeFinrank_contTw
import Theorems.hex_78.hex_5f.Thm_UpperTheory_V_LDataCardLeFinrank_shaInfl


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
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] {l : ℕ} [Fact l.Prime]
namespace UpperTheory.V.LDataCardLeFinrank
theorem _root_.solution (D : LData F Ω l) (e : ℤ) :
    (Sha D e).map (resH1 (qzTw D e) (toGS Ω _) (continuous_toGS Ω _)) =
      ShaAbs ((qzTw D e).comp (toGS Ω _)) (Above F l) := by
  rw [← D.hS]
  exact shaInfl F Ω D.S D.A D.hA _ _ _ (contTw F Ω l D e).1
end UpperTheory.V.LDataCardLeFinrank
