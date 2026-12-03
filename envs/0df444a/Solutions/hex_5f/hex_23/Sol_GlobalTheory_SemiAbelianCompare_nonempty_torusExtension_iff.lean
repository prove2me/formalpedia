-- Prove2me | solution 1 for GlobalTheory.SemiAbelianCompare.nonempty_torusExtension_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:31:25.550273+00:00
-- url     : https://prove2.me/submissions/39f98535-7cf0-4b8d-b9e5-e6a90ecd8a4d

import Mathlib
import Definitions.hex_e2.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_AbelianSchemeQuotients_IsAbelianScheme
import Definitions.hex_87.hex_6b.Def_Development_AbelianVarietyTheory_BlockTheory_AbelianSchemeLaw_SemiAbelianSchemes
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Definitions.hex_0b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_QuasiCompactIffLocallyOfFinitePresentation
import Theorems.hex_bb.hex_38.Thm_GlobalTheory_SemiAbelianCompare_isTorusExtension_iff
import Theorems.hex_a0.hex_5d.Thm_GlobalTheory_SemiAbelianCompare_isCommMonObj_of_torusExtension

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G
open GlobalTheory GlobalTheory.SemiAbelianCompare
namespace GlobalTheory.SemiAbelianCompare
theorem _root_.solution {k : Type} [Field k] (G : Over (Spec (CommRingCat.of k)))
    [GrpObj G] : Nonempty (Semi.TorusExtension G) ↔ IndefiniteRowSideFullHecke.SemiAbelianSchemes.IsTorusExtension G :=
  ⟨fun ⟨E⟩ => (isTorusExtension_iff G).1 ⟨isCommMonObj_of_torusExtension E, ⟨E⟩⟩,
    fun h => ((isTorusExtension_iff G).2 h).2⟩
end GlobalTheory.SemiAbelianCompare
