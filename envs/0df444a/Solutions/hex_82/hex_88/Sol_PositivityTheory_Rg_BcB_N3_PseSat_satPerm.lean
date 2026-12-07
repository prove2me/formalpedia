-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.N3.PseSat.satPerm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:20:09.03496+00:00
-- url     : https://prove2.me/submissions/1391d67c-f51b-4e21-bc62-47cc87592bda

import Definitions.hex_e8.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_StageLift
import Definitions.hex_c6.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSatakeParameterOfIsSubquotientOfInjective
import Definitions.hex_ed.hex_af.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_PseSat
import Theorems.hex_16.hex_19.Thm_PositivityTheory_Rg_BcB_N3_PseSat_injective_of_ne_zero
import Theorems.hex_3b.hex_11.Thm_PositivityTheory_Rg_BcB_N3_PseSat_isSubquotient_of_injective
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e0.hex_5f.Thm_GlobalTheory_CompanionTheory_SphSupp_isSatakeParameter_of_isSubquotient
import Theorems.hex_25.hex_c8.Thm_GlobalTheory_CompanionTheory_SphSupp_isSpherical_iff_fixedVectors
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_45.hex_95.Thm_GroundTheory_Automorphic_Spherical_satakeParameter_unique
import Theorems.hex_b3.hex_50.Thm_GroundTheory_Automorphic_injective_of_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel MeasureTheory
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.N3 PositivityTheory.Rg.BcB.N3.PseSat
open PositivityTheory.Rg.BcB.N3 PositivityTheory.Rg.BcB.N3.Pse
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.Rg.BcB.N3.PseSat
theorem _root_.solution : SatPerm k := by
  intro n ξ η V _ _ π hs hi hsph hq ⟨f, hf⟩
  have hinj := injective_of_ne_zero hi f hf
  have hq' := isSubquotient_of_injective f hinj
  borelize (GL (Fin n) k)
  have h1 := GlobalTheory.CompanionTheory.SphSupp.isSatakeParameter_of_isSubquotient (k := k) ξ hq (μ := Measure.haar)
  have h2 := GlobalTheory.CompanionTheory.SphSupp.isSatakeParameter_of_isSubquotient (k := k) η hq' (μ := Measure.haar)
  have hK := (GlobalTheory.CompanionTheory.SphSupp.isSpherical_iff_fixedVectors π).1 hsph
  exact GroundTheory.Automorphic.Spherical.satakeParameter_unique hK h1 h2
end PositivityTheory.Rg.BcB.N3.PseSat
