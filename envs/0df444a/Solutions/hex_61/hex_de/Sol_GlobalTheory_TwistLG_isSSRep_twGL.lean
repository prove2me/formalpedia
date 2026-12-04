-- Prove2me | solution 1 for GlobalTheory.TwistLG.isSSRep_twGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:17:17.184891+00:00
-- url     : https://prove2.me/submissions/75c2099b-96b7-4a88-9756-4040aee35b7d

import Mathlib
import Definitions.hex_44.hex_87.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BlockSplitAll
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_54.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularOfExt
import Definitions.hex_ca.hex_eb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SSAscent
import Definitions.hex_c8.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContMapRepIotaOQ
import Definitions.hex_91.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalInvariantsMatchSemisimple
import Theorems.hex_44.hex_fe.Thm_GlobalTheory_TwistLG_isInv_twGL_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.RowTie GlobalTheory.SplitRead
noncomputable section
open GlobalTheory GlobalTheory.TwistLG
open Formalism.MainNotions.SumRepresentations.At
variable {Γ : Type} [Group Γ] {k : Type} [Field k] {a : ℕ}
namespace GlobalTheory.TwistLG
theorem _root_.solution (ρ : Γ →* GL (Fin a) k) (χ : Γ →* kˣ) (h : IsSSRep ρ) : IsSSRep (twGL ρ χ) := by
  intro W hW
  obtain ⟨W', h1, h2⟩ := h W ((isInv_twGL_iff ρ χ W).1 hW)
  exact ⟨W', (isInv_twGL_iff ρ χ W').2 h1, h2⟩
end GlobalTheory.TwistLG
