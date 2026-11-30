-- Prove2me | solution 1 for Formalism.MainNotions.JumpSetsAlt.crysRepE_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:05:34.465339+00:00
-- url     : https://prove2.me/submissions/a858605f-6329-4ab6-97d5-e0c4dae5f052

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_e2.hex_68.Def_Formalism_SharpRestriction_Divisibility_JumpSets

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.JumpSetsAlt
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.UG TensorProduct Finset NumberField IsDedekindDomain
attribute [instance] Prov.instO Prov.domO Prov.dvrO Prov.czO Prov.algZ Prov.topO Prov.instGf Prov.instHk Prov.algHk
  Prov.modHk Prov.towHk
variable {D : D7}
namespace Formalism.MainNotions.JumpSetsAlt
theorem _root_.solution {X : Prov D} {l : ℕ} [Fact l.Prime] {n : ℕ} {Wt : DV.EmbC D → Fin n → ℤ} {P : ResRep D l}
    (hP : P ∈ crysRepE X l Wt) (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E l) :
    (fun g : ↥(DecW D w) => P g) ∈ crysRepW X l w hw Wt := by
  obtain ⟨r, rfl, hr⟩ := hP
  exact ⟨r.comp (DecW D w).subtype, rfl, hr w hw⟩
end Formalism.MainNotions.JumpSetsAlt
