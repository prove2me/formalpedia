-- Prove2me | solution 1 for GlobalTheory.LocalInvEta.noLocalInvariants_everywhere
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:18:37.325728+00:00
-- url     : https://prove2.me/submissions/9e453c16-cf19-42bf-86b3-1a75ba9fafa0

import Mathlib
import Definitions.hex_44.hex_87.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BlockSplitAll
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_54.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularOfExt
import Definitions.hex_ca.hex_eb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SSAscent
import Definitions.hex_b7.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalInvariantsMatchSemisimpleStatement
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RootsCharpolySmulMatrix
import Definitions.hex_62.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PowFinrankEqZeroOfIsNilpotent
import Definitions.hex_f4.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularDefinite
import Definitions.hex_2f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolyFactorizationSemisimpleStatement
import Definitions.hex_37.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_H0WeightPartNoInvariantsStatement
import Definitions.hex_dd.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_H0TateDualNoInvariantsStatement
import Definitions.hex_38.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NoLocalInvariantsEverywhere
import Theorems.hex_12.hex_af.Thm_GlobalTheory_LocalInvEta_noLocalInv_cusp
import Theorems.hex_53.hex_7d.Thm_GlobalTheory_LocalInvEta_etaType_of_tie
import Theorems.hex_19.hex_d6.Thm_GlobalTheory_LocalInv_temperedSizes_of_tie
import Theorems.hex_c4.hex_08.Thm_GlobalTheory_LocalInv_weightRegular_definite
import Theorems.hex_0b.hex_41.Thm_GlobalTheory_RowTie_eigLaws_of_wdTie
import Theorems.hex_7f.hex_e0.Thm_GlobalTheory_T_H0_coefRep_T2_subtype_eq_bot_of_noInv_matT
import Theorems.hex_e4.hex_d6.Thm_GlobalTheory_T_H0_weight_part_no_invariants
import Theorems.hex_20.hex_7d.Thm_GlobalTheory_T_charpoly_factorization_semisimple
import Theorems.hex_50.hex_5d.Thm_GlobalTheory_T_local_invariants_match_semisimple


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.RowTie GlobalTheory.SplitRead
namespace GlobalTheory.LocalInvEta
theorem _root_.solution : ∀ (D : D7) (T : WDTie D.nd D.naut), Formalism.MainNotions.SumRepresentations.tie0 D → Formalism.MainNotions.SumRepresentations.adm2 D → Formalism.MainNotions.SumRepresentations.adm5 D → Formalism.MainNotions.SumRepresentations.adm7 D → MuInt D.nd D.naut → GlobalTheory.LocalInv.GoodCuspidal D.nd D.naut → GlobalTheory.LocalInv.EigAway D.nd D.naut T.eig → GlobalTheory.LocalInv.EigAbove D.nd D.naut T.eig → Formalism.MainNotions.SumRepresentations.CuspidalGaloisUnramified D := by
  intro D T htie h2 h5 h7 _ hG hA hAb i r hr x hx ρ hss hchar w
  have hcusp : GlobalTheory.IndefiniteRowSideFullHecke.NoLocalInvariantsRankParts.IsCuspPoint D.nd D.naut i x := by
    rcases hx with ⟨hz, Sig, h1, h2⟩ | h
    · exact ⟨hz, Sig, h1, hG i x Sig h1 h2⟩
    · exact h
  have hcont := GlobalTheory.T.charpoly_factorization_semisimple D h5 i x (r x) (hr x) ρ hss hchar
  have hrank : GlobalTheory.IndefiniteRowSideFullHecke.NoLocalInvariantsRankParts.IsRankPart D.nd i x ρ :=
    ⟨hcont, hss, fun w hw B σ hB hσ => by rw [← hchar σ]; exact (hr x).2.2 w hw B σ hB hσ⟩
  have hLG : GlobalTheory.LocalInvEta.LocalGlobalEta D.nd D.naut := GlobalTheory.T.local_invariants_match_semisimple D htie h2 h5
  have hT : GlobalTheory.IndefiniteRowSideFullHecke.TemperedRepresentations.Tempered D.nd D.naut := fun a ha π hc hra => h7 a π ha hc hra
  have hno := GlobalTheory.LocalInvEta.noLocalInv_cusp D.nd D.naut T.eig hT hLG
    (GlobalTheory.RowTie.eigLaws_of_wdTie _ _ _ _ _ T) hA hAb (GlobalTheory.LocalInv.temperedSizes_of_tie _ _ _ _ _ T)
    (GlobalTheory.LocalInvEta.etaType_of_tie D htie) (GlobalTheory.LocalInv.weightRegular_definite D) i x hcusp ρ hrank w
  exact ⟨GlobalTheory.T.H0_weight_part_no_invariants _ _ _ _ i ρ _ hno.1, GlobalTheory.T.H0_coefRep_T2_subtype_eq_bot_of_noInv_matT _ _ _ _ i ρ _ hno.2⟩
end GlobalTheory.LocalInvEta
