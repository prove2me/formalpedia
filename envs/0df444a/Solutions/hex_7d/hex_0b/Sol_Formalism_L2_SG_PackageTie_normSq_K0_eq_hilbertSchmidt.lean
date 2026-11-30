-- Prove2me | solution 1 for Formalism.L2.SG.PackageTie.normSq_K0_eq_hilbertSchmidt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:55:33.919795+00:00
-- url     : https://prove2.me/submissions/ddce39c4-46f8-4c78-a8f0-b986a0d375e5

import Mathlib
import Definitions.hex_15.hex_24.Def_Formalism_HermitianCurvature_StatementPB
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_cc.hex_66.Def_Formalism_LocalRingCardinality_DataParamsS
import Definitions.hex_24.hex_41.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PackageTie
import Theorems.hex_55.hex_c6.Thm_Formalism_L2_SG_PackageTie_summable_ind
import Theorems.hex_2c.hex_1c.Thm_Formalism_L2_SG_PackageTie_K_eq_Kmat
import Theorems.hex_87.hex_b0.Thm_Formalism_L2_SG_PackageTie_K0_eq_K_of_degSet_eq_zero
import Theorems.hex_5e.hex_f2.Thm_Formalism_L2_SG_PackageTie_idDeg_of
import Theorems.hex_47.hex_15.Thm_Formalism_L2_SG_PackageTie_part_deg_eq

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PackageTie
open Formalism.MainNotions.S Formalism.MainNotions.S.Draft Formalism.BasicNotions
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} {Word Tau : Type} [Fintype Tau] {hc : Word → Tau → HCParam R}
  {s : SData R F E sig Word Tau hc} {u u' : Word}
  {τ Rw I H H₁ : Type} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  {X : Formalism.FourierDecayAlt.PB.Terms τ Rw I H H₁} {e : τ ≃ s.Term u u'} {J : (s.Cu u' →L[ℂ] s.Cu u) →ₗ[ℂ] H}
namespace Formalism.L2.SG.PackageTie
theorem _root_.solution (hT : TieAt s u u' X e J) (hexp : KExpansion s u u') (habs : KAbsConv s u u')
    (hid : ∀ t : s.Term u u', s.isId t → s.Gterm t = 0) (hK2 : Kpp s u u' = 0) :
    ‖X.K0‖ ^ 2 = hsNormSq (Kmat s u u') := by
  have hs := summable_ind hT habs
  have hdeg : X.part X.degSet = 0 := by rw [part_deg_eq hT habs, hK2, map_zero]
  rw [K0_eq_K_of_degSet_eq_zero hs (idDeg_of hT hid) hdeg, K_eq_Kmat hT hexp]
  exact hT.1 _
end Formalism.L2.SG.PackageTie
