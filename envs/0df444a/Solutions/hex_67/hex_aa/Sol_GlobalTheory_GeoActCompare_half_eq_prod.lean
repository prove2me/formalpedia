-- Prove2me | solution 1 for GlobalTheory.GeoActCompare.half_eq_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T21:26:32.467747+00:00
-- url     : https://prove2.me/submissions/a491603f-2729-4dcf-9b52-f75a4562aeb7

import Mathlib
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorResIEqResS
import Definitions.hex_be.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfOfBasePins
import Definitions.hex_1b.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeBasisHermitianSpaceStatement
import Definitions.hex_d1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedLatticeStabilizerIffBasisIntegralStatement
import Definitions.hex_cd.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralAdelicCoordinatesLatticeModStatement
import Definitions.hex_89.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelGroupMatrixIsomorphismStatement
import Definitions.hex_4f.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameProductCharacterInverseStatement
import Definitions.hex_e1.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameCharacterFromProductStatement
import Definitions.hex_59.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeoLevelActionIffGeoAct
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_79.hex_73.Thm_GlobalTheory_CoverHalf_eq_prod_of_squarefree
import Theorems.hex_45.hex_8a.Thm_GlobalTheory_CoverHalf_squarefree_span_g
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GeoActCompare
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
  Formalism.IndefR.Lev GlobalTheory.IndefiniteRowSideFullHecke
open GlobalTheory.FormTies (levFull)
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.GeoActCompare
theorem _root_.solution {T : CoreJ D} (hT : LawsJ T) {Pg : Finset (Formalism.L2.DIV.Pl D.host.E)}
    (hPg : ∀ w, w ∈ Pg ↔ T.Q.l.Mb ≤ w.asIdeal) : T.Q.l.Mb = ∏ w ∈ Pg, w.asIdeal := by
  refine GlobalTheory.CoverHalf.eq_prod_of_squarefree ?_ Pg hPg
  have h := GlobalTheory.CoverHalf.squarefree_span_g D
  rw [← hT.pins.2.1.1, ← T.Q.l.prod] at h
  exact h.of_mul_left
end GlobalTheory.GeoActCompare
