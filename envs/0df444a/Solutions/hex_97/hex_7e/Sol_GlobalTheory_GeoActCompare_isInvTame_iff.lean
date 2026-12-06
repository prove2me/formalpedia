-- Prove2me | solution 1 for GlobalTheory.GeoActCompare.isInvTame_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:27:23.393768+00:00
-- url     : https://prove2.me/submissions/2ae3de9c-c631-4a98-bbb2-d38134fdad12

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
import Theorems.hex_08.hex_68.Thm_GlobalTheory_GeoActCompare_chiW_fixed
import Theorems.hex_2f.hex_62.Thm_GlobalTheory_T_tame_character_from_product
import Theorems.hex_00.hex_25.Thm_GlobalTheory_T_tame_product_character_inverse
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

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
theorem solution {T : CoreJ D} (hT : LawsJ T) {j : ℕ} (hj : InR D j) {Pg : Finset (Formalism.L2.DIV.Pl D.host.E)}
    (hle : ∀ w : ↥Pg, T.Q.l.Mb ≤ w.1.asIdeal) (χ : ∀ w : ↥Pg, (Formalism.L2.DIV.kP w.1)ˣ →* (T.Q.c.F)ˣ) :
    LatticeBasisLifts.IsInvTame T.toCore.σ₀ Pg (T.chiW j T.toCore.σ₀) χ ↔
      LevelLiftConditions.IsInvTame T.σ₀ T.Q.l.Mb (T.Q.l.Mb.map (T.Q.H.bar : 𝓞 D.host.E →+* 𝓞 D.host.E)) (T.chiW j T.σ₀)
        (chiProd hle χ) := by
  exact ⟨GlobalTheory.T.tame_product_character_inverse D T.Q.H T.Q.l Pg hle _ _ _ χ, GlobalTheory.T.tame_character_from_product D T.Q.H T.Q.l Pg hle _ _ _ χ (chiW_fixed hT hj)⟩
