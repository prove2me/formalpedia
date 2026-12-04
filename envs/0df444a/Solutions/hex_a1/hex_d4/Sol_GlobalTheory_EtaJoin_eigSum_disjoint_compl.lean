-- Prove2me | solution 1 for GlobalTheory.EtaJoin.eigSum_disjoint_compl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:25:11.640765+00:00
-- url     : https://prove2.me/submissions/89eedbe0-6737-4efc-aaaf-09f1f21a4858

import Mathlib
import Definitions.hex_31.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_RowsExhaust
import Definitions.hex_20.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverEta
import Definitions.hex_cf.hex_b0.Def_Formalism_SharpRestriction_LevelLetterCocycles_CongruenceSingleEndomorphism
import Definitions.hex_98.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeEigenspaceSumDisjointCompl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef NumberField IsDedekindDomain GlobalTheory.EtaJoin
open GlobalTheory GlobalTheory.EtaJoin
namespace GlobalTheory.EtaJoin
theorem _root_.solution : ∀ (D : D7) (i : D.nd.Loc) (Y : Set (D.nd.X i)),
    Disjoint (D.nd.eigSum i Y) (D.nd.eigSum i Yᶜ) := by
  intro D i Y
  exact (Formalism.MainNotions.PairedCharacterCondition.CongruenceModules.heckeEig_indep (D.nd.T i) (D.nd.act i) (D.nd.T_sep i)).disjoint_biSup_biSup
    disjoint_compl_right
end GlobalTheory.EtaJoin
