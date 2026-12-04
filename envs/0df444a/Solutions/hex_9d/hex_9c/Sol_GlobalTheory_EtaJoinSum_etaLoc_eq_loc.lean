-- Prove2me | solution 1 for GlobalTheory.EtaJoinSum.etaLoc_eq_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T04:41:26.127995+00:00
-- url     : https://prove2.me/submissions/61b7ec24-5fb4-4ca5-a58a-7ea8efdaa94d

import Mathlib
import Definitions.hex_31.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_RowsExhaust
import Definitions.hex_20.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverEta
import Definitions.hex_27.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormalizedLengthLatticeQuotientBaseChangeEqStatement
import Definitions.hex_de.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeProjectionBaseChangeDvrCommStatement
import Definitions.hex_39.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeInfSubspaceBaseChangeDvrStatement
import Definitions.hex_be.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CongruenceLengthFinsetSupEqSumStatement
import Definitions.hex_ad.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralFormLatticeEqSumLocalisedLatticesStatement
import Definitions.hex_5f.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeEigenspaceSumDisjointComplStatement
import Definitions.hex_9c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffEmbeddingIntegersResCharUnitStatement
import Definitions.hex_a9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteLengthLatticeProjectionQuotientStatement
import Definitions.hex_90.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodEigSumSupComplEigSumEqTopStatement
import Definitions.hex_53.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalFormEqSumLocalisationProjectionsStatement
import Definitions.hex_94.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FgInfSupOfIsComplStatement
import Definitions.hex_7a.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanImageSemilinearLatticeEqStatement
import Definitions.hex_d4.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DisjointFinsetSupOfSupIndepSupStatement
import Definitions.hex_55.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLocalCongruenceLengthEqRationalLength
import Theorems.hex_b9.hex_84.Thm_GlobalTheory_EtaJoinSum_length_loc
import Theorems.hex_20.hex_6d.Thm_Formalism_L2_NCov_length_quot_natCast


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef NumberField IsDedekindDomain GlobalTheory.EtaJoin
noncomputable section
open GlobalTheory GlobalTheory.EtaJoinSum
variable {D : D7} {M : MtFam D}
namespace GlobalTheory.EtaJoinSum
theorem _root_.solution (T : NormalizedLocalCompatibility D M) {j : ℕ} {w : D.what₂.places.Pl} (i : {i // i ∈ D.nd.locs j w}) :
    D.nd.etaLoc i.1 = ((qLen ((gK T i ↑(D.nd.Zgood i.1)).restrictScalars (T.B.Oc j w)) (lO T i)
      ((gK T i (↑(D.nd.Zgood i.1))ᶜ).restrictScalars (T.B.Oc j w))).toNat : ℚ) /
      ((Module.length (T.B.Oc j w) (T.B.Oc j w ⧸ Ideal.span {((D.what₂.places.resChar w : ℕ) : T.B.Oc j w)})).toNat : ℚ) := by
  have hl : D.nd.l i.1 = D.what₂.places.resChar w := by
    rw [← D.nd.w_l i.1, ((D.nd.locs_mem j w i.1).1 i.2).2]
  rw [length_loc, NCov.length_quot_natCast (T.phO j w i.1 i.2), ← hl]
  rfl
end GlobalTheory.EtaJoinSum
