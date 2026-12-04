-- Prove2me | solution 1 for GlobalTheory.EtaJoinSum.mem_gK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:45:00.849478+00:00
-- url     : https://prove2.me/submissions/c4a059aa-6834-4c21-b47a-50b49ffe25c8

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
theorem _root_.solution (T : NormalizedLocalCompatibility D M) {j : ℕ} {w : D.what₂.places.Pl} (i : {i // i ∈ D.nd.locs j w})
    (Y : Set (D.nd.X i.1)) (z : T.B.V j w) :
    z ∈ gK T i Y ↔ ∃ y ∈ D.nd.eigSum i.1 Y, T.Psi j w i.1 i.2 y = z := by
  haveI : RingHomSurjective (T.phK j w i.1 i.2).toRingHom := ⟨(T.phK j w i.1 i.2).surjective⟩
  unfold gK
  exact Submodule.mem_map
end GlobalTheory.EtaJoinSum
