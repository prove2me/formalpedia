-- Prove2me | solution 1 for GlobalTheory.Per.cenCo_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T08:00:13.874712+00:00
-- url     : https://prove2.me/submissions/5e4fddfe-ba16-40e1-a953-e325086932f9

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_08.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OffCharsSeparates
import Definitions.hex_0c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemberDatumOfFlagTie
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
import Theorems.hex_f4.hex_24.Thm_GlobalTheory_Per_star_lineNorm
import Theorems.hex_d1.hex_4f.Thm_GlobalTheory_DualPairCheck_cA_incA
import Theorems.hex_2c.hex_eb.Thm_GlobalTheory_DualPairCheck_star_purely_imaginary_eq_neg
import Theorems.hex_ce.hex_5d.Thm_GlobalTheory_DualPairCheck_trace_cA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData (hA vecA actV)
open GlobalTheory.IndefiniteRowSideFullHecke.HeisenbergWeilMatrices (gramA gramInvA idemFin idemInf IsProbPair)
open GlobalTheory.BesselCompare (eMat)
open GlobalTheory.WeilTieCompare (kap kapT IsChange)
open scoped TensorProduct
open GlobalTheory GlobalTheory.Per
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.Per
theorem _root_.solution (L : HSp D) (c : D.host.E) (t : AE D) : cenCo L c (cA D t) = -cenCo L c t := by
  have h1 : star (D.host.xi0 * (c * star c) * lineNorm L) = -(D.host.xi0 * (c * star c) * lineNorm L) := by
    rw [star_mul', star_mul', star_mul', star_star, star_lineNorm, DualPairCheck.star_purely_imaginary_eq_neg]; ring
  have h2 : incA D (D.host.xi0 * (c * star c) * lineNorm L) * cA D t =
      -cA D (incA D (D.host.xi0 * (c * star c) * lineNorm L) * t) := by
    rw [(cA D).map_mul, DualPairCheck.cA_incA, h1, (incA D).map_neg]; ring
  unfold cenCo
  rw [h2, LinearMap.map_neg, DualPairCheck.trace_cA, mul_neg]
end GlobalTheory.Per
