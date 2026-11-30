-- Prove2me | solution 1 for GlobalTheory.Mem.Chr.DetGroupModel.valAt_loc_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:59:26.698185+00:00
-- url     : https://prove2.me/submissions/c770cbdc-662f-47b7-a855-4c46cd51d19b

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_92.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PowEqOneOfUnitary
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DeterminantCharacterUnitaryApply
import Theorems.hex_7d.hex_0d.Thm_GlobalTheory_Mem_Chr_DetGroupModel_loc_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Chr.DetGroupModel
variable {L : Type} [Field L] [NumberField L]
namespace GlobalTheory.Mem.Chr.DetGroupModel
theorem _root_.solution (v : HeightOneSpectrum (𝓞 L)) (k : Lˣ) :
    valAt v (localIdele L v (atFin v k)) = v.valuation L (k : L) := by
  show Valued.v (((localIdele L v _ : Ideles L) : AdeleRing (𝓞 L) L).2 v) = _
  rw [loc_self]
  exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v _
end GlobalTheory.Mem.Chr.DetGroupModel
