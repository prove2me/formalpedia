-- Prove2me | solution 1 for GlobalTheory.Mem.Chr.DetGroupModel.unif_not_mem_unitIdl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:12:02.089354+00:00
-- url     : https://prove2.me/submissions/0e7b63e0-eb0a-4b6f-979d-ebef2178523e

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_92.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PowEqOneOfUnitary
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DeterminantCharacterUnitaryApply
import Theorems.hex_7d.hex_1c.Thm_GlobalTheory_Mem_Chr_DetGroupModel_valAt_loc_self
import Theorems.hex_0c.hex_11.Thm_GlobalTheory_Mem_Chr_DetGroupModel_valuation_unif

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
theorem _root_.solution (v : HeightOneSpectrum (𝓞 L)) : localIdele L v (atFin v (unif v)) ∉ unitIdl L := by
  intro h
  have h1 : valAt v (localIdele L v (atFin v (unif v))) = 1 := h v
  rw [valAt_loc_self, valuation_unif, ← WithZero.exp_zero, WithZero.exp_inj] at h1
  omega
end GlobalTheory.Mem.Chr.DetGroupModel
