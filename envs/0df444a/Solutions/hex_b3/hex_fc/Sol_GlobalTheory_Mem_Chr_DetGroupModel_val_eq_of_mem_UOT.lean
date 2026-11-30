-- Prove2me | solution 1 for GlobalTheory.Mem.Chr.DetGroupModel.val_eq_of_mem_UOT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:32:21.280217+00:00
-- url     : https://prove2.me/submissions/13ce8bad-9187-45a7-8274-e2de3c7ae378

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_92.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PowEqOneOfUnitary
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DeterminantCharacterUnitaryApply
import Theorems.hex_44.hex_24.Thm_GlobalTheory_Mem_Chr_DetGroupModel_val_eq_of_mem_KD
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_0d.hex_19.Thm_GlobalTheory_Mem_Chr_mem_UOT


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
variable {R : Ranks} (H : Formalism.BasicNotions.Host R)
namespace GlobalTheory.Mem.Chr.DetGroupModel
theorem _root_.solution {w w' : HeightOneSpectrum (𝓞 H.E)} (h : ConjPl H.conj.toRingEquiv w w') {a : Ideles H.E}
    (ha : (QuotientGroup.mk a : DtT H) ∈ UOT H) : valAt w a = valAt w' a := by
  obtain ⟨u, hu, e⟩ := (mem_UOT H).1 ha
  have h1 := val_eq_of_mem_KD H h (QuotientGroup.eq.1 e)
  have hu' : u⁻¹ ∈ unitIdl H.E := (unitIdl H.E).inv_mem hu
  have e1 : valAt w u⁻¹ = 1 := hu' w
  have e2 : valAt w' u⁻¹ = 1 := hu' w'
  rwa [map_mul, map_mul, e1, e2, one_mul, one_mul] at h1
end GlobalTheory.Mem.Chr.DetGroupModel
