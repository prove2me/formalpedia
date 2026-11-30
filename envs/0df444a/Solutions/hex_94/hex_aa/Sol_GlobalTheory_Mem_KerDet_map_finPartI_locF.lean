-- Prove2me | solution 1 for GlobalTheory.Mem.KerDet.map_finPartI_locF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:09:38.312604+00:00
-- url     : https://prove2.me/submissions/2b942621-0546-4687-8ff0-c30488995500

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_52.hex_59.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitary
import Definitions.hex_9a.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnitsStatement
import Definitions.hex_de.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryDeterminantKernelOpenAndFactor
import Theorems.hex_24.hex_e4.Thm_GlobalTheory_Mem_KerDet_finPartI_localIdele

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.KerDet
variable {L : Type} [Field L] [NumberField L]
namespace GlobalTheory.Mem.KerDet
theorem _root_.solution {F : Type} [Field F] [NumberField F] [Algebra F L] {χ : HChar L} (h : χ.TrivOn F)
    (v : HeightOneSpectrum (𝓞 F)) (k : Fˣ) : χ.1 (finPartI L (locF F v k)) = 1 := by
  have h1 := h.1 v k
  unfold HChar.resFin at h1
  rw [MonoidHom.finsetProd_apply] at h1
  unfold locF
  rw [map_prod, map_prod, ← h1]
  exact Finset.prod_congr rfl fun Q _ => congrArg χ.1 (finPartI_localIdele Q _)
end GlobalTheory.Mem.KerDet
