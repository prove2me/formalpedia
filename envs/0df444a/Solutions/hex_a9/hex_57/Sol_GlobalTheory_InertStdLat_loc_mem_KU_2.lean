-- Prove2me | solution 2 for GlobalTheory.InertStdLat.loc_mem_KU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:18:25.506643+00:00
-- url     : https://prove2.me/submissions/b55dc5cf-480c-4e60-8c1c-e1a92f32adf4

import Mathlib
import Definitions.hex_62.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertLocalMemIntegralPointsOfLatticeStabilizer
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_2d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CommuteOfTrivOutside
import Definitions.hex_a7.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxCompactOfTrivOutsideLocalIntegral
import Definitions.hex_52.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteInertHeckeSupportCosets
import Definitions.hex_3d.hex_65.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertDatumLocalStdLatticeStabilizerMemMaxCompact
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_0d.hex_9b.Thm_GlobalTheory_InertKU_loc_mem_KU
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.InertStdLat
theorem _root_.solution : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (v : HeightOneSpectrum (𝓞 (maximalRealSubfield L))) (w : HeightOneSpectrum (𝓞 L)) (Dv : InertDatum L n v w) (κ : GAf L n), κ ∈ Umax L n → ∀ hκ : Dv.loc κ ∈ Formalism.UG.GU Dv.σw n, (⟨Dv.loc κ, hκ⟩ : Formalism.UG.GU Dv.σw n) ∈ Formalism.UG.KU Dv.σw n :=
  GlobalTheory.InertKU.loc_mem_KU
end GlobalTheory.InertStdLat
