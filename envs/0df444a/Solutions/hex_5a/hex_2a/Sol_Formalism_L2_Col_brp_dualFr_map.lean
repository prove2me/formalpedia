-- Prove2me | solution 1 for Formalism.L2.Col.brp_dualFr_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T18:16:38.013713+00:00
-- url     : https://prove2.me/submissions/da64090e-77f7-4833-b9fc-0f895c503c19

import Mathlib
import Definitions.hex_31.hex_ad.Def_Formalism_LocalToGlobal_Columns_SummandSlopeOfThreeLemmas
import Definitions.hex_81.hex_52.Def_Formalism_LocalToGlobal_Columns_BzdConjTTranspose
import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_5d.hex_83.Def_Formalism_MonomialMeanResidues_ZerosPerVariable
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_92.hex_93.Def_Formalism_LocalToGlobal_Columns_BrpStarLatLattice
import Theorems.hex_ba.hex_9e.Thm_Formalism_L2_Col_brpDot_apply
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HN Formalism.HermitianLatticesTheory
variable (K : Type) [Field K] [NumberField K] [StarRing K] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (N : Submodule (𝓞 K) (Fin n → K)) :
    (dualFr N).map ((brpDot K).restrictScalars (𝓞 K)) = Formalism.HN.dualLat N := by
  ext f
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    intro x hx
    obtain ⟨a, ha⟩ := Submodule.mem_one.mp (hφ x hx)
    exact ⟨a, ha⟩
  · intro hf
    have key : brpDot K (fun i => f (Pi.single i 1)) = f := by
      apply (Pi.basisFun K (Fin n)).ext
      intro j
      rw [brpDot_apply, Pi.basisFun_apply, dotProduct_single, mul_one]
    refine ⟨fun i => f (Pi.single i 1), ?_, key⟩
    intro x hx
    rw [Submodule.mem_one]
    obtain ⟨a, ha⟩ := hf x hx
    refine ⟨a, ?_⟩
    have hk := LinearMap.congr_fun key x
    rw [brpDot_apply] at hk
    rw [ha, hk]
end Formalism.L2.Col
