-- Prove2me | solution 1 for GlobalTheory.LvT.Built.ValLat.mem_localization_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:21:26.527084+00:00
-- url     : https://prove2.me/submissions/0d5a8c25-80a7-4ce5-91e8-9177a531b250

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_04.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ConjugatePrimeBoundPointKernelOfCoefficientKerne
import Definitions.hex_4c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvTrKEmbGLApply
import Definitions.hex_30.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TilLatticesOfLevel
import Definitions.hex_9b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PlacesOverConjPrimes
import Definitions.hex_d5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmulMemLocPOfVal
import Definitions.hex_28.hex_ac.Def_Formalism_LocalToGlobal_Columns_BtExistsSmulLeOfFg
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh
import Definitions.hex_07.hex_55.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairBDual
import Definitions.hex_76.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemClosureIff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_98.hex_a2.Thm_Formalism_L2_DIV_lc_mem_locP
import Theorems.hex_24.hex_82.Thm_GlobalTheory_JetOpWeylLat_smul_mem_localizationAt_of_valuation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.ValLat
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem.Col2
open Formalism.MainNotions.product_first_zeroth_parts (Ow blk IntSpan)
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
namespace GlobalTheory.LvT.Built.ValLat
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) (x : E) :
    x ∈ localization₂ P.asIdeal (1 : Submodule (𝓞 E) E) ↔ P.valuation E x ≤ 1 := by
  constructor
  · intro hx
    obtain ⟨s, hs, h⟩ := (lc_mem_locP P _ _).1 hx
    obtain ⟨r, hr⟩ := Submodule.mem_one.1 h
    have h1 : P.valuation E (algebraMap (𝓞 E) E s) = 1 := (P.valuation_eq_one_iff_notMem).2 hs
    have h2 : P.valuation E (algebraMap (𝓞 E) E r) ≤ 1 := P.valuation_le_one (K := E) r
    rwa [hr, Algebra.smul_def, map_mul, h1, one_mul] at h2
  · intro hx
    have := GlobalTheory.JetOpWeylLat.smul_mem_localizationAt_of_valuation P (T := (1 : Submodule (𝓞 E) E)) hx (Submodule.one_le.1 le_rfl)
    rwa [smul_eq_mul, mul_one] at this
end GlobalTheory.LvT.Built.ValLat
