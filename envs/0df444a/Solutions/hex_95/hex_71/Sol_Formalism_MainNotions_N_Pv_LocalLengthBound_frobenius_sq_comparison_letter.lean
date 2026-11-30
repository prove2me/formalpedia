-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.frobenius_sq_comparison_letter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:26:55.885803+00:00
-- url     : https://prove2.me/submissions/b666228c-04cc-494f-a5cc-76358daa46d3

import Definitions.hex_49.hex_67.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsInIInPNPowSmulSubMap
import Definitions.hex_ec.hex_b7.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_FrobeniusSqComparisonLetter
import Theorems.hex_c1.hex_78.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_NDl_DL
import Theorems.hex_37.hex_69.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_cmpD_of_mem
import Theorems.hex_19.hex_77.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_cmp_mem_letter
import Theorems.hex_5f.hex_32.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ArcF__VB_letter_eff9eda2e326


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution (T : LocLat G Qp LL O) (c : ZMod n) {y : W.DD T}
    (hy : y ∈ Formalism.MainNotions.RamifiedCoefficientChains.S9.NDl W T (c - 1 - 1 - 1)) :
    φVB PD (LL := LL) (V := T.V) (φVB PD (LL := LL) (V := T.V) (Formalism.MainNotions.ArcLiftingSetup.cmpD W T y)) ∈
      DcrisL PD T.ρ (W.emb (c - 1)) := by
  have h0 : Formalism.MainNotions.ArcLiftingSetup.cmpD W T y ∈ DcrisL PD T.ρ (W.emb (c - 1 - 1 - 1)) := by
    rw [Formalism.MainNotions.UnusedSlot80.ArcF.cmpD_of_mem W T (NDl_N W T hy)]
    exact Formalism.MainNotions.UnusedSlot80.ArcF.cmp_mem_letter W T _ (NDl_N W T hy) (NDl_DL W T hy).1
  have h2 := Formalism.MainNotions.UnusedSlot80.ArcF.φVB_letter W T _ (Formalism.MainNotions.UnusedSlot80.ArcF.φVB_letter W T _ h0)
  have e : c - 1 - 1 - 1 + 1 + 1 = c - 1 := by ring
  rw [e] at h2
  exact h2
end Formalism.MainNotions.N.Pv.LocalLengthBound
