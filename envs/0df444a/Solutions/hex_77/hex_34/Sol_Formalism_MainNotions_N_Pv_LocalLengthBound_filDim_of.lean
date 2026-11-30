-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.filDim_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:24:50.530626+00:00
-- url     : https://prove2.me/submissions/06cf4f64-0b47-4f66-b7ba-8e03c35271cc

import Definitions.hex_ff.hex_67.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkFilLevEq
import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_de.hex_6d.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_FilDimOf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_17.hex_29.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_filLev_eq
import Theorems.hex_98.hex_f7.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_sum_multV
import Theorems.hex_60.hex_b9.Thm_P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_rk__Di_eq_21f580253bd3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Module TensorProduct Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution [NeZero n] (W : LocWach PD LL O v n) (hQ : Formalism.MainNotions.RamifiedCoefficientChains.DdREqDcris PD LL) :
    Formalism.MainNotions.RamifiedCoefficientChains.Sh.FilDim W := by
  intro hCA T hT i τ hOv
  have hK : Function.Bijective (algebraMap K₀ K) := hCA.1
  have hτ : τ.comp (IsScalarTower.toAlgHom Qp K₀ K) = W.emb i := hOv
  refine ⟨?_, ?_⟩
  · rw [rk_ιDi_eq W hK hQ T hT i τ hτ]
    exact ((hQ hK T.V T.ρ hT).2 τ).2.1
  · intro a b hab
    rw [rk_filLev_eq W hK hQ T hT i τ hτ a, rk_filLev_eq W hK hQ T hT i τ hτ b]
    exact (rk_sum_multV (PD := PD) (ρ := T.ρ) (τ := τ) (m := a) (k := b) (hmk := hab)).symm
end Formalism.MainNotions.N.Pv.LocalLengthBound
