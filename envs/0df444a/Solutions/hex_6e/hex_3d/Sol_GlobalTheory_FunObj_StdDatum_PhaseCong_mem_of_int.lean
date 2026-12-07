-- Prove2me | solution 1 for GlobalTheory.FunObj.StdDatum.PhaseCong.mem_of_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:15:16.766028+00:00
-- url     : https://prove2.me/submissions/676b51df-5ffd-4d85-8b6e-647d3114d583

import Mathlib
import Definitions.hex_3f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVecEq
import Definitions.hex_df.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLine
import Definitions.hex_bc.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumUnderAdelicPairModulusOne
import Definitions.hex_6d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryHeckeCharacterValues
import Definitions.hex_2a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PtHomInjective
import Definitions.hex_3e.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualSkewIdealLatticeIsSelfDualStatement
import Definitions.hex_91.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerCongruentOfCommutatorPhaseEq
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_e2.hex_86.Thm_GlobalTheory_ThetaConj_IsLat_conj
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_1b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_add_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise nonZeroDivisors
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum GlobalTheory.NormSum GlobalTheory.FunObj.StdDatum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
noncomputable section
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.StdDatum GlobalTheory.FunObj.StdDatum.PhaseCong
variable {D : D7}
namespace GlobalTheory.FunObj.StdDatum.PhaseCong
theorem _root_.solution {𝔪 : Ideal (𝓞 D.host.E)} (h1 : IsCoprime 𝔪 (D.host.conj • 𝔪)) (h2 : IsCoprime 𝔪 D.host.𝔟)
    {e : D.host.E} (he : e ∈ skewCoef D 𝔪) (hi : IsIntegral ℤ e) :
    ∃ m ∈ 𝔪, algebraMap (𝓞 D.host.E) D.host.E m = e := by
  obtain ⟨μ, hμ, β, hβ, hμβ⟩ := Ideal.isCoprime_iff_exists.1 h2
  obtain ⟨μ', hμ', ν, hν, hμν⟩ := Ideal.isCoprime_iff_exists.1 h1
  obtain ⟨m, hm, hme⟩ := he β hβ ν hν
  let o : 𝓞 D.host.E := ⟨e, hi⟩
  have ho : algebraMap (𝓞 D.host.E) D.host.E o = e := rfl
  refine ⟨o * μ + o * β * μ' + m, add_mem (add_mem (Ideal.mul_mem_left _ _ hμ) (Ideal.mul_mem_left _ _ hμ')) hm, ?_⟩
  have ea : algebraMap (𝓞 D.host.E) D.host.E μ + algebraMap (𝓞 D.host.E) D.host.E β = 1 := by
    rw [← map_add, hμβ, map_one]
  have eb : algebraMap (𝓞 D.host.E) D.host.E μ' + algebraMap (𝓞 D.host.E) D.host.E ν = 1 := by
    rw [← map_add, hμν, map_one]
  rw [map_add, map_add, hme, map_mul, map_mul, map_mul, ho]
  linear_combination e * ea + e * algebraMap (𝓞 D.host.E) D.host.E β * eb
end GlobalTheory.FunObj.StdDatum.PhaseCong
