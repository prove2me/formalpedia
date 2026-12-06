-- Prove2me | solution 1 for GlobalTheory.IdeleTate.Count.exists_sub_mem_latG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:12:17.056659+00:00
-- url     : https://prove2.me/submissions/e59881e1-a556-456a-aca7-359d48a32f13

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Definitions.hex_e5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsInfEqOne
import Definitions.hex_26.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IntegralFiniteAdeleCompactClosedMultiples
import Definitions.hex_b7.hex_d8.Def_ReciprocityTheory_Chebotarev_EulerSum
import Definitions.hex_ac.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleCosetRepresentativesSummable
import Theorems.hex_b6.hex_40.Thm_GlobalTheory_IdeleTate_Count_mem_intAd
import Theorems.hex_73.hex_93.Thm_GlobalTheory_IdeleTate_Count_mem_latG
import Theorems.hex_f2.hex_ca.Thm_GlobalTheory_IdeleTate_Count_repr_inclR
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3c.hex_1f.Thm_GlobalTheory_AdLat_exists_eq_algebraMap_add_nsmul
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IdeleTate GlobalTheory.IdeleTate.Count
open GlobalTheory.Doubling GlobalTheory.IdeleDecay
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.IdeleTate.Count
theorem _root_.solution (z : AE F E) : ∃ x : E, z - inclR (F := F) (AF F) x ∈ latG F E := by
  haveI : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  choose x b hb hx using fun i => GlobalTheory.AdLat.exists_eq_algebraMap_add_nsmul F 1 one_pos ((bas F E).repr z i).2
  refine ⟨(Module.finBasis F E).equivFun.symm x, mem_latG.2 fun i => mem_intAd.2 fun v => ?_⟩
  rw [map_sub, Finsupp.sub_apply, repr_inclR]
  have e : (Module.finBasis F E).repr ((Module.finBasis F E).equivFun.symm x) i = x i :=
    congrFun ((Module.finBasis F E).equivFun.apply_symm_apply x) i
  have e2 : ((bas F E).repr z i - algebraMap F (AF F) (x i)).2 = b i := by
    change ((bas F E).repr z i).2 - algebraMap F (Af F) (x i) = b i
    rw [hx i, one_smul, add_sub_cancel_left]
  rw [e]
  change ((bas F E).repr z i - algebraMap F (AF F) (x i)).2 v ∈ _
  rw [e2]
  exact hb i v
end GlobalTheory.IdeleTate.Count
