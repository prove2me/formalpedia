-- Prove2me | solution 1 for GlobalTheory.ClassScalarValue.mIdx_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T14:23:09.570961+00:00
-- url     : https://prove2.me/submissions/4090d9c9-f288-48ac-aee9-8390917498d2

import Mathlib
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_fd.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSpanDetSetIffAdelicLatticeValuationStatement
import Definitions.hex_d9.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNumeratorIdealOfAntiInvariantDivisorStatement
import Definitions.hex_7b.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelicCharacterEqProdUnramifiedValueZpowStatement
import Definitions.hex_c1.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceIdempotentComponentsConjValuationStatement
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_b8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePlaceIdempotentBaseChangeAdeles
import Definitions.hex_89.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharEqProdLocalComponentsApproximating
import Definitions.hex_d5.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdentityClassLatticeEqSelfDualFrameLattice
import Definitions.hex_a1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_NotIsOfFinOrderUnitQuot
import Definitions.hex_c5.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelValuesThird
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ClassScalarValue
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR Formalism.IndefR.Links
  Formalism.L2.JoinChr Formalism.L2.Host Formalism.L2.Pj GlobalTheory.IdemSupport
open scoped TensorProduct Matrix nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.ClassScalarValue
theorem _root_.solution {E : Type} [Field E] [NumberField E] {n : ℕ} (Λ : GenLat E n) {N : ℕ} (r : ℕ) (hN : N ≠ 0) :
    Λ.mIdx N r ≠ 0 := by
  refine pow_ne_zero _ ?_
  have hfg : (stdLat E n).FG := Submodule.fg_pi fun _ => by
    rw [Submodule.one_eq_span]; exact Submodule.fg_span_singleton _
  have : Module.Finite (𝓞 E) (stdLat E n) := Module.Finite.iff_fg.2 hfg
  have : Module.Finite ℤ (stdLat E n) := Module.Finite.trans (𝓞 E) _
  have : AddGroup.FG (stdLat E n).toAddSubgroup := Module.Finite.iff_addGroup_fg.1 this
  have h1 : (Ideal.span {(N : 𝓞 E)} • stdLat E n).toAddSubgroup.relIndex (stdLat E n).toAddSubgroup ≠ 0 := by
    have := AddSubgroup.finiteIndex_range_nsmulAddMonoidHom_of_fg (stdLat E n).toAddSubgroup hN
    refine (AddSubgroup.finiteIndex_of_le (H := (nsmulAddMonoidHom N).range) ?_).index_ne_zero
    rintro _ ⟨x, rfl⟩
    change ((N • x : (stdLat E n).toAddSubgroup) : Fin n → E) ∈ Ideal.span {(N : 𝓞 E)} • stdLat E n
    rw [AddSubgroupClass.coe_nsmul, ← Nat.cast_smul_eq_nsmul (𝓞 E)]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) x.2
  exact fun h0 => h1 (AddSubgroup.relIndex_eq_zero_of_le_right (inf_le_right : Λ.Ln ≤ stdLat E n) h0)
end GlobalTheory.ClassScalarValue
