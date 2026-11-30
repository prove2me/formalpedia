-- Prove2me | solution 1 for GlobalTheory.Mass.isCompact_stdLevel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:09:16.150812+00:00
-- url     : https://prove2.me/submissions/b8495cb6-7ef5-4172-8083-b844aae968d7

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCompactLatticeStabilizerBoundedReal
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Theorems.hex_79.hex_61.Thm_GlobalTheory_Mass_mem_stdLevel
import Theorems.hex_38.hex_13.Thm_GlobalTheory_Mass_intTens_open_compact
import Theorems.hex_75.hex_94.Thm_GlobalTheory_Mass_topGroup_fin
import Theorems.hex_be.hex_f3.Thm_GlobalTheory_Mass_isOpen_stdLevel
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_82.hex_a9.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_finiteAdeleRing_of_numberField
import Theorems.hex_04.hex_cd.Thm_GlobalTheory_StabCompact_exists_compact_of_entries


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG
open GlobalTheory GlobalTheory.Mass
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain MeasureTheory
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
namespace GlobalTheory.Mass
theorem _root_.solution (hJ : J.det ≠ 0) : IsCompact (stdLevel σ J : Set (HA (Af F) σ J)) := by
  haveI : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
  haveI := topGroup_fin σ J
  haveI := GlobalTheory.AdelicUnitaryTop.t2Space_finiteAdeleRing_of_numberField F
  obtain ⟨C, hC, hCe⟩ := (intTens_open_compact F E).2
  obtain ⟨K, hK, hKe⟩ := GlobalTheory.StabCompact.exists_compact_of_entries (Af F) σ J hJ C hC
  exact hK.of_isClosed_subset ((stdLevel σ J).isClosed_of_isOpen (isOpen_stdLevel σ J))
    fun g hg => hKe g fun i j => hCe _ ((mem_stdLevel σ J g).1 hg i j).1
end GlobalTheory.Mass
