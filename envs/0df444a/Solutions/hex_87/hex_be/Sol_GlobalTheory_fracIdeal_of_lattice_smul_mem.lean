-- Prove2me | solution 1 for GlobalTheory.fracIdeal_of_lattice_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:40:47.132938+00:00
-- url     : https://prove2.me/submissions/c67cd5c0-08d5-48a2-b0b5-554c3f4651a4

import Mathlib
import Definitions.hex_ff.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinHeightSmulInvariant
import Definitions.hex_c4.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsEvEqProdNormZpow
import Definitions.hex_84.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicCharacterFrequenciesAndConductorProduct
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_59.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsBisTail
import Definitions.hex_b9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeVectorContentIdealExists
import Theorems.hex_a4.hex_e9.Thm_GlobalTheory_fracIdeal_smul_mem_exists
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_0c.hex_ee.Thm_GlobalTheory_DualFamily_span_eq_top
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_e7.hex_b2.Thm_GlobalTheory_ThetaTranslSpan_span_eq_top
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
open IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (n : ℕ) (L : Submodule (𝓞 E) (Fin n → E)),
    Submodule.IsLattice E L → ∀ u : Fin n → E, u ≠ 0 →
      ∃ I : FractionalIdeal (𝓞 E)⁰ E, I ≠ 0 ∧ ∀ c : E, c ∈ I ↔ c • u ∈ L := by
  intro E _ _ n L hL u hu
  let f : E →ₗ[𝓞 E] (Fin n → E) := (LinearMap.toSpanSingleton E (Fin n → E) u).restrictScalars (𝓞 E)
  have hf : Function.Injective f := smul_left_injective E hu
  let M : Submodule (𝓞 E) E := L.comap f
  have hLn : IsNoetherian (𝓞 E) L := isNoetherian_of_fg_of_noetherian L hL.fg
  have hMfg : M.FG := by
    apply Submodule.fg_of_fg_map_injective f hf
    exact isNoetherian_submodule.mp hLn _ (Submodule.map_comap_le f L)
  have hfr : IsFractional (𝓞 E)⁰ M := FractionalIdeal.isFractional_of_fg hMfg
  let I : FractionalIdeal (𝓞 E)⁰ E := ⟨M, hfr⟩
  refine ⟨I, ?_, fun c => Iff.rfl⟩
  have hu' : u ∈ Submodule.span E (L : Set (Fin n → E)) := by
    rw [hL.span_eq_top]; exact Submodule.mem_top
  obtain ⟨d, hd, hdu⟩ := fracIdeal_smul_mem_exists L u hu'
  intro h0
  have hmem : algebraMap (𝓞 E) E d ∈ I := by
    show algebraMap (𝓞 E) E d • u ∈ L
    rw [algebraMap_smul]; exact hdu
  rw [h0, FractionalIdeal.mem_zero_iff] at hmem
  exact hd ((map_eq_zero_iff _ (IsFractionRing.injective (𝓞 E) E)).mp hmem)
end GlobalTheory
