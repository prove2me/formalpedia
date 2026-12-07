-- Prove2me | solution 1 for GlobalTheory.XTermFinParts.exists_openCompact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:15:51.894487+00:00
-- url     : https://prove2.me/submissions/8a83be04-0696-438c-bd46-7e2d9c33f412

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationLeviIntegralImports
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_60.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAddCharSymplecticLocalLatticeEqOne
import Definitions.hex_fb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPrimeAdditiveCharacterUnramified
import Definitions.hex_2d.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPosNatMemOpenAdeleSubgroup
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCompactLatticeStabilizerBoundedReal
import Definitions.hex_af.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanCommutingIsometriesBounded
import Definitions.hex_15.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedNormCompactPreimage
import Definitions.hex_eb.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCompletionStableBaseChange
import Definitions.hex_09.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaFinite
import Theorems.hex_fd.hex_83.Thm_GlobalTheory_XTermFinParts_isOpen_intA
import Theorems.hex_ab.hex_52.Thm_GlobalTheory_XTermFinParts_exists_factorial
import Theorems.hex_ed.hex_e7.Thm_GlobalTheory_XTermFinParts_isCompact_mul_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi
import Theorems.hex_b3.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hsub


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
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.XTermFinParts
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.XTermFinParts
theorem _root_.solution {κ : Type} [Fintype κ] {N : Set (κ → Af F)} (hN : N ∈ 𝓝 (0 : κ → Af F)) :
    ∃ L : AddSubgroup (κ → Af F), IsOpen (L : Set (κ → Af F)) ∧ IsCompact (L : Set (κ → Af F)) ∧ (L : Set _) ⊆ N := by
  rw [nhds_pi, Filter.mem_pi'] at hN
  obtain ⟨I, t, ht, hsub⟩ := hN
  obtain ⟨n, hn⟩ := exists_factorial (F := F) (N := ⋂ i, t i) (Filter.iInter_mem.2 ht)
  have hx : ((n.factorial : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  let L₀ : AddSubgroup (Af F) := (intA F).comap (AddMonoidHom.mulLeft (algebraMap F (Af F) ((n.factorial : ℕ) : F)⁻¹))
  refine ⟨AddSubgroup.pi Set.univ fun _ => L₀, ?_, ?_, fun y hy => hsub fun i _ => ?_⟩
  · exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_intA.preimage (continuous_const_mul _)
  · exact isCompact_univ_pi fun _ => isCompact_mul_mem (inv_ne_zero hx)
  · have := Set.mem_iInter.1 (hn _ (hy i trivial)) i
    rwa [AddMonoidHom.coe_mulLeft, ← mul_assoc, ← map_natCast (algebraMap F (Af F)), ← map_mul, mul_inv_cancel₀ hx,
      map_one, one_mul] at this
end GlobalTheory.XTermFinParts
