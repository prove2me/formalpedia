-- Prove2me | solution 1 for GlobalTheory.SkewSelfDualInert.latLoc_le_of_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T00:42:36.864786+00:00
-- url     : https://prove2.me/submissions/7bdf4c41-c51a-41c1-99f8-69a3cef87715

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_b8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaIsotropicStabilizerInertPlace
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_ea.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeSelfDualEverywhere
import Definitions.hex_e3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceSplitOrInert
import Definitions.hex_24.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegerAddConjEqOneUnramifiedCm
import Definitions.hex_ae.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfSkewHermitianSelfDualLatticeSpace
import Definitions.hex_0f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSkewScalarSelfDualAtPlace
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
noncomputable section
open GlobalTheory GlobalTheory.SkewSelfDualInert
open Formalism.UG
open scoped nonZeroDivisors
namespace GlobalTheory.SkewSelfDualInert
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (n : ℕ)
    (v : HeightOneSpectrum (𝓞 F)) (m : 𝓞 F), m ∉ v.asIdeal → ∀ (L L' : Submodule (𝓞 E) (Fin n → E)),
    (∀ x ∈ L, algebraMap (𝓞 F) (𝓞 E) m • x ∈ L') → latLoc F L v ≤ latLoc F L' v := by
  intro F E _ _ _ _ _ n v m hm L L' h y hy
  have hval : v.valuation F (m : F) = 1 := by
    rw [HeightOneSpectrum.valuation_of_algebraMap]
    exact le_antisymm (v.intValuation_le_one m) (not_lt.1 fun h => hm ((v.intValuation_lt_one_iff_mem m).1 h))
  have hm0 : (m : F) ≠ 0 := fun h0 => by rw [h0, map_zero] at hval; exact zero_ne_one hval
  set c : Fv F v := (algebraMap F (Fv F v) (m : F))⁻¹ with hcdef
  have hv1 : Valued.v (algebraMap F (Fv F v) (m : F)) = 1 := by
    rw [← hval]; exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v (m : F)
  have hc : c ∈ v.adicCompletionIntegers F := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, hcdef, map_inv₀, hv1, inv_one]
  have hmc : algebraMap F (Fv F v) (m : F) * c = 1 :=
    mul_inv_cancel₀ ((map_ne_zero _).2 hm0)
  have hco : ((algebraMap (𝓞 F) (𝓞 E) m : 𝓞 E) : E) = algebraMap F E (m : F) := by
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (𝓞 F) F E]; rfl
  refine latLoc_induction (p := fun y => y ∈ latLoc F L' v) (fun a ha x hx => ?_) (zero_mem _)
    (fun _ _ => add_mem) (fun _ => neg_mem) hy
  have e : (fun i => a ⊗ₜ[F] x i) = fun i => (a * c) ⊗ₜ[F] (algebraMap (𝓞 F) (𝓞 E) m • x) i := by
    funext i
    have : (algebraMap (𝓞 F) (𝓞 E) m • x) i = (m : F) • x i := by
      rw [Pi.smul_apply, Algebra.smul_def, Algebra.smul_def]
      exact congrArg (· * x i) hco
    rw [this, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm, mul_assoc, mul_comm c, hmc, mul_one]
  rw [e]
  exact tmul_mem_latLoc (mul_mem ha hc) (h x hx)
end GlobalTheory.SkewSelfDualInert
