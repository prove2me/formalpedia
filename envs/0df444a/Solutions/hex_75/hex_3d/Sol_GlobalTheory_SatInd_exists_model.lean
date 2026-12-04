-- Prove2me | solution 1 for GlobalTheory.SatInd.exists_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:11:51.743166+00:00
-- url     : https://prove2.me/submissions/abd15028-07be-4c6f-a120-ac65cef9fb6e

import Mathlib
import Definitions.hex_c9.hex_da.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsUnitarisableTrivChar
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_1b.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSubquotientOfSameSphericalHeckeEigenvalues
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SatakeParameterOfSpherical
import Definitions.hex_7c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFixedIff
import Definitions.hex_bd.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviIntegralFacts
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_75.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalHeckeValuesSameParameters
import Definitions.hex_f9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SatakeParametersOfTwist
import Definitions.hex_f1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SatakeParameterSphericalProductSpehQuotients
import Theorems.hex_cb.hex_c1.Thm_Formalism_HC_D7_exists_rep
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_5e.hex_75.Thm_Formalism_UG_Final_SphericalExists
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_fc.hex_21.Thm_GlobalTheory_LFun_IsSatVecGL_of_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_LFun_IsSatVecU_of_map
import Theorems.hex_7c.hex_0b.Thm_GlobalTheory_LFun_isSatVecGL_of_isSpherical
import Theorems.hex_03.hex_35.Thm_GlobalTheory_LGrp_isSpherical_iff
import Theorems.hex_fb.hex_f3.Thm_GlobalTheory_LocLanglands_Laws_exists_rep
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_a4.hex_ea.Thm_GlobalTheory_SmGL_SphCompletion_isSpherical_iff
import Theorems.hex_d9.hex_90.Thm_GlobalTheory_SmGL_SphCompletion_law_completion
import Theorems.hex_d4.hex_88.Thm_GlobalTheory_SmGL_isSmooth_parInd
import Theorems.hex_bc.hex_21.Thm_GlobalTheory_SmGL_mem_borel
import Theorems.hex_69.hex_68.Thm_GlobalTheory_SmGL_parInd_law
import Theorems.hex_03.hex_8f.Thm_GlobalTheory_WeilDeligne_WD_exists_rep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.UG GlobalTheory.PRep GlobalTheory.LFun GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil
open scoped TensorProduct
open GlobalTheory GlobalTheory.SatInd
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.WeylGL
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {n : ℕ}
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable {c : ℕ} {N : Fin c → ℕ} (h : ∑ i, N i = n)
omit h
namespace GlobalTheory.SatInd
theorem _root_.solution {S : Multiset ℂˣ} (hS : S.card = n) :
    ∃ (X : Type) (_ : AddCommGroup X) (_ : Module ℂ X) (R : Representation ℂ (GL (Fin n) (w.adicCompletion E)) X)
      (β : Fin n → ℂˣ) (l : X →ₗ[ℂ] ℂ) (y : X), IsSmooth R ∧ Finset.univ.val.map β = S ∧ IsSatVecGL w R y S ∧ l y = 1 ∧
        ∀ g, IsUpperB E w g → ∀ z, l (R g z) = chiDelta E w (fun i => (β i : ℂ)) g * l z := by
  obtain ⟨β, rfl⟩ : ∃ β : Fin n → ℂˣ, Finset.univ.val.map β = S := by
    obtain ⟨l, rfl⟩ := Quot.exists_rep S
    obtain rfl : l.length = n := hS
    exact ⟨l.get, by rw [Fin.univ_val_map, List.ofFn_get]; rfl⟩
  obtain ⟨φ, hφ, hφ1, -⟩ := Final.SphericalExists E w n (fun i => (β i : ℂ)) fun i => (β i).ne_zero
  obtain ⟨y, -, rfl⟩ := (SphCompletion.isSpherical_iff E w n β φ).1 hφ
  refine ⟨_, _, _, prinSeries fun i => unrChar (w.adicCompletion E) (β i), β,
    LinearMap.proj 1 ∘ₗ Submodule.subtype _ ∘ₗ Submodule.subtype _, y, isSmooth_parInd _ _, rfl, ?_, hφ1,
    fun g hg z => ?_⟩
  · exact IsSatVecGL.of_map (ρ' := rightReg ℂ _ ℂ) ((Submodule.subtype _).comp (Submodule.subtype _))
      (fun _ _ => rfl) (fun u v e => Subtype.ext (Subtype.ext e))
      (isSatVecGL_of_isSpherical hφ fun e => one_ne_zero (hφ1.symm.trans (congrFun e 1)))
  · have := (parInd_law _ _ z ⟨g, (mem_borel _).2 hg⟩ 1).trans
      (SphCompletion.law_completion w n β ⟨g, (mem_borel _).2 hg⟩ _)
    rw [mul_one] at this
    exact (congrArg z.1.1 (one_mul _)).trans this
end GlobalTheory.SatInd
