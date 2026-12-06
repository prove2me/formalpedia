-- Prove2me | solution 1 for GlobalTheory.BCT.OrbProd.orbTerm_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:42:30.324821+00:00
-- url     : https://prove2.me/submissions/b9c9e07e-cd9f-4d1a-a562-ad1e27e5a492

import Mathlib
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_b0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubgroupAverageLinearTranslateConstStatement
import Definitions.hex_08.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubgroupAverageProdMulEqMulStatement
import Definitions.hex_ef.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralProductGroup
import Theorems.hex_c3.hex_38.Thm_GlobalTheory_BCT_OrbProd_map_conj_self
import Theorems.hex_32.hex_3b.Thm_GlobalTheory_BCT_OrbProd_conj_cpt
import Theorems.hex_45.hex_64.Thm_GlobalTheory_BCT_OrbProd_map_conj_mul_three_subgroup_of_mem
import Theorems.hex_27.hex_15.Thm_GlobalTheory_BCT_OrbProd_fun_inv
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_b6.hex_db.Thm_GlobalTheory_T_subgroupAverage_linear_translate_const
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.OrbProd
variable {G : Type} [Group G]
variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
namespace GlobalTheory.BCT.OrbProd
theorem _root_.solution (θ : G →* G) (K : Subgroup G) (δ : G) (f : G → ℂ)
    (hf : ∀ x : G, (rStab fun k : K => f ((x * k)⁻¹ * δ * θ (x * k))).index ≠ 0)
    {t k : G} (ht : t ∈ twCent θ δ) (hk : k ∈ K) (x : G) :
    orbTerm θ K δ f (t * x * k) = orbTerm θ K δ f x := by
  unfold orbTerm
  have e1 : twCent θ δ ⊓ (K.map (MulAut.conj x).toMonoidHom).map (MulAut.conj t).toMonoidHom =
      (twCent θ δ ⊓ K.map (MulAut.conj x).toMonoidHom).map (MulAut.conj t).toMonoidHom := by
    rw [Subgroup.map_inf_eq _ _ _ (MulAut.conj t).injective, map_conj_self _ ht]
  have e2 := Subgroup.relIndex_map_map_of_injective (twCent θ δ ⊓ K.map (MulAut.conj x).toMonoidHom)
    (cptPart (twCent θ δ)) (f := (MulAut.conj t).toMonoidHom) (MulAut.conj t).injective
  rw [conj_cpt _ ht] at e2
  rw [map_conj_mul_three_subgroup_of_mem K hk, e1, e2, fun_inv θ K δ f ht hk x]
  congr 1
  exact (GlobalTheory.T.subgroupAverage_linear_translate_const K (fun k2 : K => f ((x * k2)⁻¹ * δ * θ (x * k2))) (fun k2 : K => f ((x * k2)⁻¹ * δ * θ (x * k2))) 0 ⟨k, hk⟩ (hf x) (hf x)).2.2.1
end GlobalTheory.BCT.OrbProd
