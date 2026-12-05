-- Prove2me | solution 1 for GlobalTheory.DefU.ClassFin.toGL_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T22:49:55.84451+00:00
-- url     : https://prove2.me/submissions/ded0eba9-fb6e-42f3-9d39-45314ede5e09

import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_9c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryClassSetFinite
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_63.hex_51.Thm_GlobalTheory_FockCompare_RealAction_unitary_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_1d.hex_15.Thm_GlobalTheory_UnitaryBC_conjAd_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU GlobalTheory.LFun
open scoped TensorProduct Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory GlobalTheory.DefU GlobalTheory.DefU.ClassFin
variable (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ)
variable {E n}
namespace GlobalTheory.DefU.ClassFin
theorem _root_.solution (t : HF E n) (ht : t ∈ GlobalTheory.Mass.ratIn (AFr E) (sg E) (1 : Matrix (Fin n) (Fin n) E)) :
    ∃ γ ∈ ratU E n, GeneralLinearGroup.map (pFin E) γ.1 = toGL E n t := by
  obtain ⟨γ₀, hγ₀, e⟩ := ht
  have hu : cT ((sg E : E →+* E)) γ₀.val * 1 * γ₀.val = 1 := hγ₀
  rw [mul_one] at hu
  have hm : ratGL E n γ₀ ∈ UA E n := by
    change cT (conjAd E) (γ₀.val.map (algebraMap E (Ad E))) * 1 * γ₀.val.map (algebraMap E (Ad E)) = 1
    rw [mul_one]
    exact unitary_map (algebraMap E (Ad E)) (sg E : E →+* E) (conjAd E) (fun y => (conjAd_algebraMap y).symm) _ hu
  refine ⟨⟨_, hm⟩, ⟨γ₀, rfl⟩, ?_⟩
  have e' : t.1 = Formalism.UG.bc (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.inclR (AFr E)) γ₀ := e.symm
  refine Units.ext (Matrix.ext fun i j => ?_)
  change algebraMap E (Af E) (γ₀.val i j) = AEq (t.1.val i j)
  rw [e']
  change _ = toFinAd (Fr E) E ((1 : AFr E) ⊗ₜ[Fr E] (γ₀.val i j))
  rw [toFinAd_tmul, map_one, one_mul]
end GlobalTheory.DefU.ClassFin
