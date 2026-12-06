-- Prove2me | solution 1 for UpperTheory.V.Hi.JEx.char_triv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T22:26:12.197284+00:00
-- url     : https://prove2.me/submissions/a4ee12cd-b0b7-4513-9f38-2440854ac72a

import Definitions.hex_d1.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_Distinct
import Definitions.hex_43.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_ContinuousResP
import Definitions.hex_8c.hex_77.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_WeilGroupDenseInGaloisGroup
import Definitions.hex_3b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRootOfUnityFixedDvdWeilGroupDegreeStatement
import Definitions.hex_5f.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_HeckePolynomialTorsion_EqOnTors
import Theorems.hex_f2.hex_31.Thm_Formalism_HC_D7_ord_eq
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_ee.hex_f2.Thm_GlobalTheory_SmGL_ord_eq_one
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_f8.hex_f2.Thm_GlobalTheory_WeilDeligne_Weil_le_Dec
import Theorems.hex_94.hex_2a.Thm_GlobalTheory_WeilDeligne_exists_eq_zpow_mul
import Theorems.hex_97.hex_c2.Thm_UpperTheory_V_Hi_GlAx_unif_spec
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_03.hex_8c.Thm_UpperTheory_weil_group_dense_in_galois_group


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.SmGL UpperTheory.V UpperTheory.V.Hi
open UpperTheory.V.W (Plc)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.V UpperTheory.V.Hi UpperTheory.V.Hi.JEx
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
  {A : ValuationSubring Ω} {w : Plc F} (h : IsPlaceOver A w)
namespace UpperTheory.V.Hi.JEx
theorem _root_.solution {a : Weil h →* (w.adicCompletion F)ˣ} (ha : IsLocalArtin h a) {B : Type} [Group B]
    (χ : Dec (F := F) A →* B) (hχ : IsLocallyConstant χ) (hI : ∀ g : Dec (F := F) A, (g : G F Ω) ∈ Ine (F := F) A → χ g = 1)
    (s : Weil h) (hs : a s = unif _) (h1 : χ (Subgroup.inclusion (Weil_le_Dec h) s) = 1) : χ = 1 := by
  have hd : DenseRange (Subgroup.inclusion (Weil_le_Dec h)) := UpperTheory.weil_group_dense_in_galois_group F Ω w A h
  have hdeg : deg s⁻¹ = 1 := by
    rw [deg_inv, ← ha.ord_eq, hs]
    exact ord_eq_one GlAx.unif_spec
  letI : TopologicalSpace B := ⊥
  haveI : DiscreteTopology B := ⟨rfl⟩
  have := hd.equalizer hχ.continuous (continuous_const (y := (1 : B))) (funext fun t => by
    obtain ⟨τ, hτ⟩ := exists_eq_zpow_mul hdeg t
    change χ (Subgroup.inclusion (Weil_le_Dec h) t) = 1
    rw [hτ, map_mul, map_mul, map_zpow, map_zpow, map_inv, map_inv, h1, inv_one, one_zpow, one_mul]
    exact hI _ τ.2)
  exact MonoidHom.ext fun g => congrFun this g
end UpperTheory.V.Hi.JEx
