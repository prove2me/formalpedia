-- Prove2me | solution 2 for UpperTheory.GalN.relW_of_aw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T18:45:47.671994+00:00
-- url     : https://prove2.me/submissions/8c00a648-3b37-4382-89f9-f2248db3b42c

import Definitions.hex_53.hex_68.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_WeightsConj
import Definitions.hex_45.hex_07.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_AdmissibleTemperedUnramified
import Definitions.hex_d1.hex_a3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_CuspAOfAb
import Theorems.hex_8b.hex_c4.Thm_UpperTheory_GalN_Aw_dim
import Theorems.hex_d7.hex_dc.Thm_UpperTheory_GalN_spl_iff
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_63.hex_13.Thm_GlobalTheory_WeilDeligne_WD_inePol_of_mem_Ine
import Theorems.hex_db.hex_4f.Thm_UpperTheory_GalN_RelA_sum
import Theorems.hex_74.hex_24.Thm_UpperTheory_GalN_RelW_sum
import Theorems.hex_07.hex_94.Thm_UpperTheory_Lit_Car_RelA_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.MainNotions.N
open GlobalTheory GlobalTheory.WeilDeligne UpperTheory.Lit.Car
open UpperTheory UpperTheory.GalN
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}
namespace UpperTheory.GalN
theorem _root_.solution (T : GlobalTheory.RowTie.WDTie N A) {w : PlE H} {x y : A.LP w} (h : Aw (T.e w x) (T.e w y)) : RelW N A x y := by
  refine ⟨by rw [← T.dim, ← T.dim, h.dim], fun σ hσ => ?_, fun m => (T.e w).injective (h.n0 ((T.mono0 w y).1 m)),
    fun u c t γ hγ hm hs => ?_⟩
  · rw [T.inePol _ _ σ hσ, T.inePol _ _ σ hσ, WD.inePol_of_mem_Ine _ hσ, WD.inePol_of_mem_Ine _ hσ, h.pol]
  · rw [spl_iff T, T.sum] at hs ⊢
    rw [T.inePol _ _ γ hγ, T.sum] at hm
    exact h.spl _ c t γ hγ hm hs
end UpperTheory.GalN
