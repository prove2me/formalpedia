-- Prove2me | solution 1 for Formalism.MainNotions.N.K.Font.chiRat_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:48:00.565757+00:00
-- url     : https://prove2.me/submissions/bf40b57b-5a8f-455b-a380-a609f22a862d

import Definitions.hex_8d.hex_f1.Def_Formalism_AdmissibleDesigns_MultVZeroOfSubsingleton
import Definitions.hex_7c.hex_bc.Def_Formalism_AdmissibleDesigns_LocCont
import Definitions.hex_0b.hex_78.Def_Formalism_AdmissibleDesigns_MsContW
import Definitions.hex_16.hex_5b.Def_Formalism_AdmissibleDesigns_IsDROfWpIso
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_d9.hex_11.Thm_Formalism_MainNotions_N_K_Norm_IsConjM_comp
import Theorems.hex_08.hex_6c.Thm_Formalism_MainNotions_N_K_Norm_IsConjM_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
set_option synthInstance.maxHeartbeats 400000
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.Font
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KHf Formalism.MainNotions.N.KDim NumberField IsDedekindDomain Formalism.NG Formalism.BasicNotions
variable {D : D7} (i : D.nd.Loc)
  (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
namespace Formalism.MainNotions.N.K.Font
theorem _root_.solution (c : ℕ) : Continuous (chiRatO D.nd i c) := by
  have e : (fun g : GE D.nd => (((chiU D.nd i c * (chiU D.nd i 1)⁻¹) g : (D.nd.O i)ˣ) : D.nd.O i)) =
      fun g => ((chiU D.nd i c g : (D.nd.O i)ˣ) : D.nd.O i) * ((chiU D.nd i 1 g⁻¹ : (D.nd.O i)ˣ) : D.nd.O i) := by
    funext g
    rw [MonoidHom.mul_apply, MonoidHom.inv_apply, map_inv, Units.val_mul]
  have hχ : Continuous fun g : GE D.nd => (((chiU D.nd i c * (chiU D.nd i 1)⁻¹) g : (D.nd.O i)ˣ) : D.nd.O i) := by
    rw [e]
    exact (D.nd.chi_cont i c).mul ((D.nd.chi_cont i 1).comp continuous_inv)
  show Continuous fun g => (((chiU D.nd i c * (chiU D.nd i 1)⁻¹) g : (D.nd.O i)ˣ) : D.nd.O i) •
    ((1 : GE D.nd →* Matrix (Fin 1) (Fin 1) (D.nd.O i)) g)
  exact hχ.smul (continuous_const : Continuous fun _ : GE D.nd => (1 : Matrix (Fin 1) (Fin 1) (D.nd.O i)))
end Formalism.MainNotions.N.K.Font
