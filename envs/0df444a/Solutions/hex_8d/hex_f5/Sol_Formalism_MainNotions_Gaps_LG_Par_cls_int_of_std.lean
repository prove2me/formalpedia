-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LG.Par.cls_int_of_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:05:25.583145+00:00
-- url     : https://prove2.me/submissions/0efeb615-1fab-4bf2-8148-aa04677b0d90

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_b5.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_ClassSet
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_f0.hex_3e.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapCls
import Theorems.hex_4a.hex_d1.Thm_Formalism_MainNotions_Gaps_LG_Par_cls_Lb_entries
import Theorems.hex_e3.hex_8f.Thm_Formalism_MainNotions_Gaps_LG_cls_map_intOE
import Theorems.hex_6c.hex_ee.Thm_Formalism_UG_P_afsplit_one_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LG
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.UG.P
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {k : ℕ}
open Formalism.MainNotions.Gaps.LG.Par
variable (P : Par F E k)
namespace Formalism.MainNotions.Gaps.LG.Par
theorem _root_.solution (hJ : P.J = 1) : ∀ x ∈ P.Lb, x ∈ dualSet (P.σ : E →+* E) P.J P.Lb := by
  intro y hy x hx
  rw [hJ]
  show hform (P.σ : E →+* E) 1 x y ∈ intOE E
  unfold hform
  refine Subring.sum_mem _ fun i _ => Subring.sum_mem _ fun j _ =>
    mul_mem (mul_mem (cls_map_intOE _ (P.cls_Lb_entries x hx i)) (afsplit_one_mem _ i j)) (P.cls_Lb_entries y hy j)
end Formalism.MainNotions.Gaps.LG.Par
