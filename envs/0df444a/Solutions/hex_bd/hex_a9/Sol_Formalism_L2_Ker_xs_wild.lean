-- Prove2me | solution 1 for Formalism.L2.Ker.xs_wild
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:34:43.341503+00:00
-- url     : https://prove2.me/submissions/6688dc5d-bcb7-416c-b847-4cbb52f8514b

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_7b.hex_e1.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_TwistComponentsCompatibleSystem
import Theorems.hex_52.hex_6a.Thm_Formalism_L2_Ker_xs_elt
import Theorems.hex_01.hex_f5.Thm_Formalism_L2_Ker_xs_val
import Theorems.hex_39.hex_cf.Thm_Formalism_L2_Ker_xs_supp
import Theorems.hex_c8.hex_1c.Thm_Formalism_L2_Ker_xs_intU
import Theorems.hex_3e.hex_38.Thm_Formalism_L2_Ker_xs_unit_of_oneAt
import Theorems.hex_a2.hex_35.Thm_Formalism_L2_DIV_b_intU
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f7.hex_0e.Thm_P2M_Formalism_L2_DIV_tpOff_proof__b4afce82c913
import Theorems.hex_d0.hex_ca.Thm_P2M_Formalism_L2_DIV_tpWild_proof__5005395ee64f


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.UG Formalism.UG.P Formalism.L2.GlobalTheoryTheory.FiltrationBoundaryCriterion.CompactFixesLatticeTheory
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace Formalism.L2.Ker
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (a : Eˣ)
    (h : ∀ P : HeightOneSpectrum (𝓞 E), P.asIdeal.under (𝓞 F) = v.asIdeal → OneAt P (a : E)) : locId E v a ∈ wildAt E v := by
  obtain ⟨u, hu⟩ := b_intU _ (xs_intU v a fun P hP => xs_unit_of_oneAt (h P hP))
  rw [← hu]
  apply tpWild_proof' v u (by rw [hu]; exact xs_supp v a)
  intro P
  by_cases hP : P.asIdeal.under (𝓞 F) = v.asIdeal
  · obtain ⟨t, ht, hm⟩ := xs_elt v ((a : E) - 1) (fun P' hP' => (h P' hP').le)
    have e : (u : RInt F E) - 1 = t := Subtype.ext (by
      show ((u : RInt F E) : AfE F E) - 1 = t
      have h1 : ((u : RInt F E) : AfE F E) = ((locId E v a : (AfE F E)ˣ) : AfE F E) := congrArg Units.val hu
      rw [h1, ht, xs_val, TensorProduct.sub_tmul, ← locId_one (E := E) v]
      ring)
    rw [e]
    exact hm P (h P hP)
  · exact tpOff_proof' v P hP u (by rw [hu]; exact xs_supp v a)
end Formalism.L2.Ker
