-- Prove2me | solution 1 for Formalism.L2.G.Model.nabla_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T08:58:07.995051+00:00
-- url     : https://prove2.me/submissions/44e1acad-2057-4120-979f-46c7a214b5ef

import Definitions.hex_51.hex_0f.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SpanTopOf
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_13.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_ExistsHypothesesNonempty
import Definitions.hex_5f.hex_7b.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_Sandwich
import Theorems.hex_3e.hex_2a.Thm_Formalism_L2_G_Model_sw_applyWord_mem
import Theorems.hex_0e.hex_f3.Thm_Formalism_L2_G_Model_top_coord
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_36.hex_04.Thm_Formalism_GradedWeylDivisibility_dualWeylMap
import Theorems.hex_48.hex_23.Thm_Formalism_GradedWeylDivisibility_lclosedeq_applyWord_map
import Theorems.hex_d6.hex_b7.Thm_Formalism_L2_G_Model_rel_mon
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (k : ℕ) (ν : Fin k → ℕ)
variable {k ν}
namespace Formalism.L2.G.Model
theorem _root_.solution [CharZero (KK O)] (hν : Antitone ν) (x0 : MvPolynomial (Fin k × Fin k) O)
    (hx0 : x0 ∈ dualWeyl O k k ν) :
    (⟨map (algebraMap O (KK O)) x0, dualWeylMap O (KK O) (algebraMap O (KK O)) k k ν x0 hx0⟩ : VK (KK O) k ν) ∈
      Nabla (O := O) (EV (KK O) k ν) (fun a => (ν a : ℤ)) (hwV (KK O) k ν hν) := by
  intro u hu
  obtain ⟨w, hwu⟩ := rel_mon (K := KK O) (k := k) (ν := ν) u hu
  have hy0 : applyWord O w x0 ∈ dualWeyl O k k ν := sw_applyWord_mem O ν w x0 hx0
  obtain ⟨c, z, hz, hzeq⟩ := top_coord O hν (applyWord O w x0) hy0
  refine ⟨c, ?_⟩
  have e : u ⟨map (algebraMap O (KK O)) x0, dualWeylMap O (KK O) (algebraMap O (KK O)) k k ν x0 hx0⟩ -
      (algebraMap O (KK O) c) • hwV (KK O) k ν hν = z := by
    apply Subtype.ext
    rw [Submodule.coe_sub, Submodule.coe_smul, hwu, hzeq, ← lclosedeq_applyWord_map]
    rfl
  rw [e]
  exact hz
end Formalism.L2.G.Model
