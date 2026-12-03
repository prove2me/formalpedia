-- Prove2me | solution 1 for Formalism.L2.G.Model.sandwichO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:07:48.790617+00:00
-- url     : https://prove2.me/submissions/0ac28d65-4563-4313-b66e-31437003b5cf

import Definitions.hex_51.hex_0f.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SpanTopOf
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_13.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_ExistsHypothesesNonempty
import Definitions.hex_5f.hex_7b.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_Sandwich
import Theorems.hex_76.hex_49.Thm_Formalism_L2_G_Model_sw_map_smul
import Theorems.hex_fe.hex_66.Thm_Formalism_L2_G_Model_delta_le
import Theorems.hex_76.hex_27.Thm_Formalism_L2_G_Model_nabla_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e3.hex_10.Thm_Formalism_L2_G_Model_isIrrHW
import Theorems.hex_f4.hex_af.Thm_Formalism_MainNotions_G_GLWeightTheory_dvr_fraction_field_char_zero_prime
import Theorems.hex_1b.hex_33.Thm_Formalism_MainNotions_G_GLWeightTheory_nabla_delta_comparison_field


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
namespace Formalism.L2.G.Model
theorem _root_.solution (D : Formalism.BasicNotions.D7) {p n' : ℕ} (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (S : UniformizedDVR p O) (hG : AdmissibleDVR p n' O) (m : ℕ) (ν : Fin (m + 1) → ℕ) (hν : Antitone ν) :
    ∀ x0 ∈ dualWeyl O (m + 1) (m + 1) ν,
      ((p : O) ^ (N0 (m + 1) * deF p (m + 1) (ellWt (fun a => (ν a : ℤ))))) • x0 ∈
        weyl O (m + 1) (m + 1) le_rfl ν := by
  intro x0 hx0
  haveI : CharZero (KK O) := Formalism.MainNotions.G.GLWeightTheory.dvr_fraction_field_char_zero_prime S hG.prime
  have hT := (Formalism.MainNotions.G.GLWeightTheory.nabla_delta_comparison_field D p n' O S hG (m + 1) (fun a => (ν a : ℤ))
    (VK (KK O) (m + 1) ν) (EV (KK O) (m + 1) ν) (hwV (KK O) (m + 1) ν hν) (isIrrHW hν)).1
  have h1 := hT _ (nabla_mem O hν x0 hx0)
  obtain ⟨z0, hz0, hz⟩ := delta_le O hν _ h1
  have hinj : Function.Injective
      (MvPolynomial.map (algebraMap O (KK O)) : MvPolynomial (Fin (m + 1) × Fin (m + 1)) O → _) :=
    MvPolynomial.map_injective _ (IsFractionRing.injective O (KK O))
  have he : ((p : O) ^ (N0 (m + 1) * deF p (m + 1) (ellWt (fun a => (ν a : ℤ))))) • x0 = z0 := by
    apply hinj
    rw [← hz, sw_map_smul]
    rfl
  rw [he]
  exact hz0
end Formalism.L2.G.Model
