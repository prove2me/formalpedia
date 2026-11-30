-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.SymB.J_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:29:22.031831+00:00
-- url     : https://prove2.me/submissions/c9da7f4b-fcc3-4f08-bd6a-73929aa108c2

import Definitions.hex_de.hex_72.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_BigCellCommuteFrameElement
import Definitions.hex_8d.hex_f5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_LabApply
import Theorems.hex_3d.hex_0b.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SymB_emb_Sab
import Theorems.hex_08.hex_30.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SymB_mp_Sab
import Theorems.hex_34.hex_57.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SymB_ae_in
import Theorems.hex_60.hex_7a.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SymB_JF_eq
import Theorems.hex_15.hex_90.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SymB_ph_Sab
import Theorems.hex_08.hex_46.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SymB_rho_Sab
import Theorems.hex_73.hex_da.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SymB_Lab_apply
import Theorems.hex_04.hex_af.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SymA_isUnit_of_uh


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped InnerProductSpace ENNReal ComplexConjugate
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.SymB
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.SymA
variable {k r : ℕ}
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.SymB
theorem _root_.solution (D : RealPlaceData k r Wp Wq) (hCI : ConjInv D) {a b : Mat k r} (ha : a ∈ UWset k r D.z)
    (hb : b ∈ UWset k r D.z') (F : Mat k r → (Wq →L[ℂ] Wp)) (g : Mat k r) :
    JF D F g = Lab D ha hb (JF D F (a⁻¹ * g * b)) := by
  rw [JF_eq, JF_eq, ← (mp_Sab D hCI ha hb).integral_comp (emb_Sab (isUnit_of_uh ha.1) (isUnit_of_uh hb.1)),
    ← ContinuousLinearEquiv.integral_comp_comm]
  refine integral_congr_ae ?_
  filter_upwards [ae_in D] with p hp
  rw [ph_Sab D ha hb, rho_Sab D ha hb hp, map_smul, Lab_apply]
end ReciprocityTheory.ChartRestriction.DS.Mult1.SymB
