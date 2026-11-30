-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.MFix.phi_Fm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:35:48.004952+00:00
-- url     : https://prove2.me/submissions/30cd09dd-30c6-419f-962e-2f582036fd99

import Definitions.hex_03.hex_71.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_L2BoundedOnSmooth
import Definitions.hex_bc.hex_18.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StSchurW
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_82.hex_b8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MeasurableBetGm
import Definitions.hex_93.hex_5f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBeConv
import Definitions.hex_8f.hex_2f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JPairs
import Definitions.hex_08.hex_26.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_PhiIntegrable
import Theorems.hex_f5.hex_00.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BeEquiv_gv_inv
import Theorems.hex_f4.hex_2d.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BeEquiv_gv_inv_inv
import Theorems.hex_3e.hex_dc.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BeEquiv_gv_mul
import Theorems.hex_82.hex_99.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BeEquiv_gv_mul_inv
import Theorems.hex_2d.hex_63.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BeEquiv_inner_sig_move
import Theorems.hex_77.hex_8b.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BeEquiv_mc_sig_left
import Theorems.hex_5d.hex_1f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BeEquiv_pi_cancel
import Theorems.hex_c8.hex_f1.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BeEquiv_psiD_star_mul
import Theorems.hex_f8.hex_16.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BeEquiv_uw_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv ReciprocityTheory.ChartRestriction.DS.Mult1.Fold
open ReciprocityTheory.ChartRestriction.DS.Mult1.MFix
variable {k r : ℕ}
variable {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.MFix
theorem _root_.solution (D : RealPlaceData k r Wp Wp) (X : SigData k r) (d : ℝ) (W' : Mat k r → Wp)
    (hW : ∀ h ∈ UWset k r D.z, ∀ m ∈ Nset k r, ∀ x ∈ GV k r, W' (m * h * x) = psiD D m • D.π h (W' x))
    {x : Mat k r} (hx : x ∈ GV k r) {y : Mt k r} (hy : (Matrix.of y : Mat k r) ∈ GV k r) {p : Mt k r × Mt k r}
    (hp : (Matrix.of p.1 : Mat k r) ∈ UWset k r D.z ∧ (Matrix.of p.2 : Mat k r) ∈ Nset k r) :
    phi X d W' x (Fm p y) =
      (d : ℂ) • beInt D X (X.σ x X.w) (X.σ (Matrix.of y) X.w) p (W' (Matrix.of y)) := by
  have e0 : (Matrix.of (Fm p y) : Mat k r) = (Matrix.of p.2 * Matrix.of p.1 : Mat k r)⁻¹ * Matrix.of y := rfl
  unfold phi beInt
  rw [e0]
  obtain ⟨hh, hm⟩ := hp
  generalize (Matrix.of p.1 : Mat k r) = h0 at hh ⊢
  generalize (Matrix.of p.2 : Mat k r) = m at hm ⊢
  generalize (Matrix.of y : Mat k r) = t at hy ⊢
  have hs : m * h0 ∈ GV k r := gv_mul hm.1 hh.1
  have hsx : m * h0 * x ∈ GV k r := gv_mul hs hx
  have e1 : star (mc X X.w X.w (x⁻¹ * ((m * h0)⁻¹ * t))) = mc X (X.σ x X.w) (X.σ t X.w) (m * h0) := by
    rw [mc_sig_left X X.w (X.σ t X.w) hs hx]
    unfold mc
    have e2 : x⁻¹ * ((m * h0)⁻¹ * t) = (m * h0 * x)⁻¹ * t := by
      rw [Matrix.mul_inv_rev (m * h0) x, Matrix.mul_assoc]
    rw [e2, X.rep.1.2 _ (gv_inv hsx) _ hy, ContinuousLinearMap.comp_apply,
      ← inner_sig_move X _ hsx (gv_inv hsx) (gv_mul_inv hsx)]
    exact inner_conj_symm _ _
  have e3 := hW h0 hh m hm ((m * h0)⁻¹ * t) (gv_mul (gv_inv hs) hy)
  rw [← Matrix.mul_assoc, gv_mul_inv hs, Matrix.one_mul] at e3
  have e4 : D.π h0⁻¹ (D.π h0 (W' ((m * h0)⁻¹ * t))) = W' ((m * h0)⁻¹ * t) := by
    have := pi_cancel D (uw_inv hh) (W' ((m * h0)⁻¹ * t))
    rwa [gv_inv_inv hh.1] at this
  have e5 := psiD_star_mul D m
  rw [e1, _root_.smul_apply, e3, ContinuousLinearMap.map_smul, e4, smul_smul, smul_smul]
  congr 1
  linear_combination (-((d : ℂ) * mc X (X.σ x X.w) (X.σ t X.w) (m * h0))) * e5
end ReciprocityTheory.ChartRestriction.DS.Mult1.MFix
