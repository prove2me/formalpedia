-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_System_curr_isSmoothPotForm_b5e63a2e7427
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T19:52:44.110028+00:00
-- url     : https://prove2.me/submissions/76adba40-7540-474b-8ede-5b2a47e0066b

import Mathlib
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_86.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_KaehlerBound
import Definitions.hex_0f.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_LinearWeights
import Theorems.hex_3a.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_levi_add_const__e66cd387aa5d
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open ReciprocityTheory.AnForm (levi)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData ell errE)
noncomputable section
variable {D : ℕ} {X : Type} [TopologicalSpace X]
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
namespace System
theorem _root_.solution {A : FinHolAtlas D X} {R : RegChartData A} (S : System R)
    (hr : ∀ x ∈ R.Yo, Real.exp 1 ≤ R.r x) (Om : KaehlerForm A)
    (h1 : LeviLe A Set.univ 1 (thetaOmega R) 1 Om.pot)
    (h2 : LeviLe A Set.univ (-1) Om.pot 1 (thetaOmega R)) (t : ℝ) (ht : 0 < t)
    (hl : S.ell₀ ≤ ell t) (he : errE S.C t ≤ 1) :
    IsSmoothPotForm A R.Yo R.r Om (|R.C| + |S.C|) (thetaOmega R) (S.uT t) := by
  have hsm : A.Smooth (S.uT t) := fun j => (S.smooth t ht hl j).sub contDiffOn_const
  refine ⟨⟨ReciprocityTheory.AnForm.M.isPotentialAdd A _ _ R.θ_pot R.om_pot, h1, h2,
    fun j => (hsm j).mono (Set.inter_subset_inter_right _ (Set.preimage_mono (Set.subset_univ _))),
    fun x _ => sub_nonpos.2 (S.ph_le t ht hl x), ?_, ?_, Or.inl hsm⟩, hsm⟩
  · intro x hx
    have hL : 1 ≤ Real.log (R.r x) := by
      have := Real.log_le_log (Real.exp_pos 1) (hr x hx)
      rwa [Real.log_exp] at this
    have ha := S.le_ph t ht hl x hx
    have hb := R.le_φ x hx
    have hc := mul_le_mul_of_nonneg_right (le_abs_self R.C) (zero_le_one.trans hL)
    have hd := mul_le_mul_of_nonneg_left hL (abs_nonneg S.C)
    have he' := le_abs_self S.C
    show -((|R.C| + |S.C|) * Real.log (R.r x)) ≤ S.ph t x - S.C
    nlinarith
  · intro x k y hy w
    set f : (Fin D → ℂ) → ℝ := (fun z => R.θ.φ x z + S.ph t z) ∘ (A.chart k).symm with hfdef
    set g : (Fin D → ℂ) → ℝ := R.om.φ x ∘ (A.chart k).symm with hgdef
    have hyθ : (A.chart k).symm y ∈ R.θ.U x := hy.2.2.1.1
    have hyω : (A.chart k).symm y ∈ R.om.U x := hy.2.2.1.2
    have hf : ContDiffAt ℝ 2 f y := by
      have hθ := R.θ_pot.1 x k
      have hp := (S.smooth t ht hl k).mono
        (Set.inter_subset_inter_right _ (Set.preimage_mono (Set.subset_univ (R.θ.U x))))
      exact ((hθ.add hp).contDiffAt (((A.chart k).isOpen_inter_preimage_symm
        (R.θ.isOpen_U x)).mem_nhds ⟨hy.1, hyθ⟩)).of_le (WithTop.coe_le_coe.2 le_top)
    have hg : ContDiffAt ℝ 2 g y :=
      ((R.om_pot.1 x k).contDiffAt (((A.chart k).isOpen_inter_preimage_symm
        (R.om.isOpen_U x)).mem_nhds ⟨hy.1, hyω⟩)).of_le (WithTop.coe_le_coe.2 le_top)
    have hfun : (potForm (thetaOmega R) (S.uT t)).φ x ∘ (A.chart k).symm =
        fun y' => (f y' + 1 * g y') + -S.C := by
      funext y'
      show (R.θ.φ x _ + R.om.φ x _) + (S.ph t _ - S.C) = _
      simp only [hfdef, hgdef, Function.comp_apply]
      ring
    rw [hfun, levi_add_const', ReciprocityTheory.AnForm.levi_add_smul 1 hf hg w, one_mul]
    have hge := S.thGe t ht hl x k y ⟨hy.1, hyθ, hyω⟩ w
    have hgnn : 0 ≤ levi g y w := by
      by_cases hw : w = 0
      · subst hw
        simp [levi]
      · exact (R.om_pos x k y ⟨hy.1, hyω⟩ w hw).le
    have hprod := mul_nonneg (sub_nonneg.2 he) hgnn
    show 0 ≤ levi f y w + levi g y w
    nlinarith
end System
end GroundTheory.Heights₂.Heights.AnalyticLimit
