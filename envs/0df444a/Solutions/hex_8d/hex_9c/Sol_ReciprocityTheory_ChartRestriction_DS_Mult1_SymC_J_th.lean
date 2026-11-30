-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.SymC.J_th
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:37:10.47713+00:00
-- url     : https://prove2.me/submissions/49bebdf0-0bf1-4f73-833e-312d2a28a486

import Definitions.hex_8d.hex_f5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_LabApply
import Definitions.hex_8a.hex_33.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_PiInvApply
import Theorems.hex_c1.hex_1c.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SymC_emb_Tg
import Theorems.hex_58.hex_a1.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SymC_mp_Tg
import Theorems.hex_b9.hex_3f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SymC_psi_gbar
import Theorems.hex_b9.hex_1d.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SymC_rho_scalF
import Theorems.hex_1f.hex_71.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SymA_gbar_gbar
import Theorems.hex_92.hex_03.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SymA_gbar_unit
import Theorems.hex_04.hex_af.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SymA_isUnit_of_uh
import Theorems.hex_f5.hex_43.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SymA_th_five
import Theorems.hex_60.hex_7a.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SymB_JF_eq
import Theorems.hex_34.hex_57.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SymB_ae_in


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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.SymC
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.SymA
  ReciprocityTheory.ChartRestriction.DS.Mult1.SymB
variable {k r : ℕ}
variable {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.SymC
theorem _root_.solution (D : RealPlaceData k r Wp Wp) (hD : IsDiag D) (γ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (hE : IsUnit (embWb k r γ).det) (hgW : D.μW.map (gb γ) = D.μW) (hgN : D.μN.map (gb γ) = D.μN)
    (hlam : ∀ m ∈ Nset k r, lam k r D.z (gbar k r γ m) = -lam k r D.z m)
    {g0 : Mat k r} (hg0 : th k r γ g0 = g0) (f : Mat k r → ℂ) :
    JF D (scalF Wp (f ∘ th k r γ)) g0 = ∫ p, Psi D γ f g0 p ∂D.μSS := by
  rw [JF_eq, ← (mp_Tg D hD.μW_eq γ hgW hgN).integral_comp (emb_Tg γ hE)]
  refine integral_congr_ae ?_
  filter_upwards [ae_in D] with p hp
  have e3 : th k r γ (sgs (Tg γ p) g0) = sgs p g0 := by
    rw [show sgs (Tg γ p) g0 = (gbar k r γ (Matrix.of p.2.1))⁻¹ * (gbar k r γ (Matrix.of p.2.2))⁻¹ * g0 *
        gbar k r γ (Matrix.of p.1.2) * gbar k r γ (Matrix.of p.1.1) from rfl,
      th_five γ hE (gbar_unit γ hE (isUnit_of_uh hp.2.2.1.1)) (gbar_unit γ hE (isUnit_of_uh hp.2.2.2.1)) hg0,
      gbar_gbar γ hE, gbar_gbar γ hE, gbar_gbar γ hE, gbar_gbar γ hE]
    rfl
  have e4 : ph D (Tg γ p) = ph D p := by
    unfold ph
    rw [hD.z_eq]
    show psi k r D.z cStd (gbar k r γ (Matrix.of p.2.2)) * star (psi k r D.z cStd (gbar k r γ (Matrix.of p.1.2))) = _
    rw [psi_gbar γ (hlam _ hp.2.2.2), psi_gbar γ (hlam _ hp.2.1), star_star, mul_comm]
  have e5 : D.π' = D.π := hD.π_eq
  rw [rho_scalF, Function.comp_apply, e3, e4, e5]
  rfl
end ReciprocityTheory.ChartRestriction.DS.Mult1.SymC
