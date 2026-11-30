-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SecTheta.quot_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:06:23.047496+00:00
-- url     : https://prove2.me/submissions/ada440eb-56e0-4dc1-ab24-5ce89ff27c64

import Mathlib
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_e6.hex_71.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_SectionsPowThetaFunctions
import Definitions.hex_5a.hex_70.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsThetaBasisOfFactor
import Theorems.hex_86.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_SecTheta_val_linComb_g
import Theorems.hex_60.hex_eb.Thm_GlobalTheory_CompanionTheory_Ar_SecTheta_lp_comp
import Theorems.hex_05.hex_47.Thm_GlobalTheory_CompanionTheory_Ar_SecTheta_chart_iff
import Theorems.hex_7e.hex_41.Thm_GlobalTheory_CompanionTheory_Ar_SecTheta_frame_ne
import Theorems.hex_10.hex_f4.Thm_GlobalTheory_top_le_preimage_inf
import Theorems.hex_5e.hex_d2.Thm_P2M_GlobalTheory_valAt__map_238ef0722272
import Theorems.hex_3f.hex_06.Thm_P2M_GlobalTheory_valAt__mul_dca2439ccec2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SecTheta
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ}
variable (u : HolUnif A L g)
namespace GlobalTheory.CompanionTheory.Ar.SecTheta
theorem _root_.solution {N : ℕ} (s : LB.Sec (Out.powOver A L ⊤ N)) (z : Fin g → ℂ)
    (j j' : (Out.powOver A L ⊤ N).ι) (hj : ⊤ ≤ (lp (u.ex z)) ⁻¹ᵁ (Out.powOver A L ⊤ N).U j)
    (hj' : ⊤ ≤ (lp (u.ex z)) ⁻¹ᵁ (Out.powOver A L ⊤ N).U j') :
    valAt' (lp (u.ex z)) ((Out.powOver A L ⊤ N).U j) (s.f j) / ∏ k, u.fr (j k) z =
      valAt' (lp (u.ex z)) ((Out.powOver A L ⊤ N).U j') (s.f j') / ∏ k, u.fr (j' k) z := by
  have hW : ⊤ ≤ (lp (u.ex z)) ⁻¹ᵁ ((Out.powOver A L ⊤ N).U j ⊓ (Out.powOver A L ⊤ N).U j') :=
    (GlobalTheory.top_le_preimage_inf _ _ _).2 ⟨hj, hj'⟩
  have hc := congrArg (valAt' (lp (u.ex z)) _) (s.compat j j')
  rw [GlobalTheory.valAt'_mul, GlobalTheory.valAt'_map _ _ _ hW, GlobalTheory.valAt'_map _ _ _ hW] at hc
  have hg := val_linComb_g L (fun _ : Fin N => (A.hom ⁻¹ᵁ ⊤).ι) (lp (u.ex z)) j j' hW
  simp only [lp_comp] at hg
  have hF : ∏ k, u.fr (j k) z =
      (∏ k, valAt' (u.ex z).left (L.U (j k) ⊓ L.U (j' k)) (L.g (j k) (j' k)).val) *
        ∏ k, u.fr (j' k) z := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => u.fr_compat _ _ z
      ((GlobalTheory.top_le_preimage_inf _ _ _).2 ⟨(chart_iff _ j).1 hj k, (chart_iff _ j').1 hj' k⟩)
  have hne := frame_ne u z j hj
  rw [hF] at hne ⊢
  have hG := left_ne_zero_of_mul hne
  have hc' : valAt' (lp (u.ex z)) ((Out.powOver A L ⊤ N).U j) (s.f j) =
      (∏ k, valAt' (u.ex z).left (L.U (j k) ⊓ L.U (j' k)) (L.g (j k) (j' k)).val) *
        valAt' (lp (u.ex z)) ((Out.powOver A L ⊤ N).U j') (s.f j') := by
    rw [← hg]; exact hc
  rw [hc', mul_div_mul_left _ _ hG]
end GlobalTheory.CompanionTheory.Ar.SecTheta
