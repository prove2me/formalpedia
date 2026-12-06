-- Prove2me | solution 1 for GlobalTheory.Vert.Flag.exists_local_lift_gr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:54:30.523491+00:00
-- url     : https://prove2.me/submissions/76cda220-098c-46fe-a460-40300630af72

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_4a.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsIsoGenResMapSmulHom
import Definitions.hex_6d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedSectionLiftsLocally
import Theorems.hex_b4.hex_02.Thm_GlobalTheory_VB_exists_app_eq_of_epi
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open GlobalTheory GlobalTheory.Vert GlobalTheory.Vert.Flag
namespace GlobalTheory.Vert.Flag
theorem _root_.solution : ∀ {X : Scheme.{0}} {M : X.Modules} {N : ℕ} (fl : Vert.Flag M N)
    (i : Fin N) (U : X.Opens) (e : Γ(fl.gr i, U)) (y : X), y ∈ U →
    ∃ (W : X.Opens) (hW : W ≤ U) (t : Γ(fl.F i.succ, W)),
      y ∈ W ∧ (fl.π i).app W t = Twist.resM _ hW e := by
  intro X M N fl i U e y hy
  obtain ⟨W, hW, hy', t, ht⟩ := VB.exists_app_eq_of_epi (fl.π i) e hy
  exact ⟨W, hW, t, hy', ht⟩
end GlobalTheory.Vert.Flag
