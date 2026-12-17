-- Prove2me | solution 1 for GlobalTheory.T.cover_chart_left_inverse_regular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:16:12.710347+00:00
-- url     : https://prove2.me/submissions/3526ea33-5249-4f7e-86fd-325a0ff1f30e

import Mathlib
import Definitions.hex_09.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverChartLeftInverseRegular
import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_7a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverChartLeftInverseRegularStatement
import Theorems.hex_f9.hex_58.Thm_GlobalTheory_ConstLat_unitAt_det_compl_of_atTest
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_UnipotentInvariant_BiInvariant_transpose
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F : Type} [Field F] [NumberField F] {Y : Var F} {C : CxSt F} {g : ℕ} (A : Fin g → Adl C Y) (p : ℕ), p.Prime →
    ∀ (V : Cover Y) (W : Y.X.Opens), genericPoint Y.X ∈ W → ∀ (U : V.X.Opens)
    (H : Matrix (Fin (g + g)) (Fin g) V.G.functionField) (d : Y.X → Fin g → Y.Fnˣ) (T : Y.X → Matrix (Fin g) (Fin g) Y.Fn)
    (Um : Matrix (Fin (g + g)) (Fin g) V.X.functionField) (Lf : Matrix (Fin g) (Fin (g + g)) V.X.functionField)
    (c : Fin g → V.G.functionFieldˣ) (Jx Jix : Matrix (Fin (g + g)) (Fin (g + g)) V.X.functionField),
    FrameOn V W U H d T A p Um Lf c → Jx * Jix = 1 →
    (∀ x ∈ U, ¬ IsUnit (p : V.X.presheaf.stalk x) → ∀ i j, RegAt x (Jx i j) ∧ RegAt x (Jix i j)) →
    AtTest V W p (fun _ e _ z yt => ⊤ ≤ yt ⁻¹ᵁ U → ∀ i j,
      e.w (valAt (z ≫ V.j) ((Um.transpose * Jx * Um) i j)) < 1) →
    ∀ x ∈ U, ¬ IsUnit (p : V.X.presheaf.stalk x) → UnitAt x (compl Um Lf Jix).det := by
  first | exact @GlobalTheory.ConstLat.unitAt_det_compl_of_atTest | exact GlobalTheory.ConstLat.unitAt_det_compl_of_atTest | (intros; apply GlobalTheory.ConstLat.unitAt_det_compl_of_atTest <;> assumption)
end _root_.GlobalTheory.T
