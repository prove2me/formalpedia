-- Prove2me | solution 1 for Formalism.L2.Fam.ThC.mem_typC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:55:33.613062+00:00
-- url     : https://prove2.me/submissions/3c009ab4-d422-4655-858e-11378d5cff36

import Definitions.hex_63.hex_39.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCB
import Definitions.hex_7a.hex_a1.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraTheta
import Definitions.hex_b2.hex_d1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_BaseFormAnisotropicOrthogonalSingle
import Definitions.hex_73.hex_c0.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCF
import Theorems.hex_0e.hex_a3.Thm_Formalism_L2_Fam_ThC_typ_smul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.Fam.ThC
theorem _root_.solution (h0 : TypZero D) (hA : TypAdd D) {V : HSp D} (hV : V.SigOK) {P : D.what₂.Tau → SPar}
    (hP : ∀ τ, GoodPar V.rank (V.sig (tauE D τ)).1 (V.sig (tauE D τ)).2 (P τ)) {F : afC D V} :
    F ∈ typC D V P ↔ ∀ τ, IsTypeAt (th0 D) V τ (P τ) F.1 := by
  refine ⟨fun hF => ?_, fun hF => Submodule.subset_span hF⟩
  induction hF using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact fun τ => h0 V hV τ _ (hP τ)
  | add x y _ _ hx hy => exact fun τ => hA V hV τ _ (hP τ) _ _ x.2 y.2 (hx τ) (hy τ)
  | smul c x _ hx => exact fun τ => typ_smul _ V τ _ c _ (hx τ)
end Formalism.L2.Fam.ThC
