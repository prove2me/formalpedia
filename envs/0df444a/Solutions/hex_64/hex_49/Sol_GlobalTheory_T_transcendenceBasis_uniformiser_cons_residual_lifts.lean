-- Prove2me | solution 1 for GlobalTheory.T.transcendenceBasis_uniformiser_cons_residual_lifts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:41:28.524301+00:00
-- url     : https://prove2.me/submissions/f5de96ce-62c0-4e27-bbf9-e5cb2f795a54

import Mathlib
import Definitions.hex_d3.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranscendenceBasisUniformiserConsResidualLifts
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_d8.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLogMult
import Definitions.hex_ef.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdjKltOfLtDisc
import Definitions.hex_3f.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranscendenceBasisUniformiserConsResidualLiftsStatement
import Theorems.hex_51.hex_01.Thm_Formalism_MainNotions_LocalQuadraticParts_ClosedAbsoluteShare_const
import Theorems.hex_1a.hex_71.Thm_GlobalTheory_AbelianExp_HolOn_const
import Theorems.hex_1f.hex_69.Thm_GlobalTheory_BddArc_AbsSumAt_const
import Theorems.hex_bc.hex_bb.Thm_GlobalTheory_FieldPair_trBasis_uniformiser_cons
import Theorems.hex_d5.hex_4a.Thm_GlobalTheory_FormalLog_CZ_cons
import Theorems.hex_f8.hex_ab.Thm_GlobalTheory_HasQExpansion_const
import Theorems.hex_05.hex_ad.Thm_GlobalTheory_RelExp_HolAt_const
import Theorems.hex_d2.hex_60.Thm_GlobalTheory_ThetaCompare_Reg_const
import Theorems.hex_4c.hex_b6.Thm_GlobalTheory_ZH_FrameNorm_Reg_const
import Theorems.hex_c0.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Ck_const
import Theorems.hex_74.hex_e9.Thm_ReciprocityTheory_L2DbarEstimates_Holo_const
import Theorems.hex_47.hex_3d.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_const
import Theorems.hex_d0.hex_14.Thm_ReciprocityTheory_PGsh_Up_MulStable_const


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {L K : Type} [Field L] [Field K] (cL : ℂ →+* L) (cK : ℂ →+* K) (n : ℕ) (S : Place cL) (ψ : S.ring →+* K) (f : S.ring) (w : Fin n → S.ring), Function.Surjective ψ → (∀ a, ψ (S.const a) = cK a) → Irreducible f → TrBasis cK (fun i => ψ (w i)) → TrBasis cL (Fin.cons (f : L) (fun i => (w i : L)) : Fin (n + 1) → L) ∧ S.formOrd (dForm cL (Fin.cons (f : L) (fun i => (w i : L)) : Fin (n + 1) → L)) = 0 ∧ S.ord (f : L) = 1 ∧ ∀ g : S.ring, ψ g ≠ 0 → S.ord (g : L) = 0 := by
  first | exact @GlobalTheory.FieldPair.trBasis_uniformiser_cons | exact GlobalTheory.FieldPair.trBasis_uniformiser_cons | (intros; apply GlobalTheory.FieldPair.trBasis_uniformiser_cons <;> assumption)
end _root_.GlobalTheory.T
