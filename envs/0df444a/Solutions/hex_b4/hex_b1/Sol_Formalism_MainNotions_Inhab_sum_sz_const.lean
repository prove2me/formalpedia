-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.sum_sz_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:47:16.011091+00:00
-- url     : https://prove2.me/submissions/4324cbac-a649-4c35-8b9f-a068ff3153c8

import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_0f.hex_76.Def_Formalism_SharpRestriction_InertJacobiLevels_TieTTwValsOfMem
import Theorems.hex_98.hex_38.Thm_Formalism_BasicNotions_factEtaMean


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField IsDedekindDomain
attribute [instance] FieldData.fld FieldData.nf
variable {D : D7} (L0 : SizeData₂ D) (X0 : G.Inst D L0) (K : G.Consts) (dr : Set ℕ)
  (len : D.what₂.Word → D.what₂.places.Pl → ℚ) (hw : 1 ≤ L0.sc.w'' D.R.n)
  (hg : ∀ i, ¬ (G.IsResidueClassZero D (D.host.g i) ∨ G.IsSg D (D.host.g i)))
  (hu : ∀ w, D.what₂.muAt w = D.what₂.mu0 → ∀ j, 1 ≤ j → j ≤ D.R.m → Fval L0 j w = 0)
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (p : ℕ) (hp : p.Prime) (S : Finset D.what₂.places.Pl)
    (hS : ∀ w, w ∈ S ↔ D.what₂.places.resChar w = p) (c : ℝ) :
    ∑ w ∈ S, SizeData₂.sz w c = 2 * Real.log p * c := by
  have h := factEtaMean D p hp S hS
  unfold SizeData₂.sz SizeData₂.lwP
  rw [← h, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  ring
end Formalism.MainNotions.Inhab
