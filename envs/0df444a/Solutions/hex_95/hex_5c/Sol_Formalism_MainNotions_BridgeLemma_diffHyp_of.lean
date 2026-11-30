-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.diffHyp_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:55:43.626783+00:00
-- url     : https://prove2.me/submissions/9e03cf30-8534-41ac-bf8b-5e5e0fdcdcc9

import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
import Theorems.hex_6d.hex_42.Thm_Formalism_MainNotions_BridgeLemma_dual_of_agree
import Theorems.hex_8d.hex_d7.Thm_Formalism_MainNotions_BridgeLemma_conjF_fix
import Theorems.hex_a7.hex_73.Thm_Formalism_MainNotions_BridgeLemma_conjF_inv
import Theorems.hex_38.hex_5c.Thm_Formalism_MainNotions_LocalModelPeriodLattices_O_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
open Classical
open Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum Formalism.MainNotions.LocalModelPeriodLattices
open scoped ComplexOrder
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (δ : ∀ p, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
    (hA : ∀ p, Agree δ M p) (h6 : adm6 D) (h7 : adm7 D) : DiffHyp (fun p : PlF D => D.s.atP p) δ where
  hinv := conjF_inv
  hfix := conjF_fix
  hδ := fun p => (hA p).2.1
  dual := fun p w => dual_of_agree δ M p (hA p) w
  opn := fun p => by
    have := (hA p).1.loc
    have := (hA p).1.char0
    have := top_of_OK (M p) (hA p).1
    have h := (O_top (M p).L).1
    rwa [(hA p).2.2.2.1] at h
  top := fun p => top_of_OK (M p) (hA p).1
  cjcj := fun p x => by
    have := (M p).L.cj_cj x
    rwa [(hA p).2.2.1] at this
  cjfix := fun p x hx => by
    have := ((M p).L.cj_fix x).1 (by rw [(hA p).2.2.1]; exact hx)
    exact this
  sa := h6
  pf := h7.2
end Formalism.MainNotions.BridgeLemma
