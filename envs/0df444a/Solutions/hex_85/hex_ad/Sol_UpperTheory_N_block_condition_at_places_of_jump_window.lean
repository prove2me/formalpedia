-- Prove2me | solution 1 for UpperTheory.N.block_condition_at_places_of_jump_window
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:35:13.207136+00:00
-- url     : https://prove2.me/submissions/cf4ee77a-3f31-44d6-a828-b101c698fbb6

import Mathlib
import Definitions.hex_cd.hex_ab.Def_Development_AutomorphicArithmetic_ResidueCharacters_ExistsUnion
import Definitions.hex_c3.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JumpWindow
import Definitions.hex_81.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinrankMaxUnramifiedSubfieldPadicFinExtPos
import Definitions.hex_1c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValuationLtOneIffNorm
import Definitions.hex_81.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankLeOfSubsetClosureRange
import Definitions.hex_e4.hex_0b.Def_Development_AutomorphicArithmetic_ResidueCharacters_BlockConditionAtPlacesOfJumpWindow
import Theorems.hex_5b.hex_be.Thm_GlobalTheory_BridgeInertia_inertEq
import Theorems.hex_dd.hex_cb.Thm_GlobalTheory_HubLoc_card_emb
import Theorems.hex_59.hex_a5.Thm_GlobalTheory_bridge_finrank_le
import Theorems.hex_3b.hex_e2.Thm_UpperTheory_N_exists_union


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations
open UpperTheory UpperTheory.N
variable {D : D7}
namespace UpperTheory.N
theorem _root_.solution (i : D.nd.Loc) (N : ℕ) (hK : TBK (D.loc (D.nd.l i))) (hC : CycAt N i)
    (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (π : D.nd.X i) (h : ℕ) (ht : D.R.t ≤ h)
    (hJ : GlobalTheory.BlockWindow.JumpWindow D i r π h) :
    TruncatedSeriesCountingIdentities.admTB i r π (cBL (D.nd.l i) N h (4 * D.R.n * D.R.nV) D.R.t) := by
  intro w hw C _
  have hcard : Nat.card (↥(D.nbr i w hw).Kw.1 →ₐ[ℚ_[D.nd.l i]] ↥C.LL.1) ≤ 4 * D.R.n := by
    rw [GlobalTheory.HubLoc.card_emb _ _ fun τ x => C.le ((D.nbr i w hw).LL_split τ x)]
    exact GlobalTheory.bridge_finrank_le D i w hw
  haveI : Finite (↥(D.nbr i w hw).Kw.1 →ₐ[ℚ_[D.nd.l i]] ↥C.LL.1) := by
    haveI := (D.nbr i w hw).Kw.2
    infer_instance
  obtain ⟨U, h1, h2, h3⟩ := exists_union (4 * D.R.n) D.R.nV h hcard
    (fun τ a => IsJumpV (Br.PD D.loc D.nbr i w hw) (matRep (TruncatedSeriesCountingIdentities.locC C (rTwO D.nd i r π))) τ a) (fun τ => by
      obtain ⟨U, a, b, c⟩ := hJ w hw C.LL C.le τ
      exact ⟨U, a, fun u hu => ⟨(b u hu).1, by have := (b u hu).2; omega⟩, c⟩)
  rw [GlobalTheory.BridgeInertia.inertEq D i w hw]
  exact hK N h _ D.R.t (D.nbr i w hw).Kw C.LL (hC w hw C) ht _ U h1 h2 (fun τ a ha => h3 τ a ha)
end UpperTheory.N
