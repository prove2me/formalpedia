-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.ColValS.mem_iff_of_locBasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:00:00.122978+00:00
-- url     : https://prove2.me/submissions/f330feef-b253-455e-8527-aac8fab4f064

import Definitions.hex_6b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_ActAllMemIntSpanAtG
import Definitions.hex_03.hex_a1.Def_Formalism_LocalToGlobal_GlobalTheory_MemIffOfLocBasisG
import Theorems.hex_59.hex_01.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_mem_iff_of_locBasisG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColValS
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
namespace Formalism.L2.GlobalTheoryTheory.ColValS
theorem _root_.solution (D : D7) (w : D.what₂.places.Pl) {n : ℕ} (lam : D.what₂.Tau → DomWeight n)
    (Q : D.what₂.Tau → HLat D.what₂.LL) (e : ∀ τ, (Q τ).ι ≃ Fin n) (γ γ' : D.what₂.Tau → Matrix (Fin n) (Fin n) D.what₂.LL)
    (h : ∀ τ, LocBasis D w (Q τ) (e τ) (γ τ)) (h' : ∀ τ, LocBasis D w (Q τ) (e τ) (γ' τ))
    (p : MvPolynomial (D.what₂.Tau × Fin n × Fin n) D.what₂.LL) :
    actAll lam (fun τ => (γ τ)⁻¹) p ∈ IntSpanAt D w lam ↔ actAll lam (fun τ => (γ' τ)⁻¹) p ∈ IntSpanAt D w lam :=
  mem_iff_of_locBasisG D.what₂.places w lam Q e γ γ' h h' p
end Formalism.L2.GlobalTheoryTheory.ColValS
