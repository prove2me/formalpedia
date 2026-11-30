-- Prove2me | solution 1 for GlobalTheory.KvalAgree.colDet_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:42:08.76196+00:00
-- url     : https://prove2.me/submissions/68469a95-0c35-486b-ba72-ad7fae37934c

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_9a.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsPlaceCofactorValuationLowerBound
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ModelsOK
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Cobdry
import Definitions.hex_25.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualOm
import Definitions.hex_05.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoeffApplyDPIvOfKvalGe
import Theorems.hex_49.hex_f0.Thm_GlobalTheory_KvalAgree_det_col_alt
import Theorems.hex_ff.hex_96.Thm_GlobalTheory_KvalAgree_psi_minor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.FrobeniusOrbits GlobalTheory.TwU Classical
noncomputable section
open GlobalTheory GlobalTheory.KvalAgree
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (j : ℕ) (v : X.Pl)
variable [NeZero (X.G.P.n' v)]
namespace GlobalTheory.KvalAgree
theorem _root_.solution (s : ZMod (X.G.P.n' v)) (h : ℕ) (J : ℕ → Fin (NN X.G.P.m X.t (j + 1))) :
    colDet X j v (toFin s) h J = 0 ∨ ∃ (e : Fin h ↪o Fin (NN X.G.P.m X.t (j + 1))) (u : ℤˣ),
      colDet X j v (toFin s) h J = ((u : ℤ) : MvPolynomial (X.ZA j) (MvPolynomial (X.FrI j) ℤ)) *
        psi (zi X j v) (fi X j v) (product_zeroth_first_parts.minorXZ (NN X.G.P.m X.t j) (NN X.G.P.m X.t (j + 1)) s h e) := by
  rcases det_col_alt (fun (i : Fin h) (b : Fin (NN X.G.P.m X.t (j + 1))) => ∑ a : Fin (NN X.G.P.m X.t j),
      (MvPolynomial.C (MvPolynomial.X (⟨v, (toFin s, i.val, a)⟩ : X.FrI j)) *
        MvPolynomial.X (⟨v, (toFin s, a, b)⟩ : X.ZA j) : MvPolynomial (X.ZA j) (MvPolynomial (X.FrI j) ℤ)))
      (fun k => J k.val) with h0 | ⟨e, u, h1⟩
  · exact Or.inl h0
  · exact Or.inr ⟨e, u, by rw [psi_minor]; exact h1⟩
end GlobalTheory.KvalAgree
