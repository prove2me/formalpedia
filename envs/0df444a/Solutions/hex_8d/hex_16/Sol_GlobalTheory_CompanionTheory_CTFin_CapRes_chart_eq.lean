-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CTFin.CapRes.chart_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:52:19.276143+00:00
-- url     : https://prove2.me/submissions/f167965e-665b-4f12-a21d-ace87d28559d

import Mathlib
import Definitions.hex_94.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapS
import Definitions.hex_db.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliAuxiliaryStatement
import Theorems.hex_93.hex_c4.Thm_GlobalTheory_CompanionTheory_CTFin_CapRes_emb_infGL
import Theorems.hex_4a.hex_be.Thm_GlobalTheory_CompanionTheory_CTFin_CapRes_toL_emb
import Theorems.hex_7d.hex_04.Thm_GlobalTheory_CompanionTheory_CTFin_CapRes_iota_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin Matrix Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTFin GlobalTheory.CompanionTheory.CTFin.CapRes
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a b n : ℕ}
namespace GlobalTheory.CompanionTheory.CTFin.CapRes
theorem _root_.solution (e : Fin a ⊕ Fin b ≃ Fin n) {F : GA E n → ℂ} {G : GA E a → ℂ} (h : ∀ m, G m = F (iota e m))
    (m : GA E a) {x : Lie E a} (hx : x ∈ invSet E a) : chart G m x = chart F (iota e m) (shift e x) := by
  obtain ⟨u, hu⟩ := id hx
  have e1 : x = toL u.val := hu.symm
  subst e1
  rw [chart_val, h, map_mul, ← toL_emb, chart_val, iota_apply e (infGL E a u), emb_infGL]
end GlobalTheory.CompanionTheory.CTFin.CapRes
