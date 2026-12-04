-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.ColValS.mem_iff_of_locBasisG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:53:24.165146+00:00
-- url     : https://prove2.me/submissions/5132b4ed-d56a-42cb-adea-8911a6f1e1e3

import Definitions.hex_6b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_ActAllMemIntSpanAtG
import Definitions.hex_03.hex_a1.Def_Formalism_LocalToGlobal_GlobalTheory_MemIffOfLocBasisG
import Theorems.hex_cd.hex_cf.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_actAll_comp
import Theorems.hex_66.hex_29.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_exists_change_inv
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_3e.hex_83.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_actAll_mem_intSpanAtG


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
theorem _root_.solution {LL : Type} [Field LL] [NumberField LL] [StarRing LL] (Pl : Rows.Places LL) {Tau : Type}
    [Fintype Tau] (w : Pl.Pl) {n : ℕ} (lam : Tau → DomWeight n) (Q : Tau → HLat LL) (e : ∀ τ, (Q τ).ι ≃ Fin n)
    (γ γ' : Tau → Matrix (Fin n) (Fin n) LL) (h : ∀ τ, LocBasisG Pl w (Q τ) (e τ) (γ τ))
    (h' : ∀ τ, LocBasisG Pl w (Q τ) (e τ) (γ' τ)) (p : MvPolynomial (Tau × Fin n × Fin n) LL) :
    actAll lam (fun τ => (γ τ)⁻¹) p ∈ IntSpanAtG Pl w lam ↔ actAll lam (fun τ => (γ' τ)⁻¹) p ∈ IntSpanAtG Pl w lam := by
  have one : ∀ (γ γ' : Tau → Matrix (Fin n) (Fin n) LL), (∀ τ, LocBasisG Pl w (Q τ) (e τ) (γ τ)) →
      (∀ τ, LocBasisG Pl w (Q τ) (e τ) (γ' τ)) →
      actAll lam (fun τ => (γ τ)⁻¹) p ∈ IntSpanAtG Pl w lam → actAll lam (fun τ => (γ' τ)⁻¹) p ∈ IntSpanAtG Pl w lam := by
    intro γ γ' h h' hp
    choose k hk hkγ using fun τ => exists_change_inv Pl w (Q τ) (e τ) (γ τ) (γ' τ) (h τ) (h' τ)
    rw [show (fun τ => (γ' τ)⁻¹) = fun τ => (k τ).map (intW Pl w).subtype * (γ τ)⁻¹ from funext hkγ, ← actAll_comp]
    exact actAll_mem_intSpanAtG Pl w lam k hk hp
  exact ⟨one γ γ' h h', one γ' γ h' h⟩
end Formalism.L2.GlobalTheoryTheory.ColValS
