-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagBun.GenericColumns.isGenericFlag_columns
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:20:49.592283+00:00
-- url     : https://prove2.me/submissions/d8368727-ae7d-4751-b3c8-99056edc7436

import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_6d.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericFlagFieldChange
import Theorems.hex_76.hex_73.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_GenericColumns_linearIndependent_cols
import Theorems.hex_d3.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_GenericColumns_span_cols
import Theorems.hex_4b.hex_23.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_GenericColumns_genU_diag
import Theorems.hex_37.hex_fc.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_GenericColumns_genU_zero
import Theorems.hex_8c.hex_84.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_GenericColumns_genU_gen
import Theorems.hex_c0.hex_42.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_GenericColumns_algebraicIndependent_gen
import Theorems.hex_61.hex_70.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_GenericColumns_algebraicIndependent_comp
import Theorems.hex_1c.hex_ae.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_GenericColumns_adjoin_entries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.GenericColumns
namespace GlobalTheory.CompanionTheory.Ar.FlagBun.GenericColumns
theorem _root_.solution : ∀ (Ω₀ Ω : Type) [Field Ω₀] [Field Ω] (fn : Ω₀ →+* Ω) (S : Type) (r : S → ℕ) (d : ℕ), 0 < d → (letI := ((algebraMap Ω (GenField Ω r)).comp fn).toAlgebra; Module.finrank (IntermediateField.adjoin Ω₀ (Set.range fun q : GenIx r => algebraMap (MvPolynomial (GenIx r) Ω) (GenField Ω r) (MvPolynomial.X q))) (GenField Ω r) = d) → ∀ (E₀ E' : Type) [AddCommGroup E₀] [Module Ω₀ E₀] [AddCommGroup E'] [Module (GenField Ω r) E'] (j : E₀ →+ E') (V₀ : S → Submodule Ω₀ E₀) (c : ∀ s, Fin (r s) → E₀), (∀ s, LinearIndependent Ω₀ (c s) ∧ Submodule.span Ω₀ (Set.range (c s)) = V₀ s) → (∀ (a : Ω₀) e, j (a • e) = algebraMap Ω (GenField Ω r) (fn a) • j e) → (∀ s, LinearIndependent (GenField Ω r) fun k => j (c s k)) → (∀ s, Submodule.span (GenField Ω r) (Set.range fun k => ∑ l, genU Ω r s l k • j (c s l)) = Submodule.span (GenField Ω r) (Set.range fun k => j (c s k))) ∧ (letI := ((algebraMap Ω (GenField Ω r)).comp fn).toAlgebra; IsGenericFlag (Ω' := GenField Ω r) j V₀ (fun s k => ∑ l, genU Ω r s l k • j (c s l)) d) := by
  intro Ω₀ Ω _ _ fn S r d hd hdeg E₀ E' _ _ _ _ j V₀ c hc hj hli
  refine ⟨fun s => span_cols _ (genU_diag Ω r s) (genU_zero Ω r s) _, ?_⟩
  letI := ((algebraMap Ω (GenField Ω r)).comp fn).toAlgebra
  refine ⟨c, genU Ω r, hc, hj, hli,
    fun s => linearIndependent_cols _ (genU_diag Ω r s) (genU_zero Ω r s) _ (hli s),
    genU_diag Ω r, genU_zero Ω r, fun _ _ => rfl, ?_, hd, ?_⟩
  · have h := algebraicIndependent_comp fn (algebraicIndependent_gen Ω r)
    have he : (fun q : Σ σ, {lk : Fin (r σ) × Fin (r σ) // lk.2 < lk.1} =>
        genU Ω r q.1 q.2.1.1 q.2.1.2) = fun q : GenIx r =>
        algebraMap (MvPolynomial (GenIx r) Ω) (GenField Ω r) (MvPolynomial.X q) :=
      funext (genU_gen Ω r)
    rw [he]
    exact h
  · rw [adjoin_entries fn r]
    exact hdeg
end GlobalTheory.CompanionTheory.Ar.FlagBun.GenericColumns
