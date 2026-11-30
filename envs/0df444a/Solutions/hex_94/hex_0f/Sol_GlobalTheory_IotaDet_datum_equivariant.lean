-- Prove2me | solution 1 for GlobalTheory.IotaDet.datum_equivariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:47:28.77804+00:00
-- url     : https://prove2.me/submissions/41a14cd3-d79b-45da-b2e0-663fc0b5ef29

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_c3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrderStatement
import Definitions.hex_14.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemRange
import Definitions.hex_9c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharmatrixBlockDiagonal
import Definitions.hex_57.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltLatticeBoundSecond
import Theorems.hex_08.hex_88.Thm_GlobalTheory_Sandwich_HodgeTateBound_right_cancel
import Theorems.hex_88.hex_9a.Thm_GlobalTheory_T_fontaineAinf_localDomain_xiAdic_order


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open WittVector Ideal Matrix GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory GlobalTheory.IotaDet
namespace GlobalTheory.IotaDet
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
    (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)]
    [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O →
    ∀ (ε : PreTilt O p), IsPrimitiveRoot (GlobalTheory.Sandwich.root ε).untilt p →
    ∀ (h : ℕ) (Λ : Type) [CommRing Λ] [Algebra ℤ_[p] Λ] (D : GlobalTheory.Sandwich.Datum ε h Λ),
      (∀ a : Λ, GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.bC C D ∘ₗ
          Matrix.toLin' ((GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.actH D a).map (algebraMap O C)) =
        Matrix.toLin' ((GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.actT D a).map (algebraMap O C)) ∘ₗ GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.bC C D) ∧
      (∀ a : Λ, GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.alC C D ∘ₗ
          Matrix.toLin' ((GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.actT D a).map (algebraMap O C)) =
        Matrix.toLin' ((GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.actH D a).map (algebraMap O C)) ∘ₗ GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.alC C D) ∧
      (∀ c : ℤ_[p], GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.actT D (algebraMap ℤ_[p] Λ c) =
        GlobalTheory.Sandwich.padicToO p O c • (1 : Matrix (Fin h) (Fin h) O)) ∧
      (∀ c : ℤ_[p], GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.actH D (algebraMap ℤ_[p] Λ c) =
        GlobalTheory.Sandwich.padicToO p O c • (1 : Matrix (Fin h) (Fin h) O)) := by
  intro p _ C _ _ _ v O _ _ _ _ hv ε hε h Λ _ _ D
  obtain ⟨hdom, -, -, -, hν, hξ, -⟩ := GlobalTheory.T.fontaineAinf_localDomain_xiAdic_order p C v O hv ε hε
  have hμ : mu ε ≠ 0 := by
    rw [← xi_mul_nu]
    refine mul_ne_zero hξ ?_
    intro h0; apply hν; rw [h0, map_zero]
  have hG : ∀ a, D.G * D.ρM a = (D.ρT a).map (ofPadic p O) * D.G := by
    intro a
    apply HodgeTateBound.right_cancel hμ D.G_mul_F
    rw [Matrix.mul_assoc, ← D.F_act, ← Matrix.mul_assoc, D.G_mul_F, Matrix.mul_assoc, D.G_mul_F]
    simp
  have eT : ∀ a, (actT D a).map (algebraMap O C) =
      ((D.ρT a).map (ofPadic p O)).map ((algebraMap O C).comp (fontaineTheta O p)) := fun a => rfl
  have eH : ∀ a, (actH D a).map (algebraMap O C) =
      (D.ρM a).map ((algebraMap O C).comp (fontaineTheta O p)) := fun a => rfl
  have sT : ∀ c : ℤ_[p], (D.ρT (algebraMap ℤ_[p] Λ c)).map (ofPadic p O) = ofPadic p O c • 1 := by
    intro c
    rw [AlgHom.commutes]
    ext i j
    by_cases hij : i = j <;> simp [hij, Matrix.algebraMap_matrix_apply]
  have sc : ∀ c : ℤ_[p], (ofPadic p O c • (1 : Matrix (Fin h) (Fin h) (Ainf p O))).map
      (fontaineTheta O p) = padicToO p O c • 1 := by
    intro c
    ext i j
    by_cases hij : i = j <;> simp [hij, padicToO]
  refine ⟨fun a => ?_, fun a => ?_, fun c => ?_, fun c => ?_⟩
  · rw [eT, eH]; unfold bC redC
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← Matrix.map_mul, ← Matrix.map_mul, hG]
  · rw [eT, eH]; unfold alC redC
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← Matrix.map_mul, ← Matrix.map_mul, D.F_act]
  · rw [← sc, ← sT]; rfl
  · have : D.ρM (algebraMap ℤ_[p] Λ c) = ofPadic p O c • 1 := by
      apply HodgeTateBound.right_cancel hμ D.G_mul_F
      rw [← D.F_act, sT]; simp
    rw [← sc, ← this]; rfl
end GlobalTheory.IotaDet
