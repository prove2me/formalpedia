-- Prove2me | solution 1 for GlobalTheory.DetInv.exists_detElt_lieRank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:08:44.747253+00:00
-- url     : https://prove2.me/submissions/6425fc3e-c2d7-48e3-90c4-fc5e2934e83f

import Mathlib
import Definitions.hex_6d.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDetEltOne
import Definitions.hex_c3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrderStatement
import Definitions.hex_bd.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfElementThetaCompatibleStatement
import Definitions.hex_e0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeadDet
import Definitions.hex_7e.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeadMulUnique
import Definitions.hex_17.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTensorExists
import Definitions.hex_c3.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantFrameComparisonUnitStatement
import Definitions.hex_68.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantValuationOrderStatement
import Definitions.hex_26.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantValuationOrderSumStatement
import Definitions.hex_12.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantValuationIotaScalarStatement
import Definitions.hex_b5.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiDeterminantElementProperty
import Theorems.hex_85.hex_d4.Thm_GlobalTheory_DetInv_isTheta_unique
import Theorems.hex_1e.hex_7f.Thm_GlobalTheory_DetInv_lead_mul_unique
import Theorems.hex_5b.hex_71.Thm_GlobalTheory_DetInv_theta_tensor_exists
import Theorems.hex_d6.hex_44.Thm_GlobalTheory_LeadDet_lead_det
import Theorems.hex_fa.hex_a6.Thm_GlobalTheory_T_ainf_element_theta_compatible
import Theorems.hex_78.hex_76.Thm_GlobalTheory_T_determinant_frame_comparison_unit
import Theorems.hex_d8.hex_57.Thm_GlobalTheory_T_determinant_valuation_iota_scalar
import Theorems.hex_f6.hex_7d.Thm_GlobalTheory_T_determinant_valuation_order
import Theorems.hex_c2.hex_32.Thm_GlobalTheory_T_determinant_valuation_order_sum
import Theorems.hex_88.hex_9a.Thm_GlobalTheory_T_fontaineAinf_localDomain_xiAdic_order


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv
namespace GlobalTheory.DetInv
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O → ∀ (ε : PreTilt O p), IsPrimitiveRoot (root ε).untilt p → ∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [Algebra ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ] [FaithfulSMul ℤ_[p] Λ], ∀ (ψ : RL p O Λ →+* RL p O Λ), IsPsi ψ → ∀ (N h : ℕ), h = Module.finrank ℤ_[p] Λ * N → ∀ (D : Datum ε h Λ) (τ : Λ →+* O) ι (lam : C), IsIota C D τ N ι → ι '' (detLattice C (actT D) τ N : Set (detLine C (actT D) τ N)) = (fun w => lam • w) '' (detLattice C (actH D) τ N : Set (detLine C (actH D) τ N)) → ∃ (Δ : RL p O Λ) (c : (Λ →+* O) → C), IsDetElt ε ψ N Δ ∧ HasOrders C ε N Δ D.lieRank c ∧ v (c τ) = v lam * v (algebraMap O C (WittVector.fontaineTheta O p (nu ε))) ^ D.lieRank τ := by
  intro p _ C _ _ _ v O _ _ _ _ hv ε hε Λ _ _ _ _ _ _ ψ hψ N h hh D τ ι lam hι hlat
  classical
  obtain ⟨Φ⟩ := GlobalTheory.T.determinant_frame_comparison_unit p C v O hv ε hε Λ N h hh D ψ hψ
  obtain ⟨-, -, -, -, -, hxi, -⟩ := GlobalTheory.T.fontaineAinf_localDomain_xiAdic_order p C v O hv ε hε
  let c : (Λ →+* O) → C := fun σ =>
    if hσ : ∃ f, IsTheta σ f then
      Classical.choose (GlobalTheory.T.determinant_valuation_iota_scalar p C v O hv ε hε Λ N h hh D ψ Φ σ hσ.choose hσ.choose_spec).2
    else 0
  have hc : ∀ σ f, IsTheta σ f → D.lieRank σ ≤ N ∧ c σ ≠ 0 ∧
      Lead ((algebraMap O C).comp f) (inA (xi ε)) Φ.F.det (D.lieRank σ) (c σ) := by
    intro σ f hf
    have hσ : ∃ f, IsTheta σ f := ⟨f, hf⟩
    have hfe : hσ.choose = f := isTheta_unique hσ.choose_spec hf
    have H := GlobalTheory.T.determinant_valuation_iota_scalar p C v O hv ε hε Λ N h hh D ψ Φ σ hσ.choose hσ.choose_spec
    have hcs := Classical.choose_spec H.2
    have hcσ : c σ = Classical.choose H.2 := by simp only [c, dif_pos hσ]
    rw [hcσ]
    refine ⟨H.1, hcs.1, ?_⟩
    rw [← hfe]
    exact hcs.2
  have hψdet : ψ Φ.F.det = (Φ.F.map ψ).det := by rw [RingHom.map_det]; rfl
  refine ⟨Φ.F.det, c, ⟨⟨Φ.G.det, ?_⟩, Φ.Ψ.det, ?_, ⟨Φ.Ψ'.det, ?_⟩⟩, fun σ f hf => hc σ f hf, ?_⟩
  · rw [← Matrix.det_mul, Φ.F_mul_G, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  · rw [hψdet, ← Matrix.det_mul, ← Φ.F_eq]
  · rw [← Matrix.det_mul, Φ.Ψ_mul, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  · obtain ⟨f, hf, -, -, -⟩ := theta_tensor_exists p C v O hv ε hε Λ τ
    obtain ⟨l₀, hl₀, hiota⟩ := GlobalTheory.T.determinant_valuation_order_sum p C v O hv ε hε Λ N h hh D ψ Φ τ f hf ι lam hι hlat
    have hrank := GlobalTheory.T.determinant_valuation_order p C v O hv ε hε Λ N h hh D ψ Φ τ f hf
    have hmu : (inA (mu ε) : RL p O Λ) = (inA (xi ε) : RL p O Λ) * inA (nu ε) := by
      rw [← map_mul, xi_mul_nu]
    have hFG : Φ.F * Φ.G =
        ((inA (xi ε) : RL p O Λ) * inA (nu ε)) • (1 : Matrix (Fin N) (Fin N) (RL p O Λ)) := by
      rw [Φ.F_mul_G, hmu]
    rw [← hrank] at hiota
    have hlead := GlobalTheory.LeadDet.lead_det (RL p O Λ) C ((algebraMap O C).comp f) (inA (xi ε))
      (inA (nu ε)) N Φ.F Φ.G l₀ hFG hiota
    rw [hrank] at hlead
    obtain ⟨-, -, hcl⟩ := hc τ f hf
    have hξreg : (inA (xi ε) : RL p O Λ) ∈ nonZeroDivisors (RL p O Λ) :=
      GlobalTheory.T.ainf_element_theta_compatible p C v O hv ε hε Λ (xi ε) hxi
    have heq := GlobalTheory.DetInv.lead_mul_unique (RL p O Λ) C ((algebraMap O C).comp f) (inA (xi ε))
      Φ.F.det 1 (D.lieRank τ) _ (c τ) hξreg hlead (by rwa [one_mul])
    have hA : f (inA (nu ε)) = WittVector.fontaineTheta O p (nu ε) := by
      show f (algebraMap (Ainf p O) (RL p O Λ) (nu ε)) = _
      rw [Algebra.TensorProduct.algebraMap_apply, hf]
      simp
    rw [heq, map_one, one_mul, map_mul, map_pow, hl₀, RingHom.comp_apply, hA]
end GlobalTheory.DetInv
