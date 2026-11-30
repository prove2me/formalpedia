-- Prove2me | solution 1 for GlobalTheory.DetInv.exists_span_top_of_datum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:04:08.568241+00:00
-- url     : https://prove2.me/submissions/3e40104c-f6e8-4e76-a544-742b960b3068

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_22.hex_e8.Def_ReciprocityTheory_DualLattices_CyclicRecursionStatement
import Definitions.hex_8c.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_XiMulNu
import Definitions.hex_d5.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrder
import Definitions.hex_3b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuCoeffZeroNeZero
import Definitions.hex_5c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRepBasisCharpolyStatement
import Definitions.hex_6b.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyEqOfIntertwined
import Definitions.hex_5f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittRepReductionStructureStatement
import Definitions.hex_47.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanTopOfResidueSpanTop
import Definitions.hex_18.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsResidueFieldTiltStatement
import Definitions.hex_1a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumScalarActionStatement
import Definitions.hex_e1.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveRootTiltLatticeBound
import Theorems.hex_b4.hex_03.Thm_GlobalTheory_AinfXi_ainf_local_xi_order
import Theorems.hex_03.hex_db.Thm_GlobalTheory_DetInv_charpoly_eq_of_intertwined
import Theorems.hex_4e.hex_02.Thm_GlobalTheory_DetInv_mu_coeff_zero_ne_zero
import Theorems.hex_e4.hex_a3.Thm_GlobalTheory_DetInv_span_top_of_residue_span_top
import Theorems.hex_c2.hex_90.Thm_GlobalTheory_T_exists_rep_basis_charpoly
import Theorems.hex_d5.hex_0e.Thm_GlobalTheory_T_exists_residue_field_tilt
import Theorems.hex_df.hex_67.Thm_GlobalTheory_T_sandwich_datum_scalar_action
import Theorems.hex_e0.hex_63.Thm_GlobalTheory_T_witt_rep_reduction_structure


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.Up GlobalTheory.Sandwich Matrix
open GlobalTheory GlobalTheory.DetInv
namespace GlobalTheory.DetInv
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O → ∀ ε : PreTilt O p, IsPrimitiveRoot (root ε).untilt p → ∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [Algebra ℤ_[p] Λ] [Module.Free ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ], ∀ (h : ℕ) (D : Datum ε h Λ), ∀ (d : ℕ) (b : Module.Basis (Fin d) ℤ_[p] Λ), ∃ (N : ℕ) (x : Fin N → Fin h → Ainf p O) (y : Fin N → Fin h → ℤ_[p]), h = N * d ∧ Submodule.span (Ainf p O) (Set.range fun ij : Fin N × Fin d => D.ρM (b ij.2) *ᵥ x ij.1) = ⊤ ∧ Submodule.span ℤ_[p] (Set.range fun ij : Fin N × Fin d => D.ρT (b ij.2) *ᵥ y ij.1) = ⊤ := by
  intro p _ C _ _ _ v O _ _ _ _ hv ε hε Λ _ _ _ _ _ _ h D d b
  obtain ⟨hdom, hloc, -⟩ := GlobalTheory.AinfXi.ainf_local_xi_order p C v O hv ε hε
  haveI := hdom
  haveI := hloc
  obtain ⟨-, hmu, -⟩ := GlobalTheory.DetInv.mu_coeff_zero_ne_zero p C v O hv ε hε
  obtain ⟨N, y, hN, hy, hcp⟩ := GlobalTheory.T.exists_rep_basis_charpoly p Λ h d b D.ρT
  obtain ⟨k, _, _, _, r, hr⟩ := GlobalTheory.T.exists_residue_field_tilt p C v O hv
  obtain ⟨hscal, -⟩ := GlobalTheory.T.sandwich_datum_scalar_action p C v O hv ε hε Λ h D
  let j : Ainf p O →+* WittVector p k := WittVector.map r
  let s : ℤ_[p] →+* WittVector p k := j.comp (ofPadic p O)
  let ρ : Λ →+* Matrix (Fin h) (Fin h) (WittVector p k) := (RingHom.mapMatrix j).comp D.ρM
  have hρscal : ∀ c : ℤ_[p], ρ (algebraMap ℤ_[p] Λ c) = s c • (1 : Matrix (Fin h) (Fin h) (WittVector p k)) := by
    intro c
    simp only [ρ, s, RingHom.comp_apply, hscal c, RingHom.mapMatrix_apply]
    ext i l
    by_cases hil : i = l <;> simp [hil]
  have hcpM : ∀ a : Λ, (D.ρM a).charpoly = ((LinearMap.mulLeft ℤ_[p] a).charpoly ^ N).map (ofPadic p O) := by
    intro a
    rw [GlobalTheory.DetInv.charpoly_eq_of_intertwined (Ainf p O) h (mu ε) D.F D.G ((D.ρT a).map (ofPadic p O)) (D.ρM a) hmu D.G_mul_F (D.F_act a), Matrix.charpoly_map, hcp a]
  have hcpρ : ∀ a, (ρ a).charpoly = ((LinearMap.mulLeft ℤ_[p] a).charpoly ^ N).map s := by
    intro a
    show ((D.ρM a).map j).charpoly = _
    rw [Matrix.charpoly_map, hcpM a, Polynomial.map_map]
  obtain ⟨xb, hxb⟩ := GlobalTheory.T.witt_rep_reduction_structure p Λ k h d N b s ρ hρscal hcpρ
  let c : Ainf p O →+* k := WittVector.constantCoeff.comp j
  have hc : Function.Surjective c := by
    intro z
    obtain ⟨w, rfl⟩ := hr z
    refine ⟨WittVector.teichmuller p w, ?_⟩
    simp [c, j, WittVector.map_teichmuller, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
  choose lift hlift using hc
  refine ⟨N, fun i l => lift (xb i l), y, hN, ?_, hy⟩
  apply GlobalTheory.DetInv.span_top_of_residue_span_top (Ainf p O) k (Fin N × Fin d) h c _ (fun z => ⟨lift z, hlift z⟩)
  convert hxb using 3
  funext ij l
  rw [RingHom.map_mulVec]
  congr 1
  funext m
  exact hlift _
end GlobalTheory.DetInv
