-- Prove2me | solution 1 for GlobalTheory.DetInv.iotaScalar_of_freeForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:09:28.752575+00:00
-- url     : https://prove2.me/submissions/5ffc5d14-7f2b-4176-b27c-e5c943067aff

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_c3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrderStatement
import Definitions.hex_0d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumEigenMultiplicityStatement
import Definitions.hex_1a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumScalarActionStatement
import Definitions.hex_6d.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaProjectionStatement
import Definitions.hex_3d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaProjectionIntertwiningStatement
import Definitions.hex_c4.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaProjectionSurjectiveEigenStatement
import Definitions.hex_4a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDetLineCoordinateIsoStatement
import Definitions.hex_35.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeScalingValuationEqStatement
import Definitions.hex_12.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerMapsEigenspacesStatement
import Definitions.hex_56.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantValuationOrderSum
import Theorems.hex_74.hex_ec.Thm_GlobalTheory_T_exists_det_line_coordinate_iso
import Theorems.hex_8c.hex_03.Thm_GlobalTheory_T_exists_theta_projection
import Theorems.hex_88.hex_9a.Thm_GlobalTheory_T_fontaineAinf_localDomain_xiAdic_order
import Theorems.hex_c7.hex_b4.Thm_GlobalTheory_T_intertwiner_maps_eigenspaces
import Theorems.hex_37.hex_a4.Thm_GlobalTheory_T_lattice_scaling_valuation_eq
import Theorems.hex_e6.hex_21.Thm_GlobalTheory_T_sandwich_datum_eigen_multiplicity
import Theorems.hex_df.hex_67.Thm_GlobalTheory_T_sandwich_datum_scalar_action
import Theorems.hex_3b.hex_b0.Thm_GlobalTheory_T_theta_projection_intertwining
import Theorems.hex_d1.hex_40.Thm_GlobalTheory_T_theta_projection_surjective_eigen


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
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O → ∀ (ε : PreTilt O p), IsPrimitiveRoot (root ε).untilt p → ∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [Algebra ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ] [FaithfulSMul ℤ_[p] Λ], ∀ (N h : ℕ) , h = Module.finrank ℤ_[p] Λ * N → ∀ (D : Datum ε h Λ) (ψ : RL p O Λ →+* RL p O Λ) (Φ : FreeForm D N ψ) (τ : Λ →+* O) (f : RL p O Λ →+* O), IsTheta τ f → ∀ ι (lam : C), IsIota C D τ N ι → ι '' (detLattice C (actT D) τ N : Set (detLine C (actT D) τ N)) = (fun w => lam • w) '' (detLattice C (actH D) τ N : Set (detLine C (actH D) τ N)) → ∃ l₀ : C, v l₀ = v lam ∧ IotaScalar (Φ.F.map ((algebraMap O C).comp f)) (Φ.G.map ((algebraMap O C).comp f)) (D.lieRank τ) l₀ := by
  intro p _ C _ _ _ v O _ _ _ _ hv ε hε Λ _ _ _ _ _ _ N h hh D ψ Φ τ f hf ι lam hι hlat
  obtain ⟨-, -, -, hθs, -, -, -⟩ := GlobalTheory.T.fontaineAinf_localDomain_xiAdic_order p C v O hv ε hε
  have hinj : Function.Injective (algebraMap O C) := hv.hom_inj
  have hfs : Function.Surjective f := by
    intro y
    obtain ⟨a, rfl⟩ := hθs y
    exact ⟨a ⊗ₜ 1, by rw [hf]; simp⟩
  obtain ⟨⟨-, hTtop, hTrk⟩, ⟨-, hHtop, hHrk⟩⟩ := GlobalTheory.T.sandwich_datum_eigen_multiplicity p C v O hv ε hε Λ N h hh D
  obtain ⟨πT, hπT⟩ := GlobalTheory.T.exists_theta_projection p O C Λ N h τ f Φ.eT hf
  obtain ⟨πH, hπH⟩ := GlobalTheory.T.exists_theta_projection p O C Λ N h τ f Φ.eM hf
  obtain ⟨qT, hqT, hqTL⟩ : ∃ q : eig C (actT D) τ ≃ₗ[C] (Fin N → C), (∀ x, q x = πT x) ∧
      ∀ x, x ∈ quotLattice C (actT D) τ ↔ ∀ i, q x i ∈ (algebraMap O C).range :=
    GlobalTheory.T.theta_projection_surjective_eigen p O C Λ N h τ f (rhoTA D) Φ.eT πT hinj hθs hfs hf Φ.frameT hπT hTtop (hTrk τ)
  obtain ⟨qH, hqH, hqHL⟩ : ∃ q : eig C (actH D) τ ≃ₗ[C] (Fin N → C), (∀ x, q x = πH x) ∧
      ∀ x, x ∈ quotLattice C (actH D) τ ↔ ∀ i, q x i ∈ (algebraMap O C).range :=
    GlobalTheory.T.theta_projection_surjective_eigen p O C Λ N h τ f D.ρM Φ.eM πH hinj hθs hfs hf Φ.frameM hπH hHtop (hHrk τ)
  obtain ⟨δT, hδT, hδTL⟩ := GlobalTheory.T.exists_det_line_coordinate_iso C O Λ h N (actT D) τ qT hqTL
  obtain ⟨δH, hδH, hδHL⟩ := GlobalTheory.T.exists_det_line_coordinate_iso C O Λ h N (actH D) τ qH hqHL
  obtain ⟨l₀, hl₀v, hl₀⟩ := GlobalTheory.T.lattice_scaling_valuation_eq C v O _ _
    (detLattice C (actT D) τ N : Set (detLine C (actT D) τ N))
    (detLattice C (actH D) τ N : Set (detLine C (actH D) τ N)) δT δH ι lam hv
    (fun w => hδTL w) (fun w => hδHL w) hlat
  obtain ⟨-, -, hGρ, -, -⟩ := GlobalTheory.T.sandwich_datum_scalar_action p C v O hv ε hε Λ h D
  have hG : ∀ l, D.G.map (WittVector.fontaineTheta O p) * actH D l =
      actT D l * D.G.map (WittVector.fontaineTheta O p) := by
    intro l
    have e := congrArg (fun M => M.map (WittVector.fontaineTheta O p)) (hGρ l)
    simpa [Matrix.map_mul, actH, actT, rhoTA, Matrix.map_map, padicToO] using e
  have hF : ∀ l, D.F.map (WittVector.fontaineTheta O p) * actT D l =
      actH D l * D.F.map (WittVector.fontaineTheta O p) := by
    intro l
    have e := congrArg (fun M => M.map (WittVector.fontaineTheta O p)) (D.F_act l)
    simpa [Matrix.map_mul, actH, actT, Matrix.map_map, padicToO] using e
  have hbmem : ∀ y : eig C (actH D) τ, bC C D y ∈ eig C (actT D) τ := by
    intro y
    apply (GlobalTheory.T.intertwiner_maps_eigenspaces C O Λ h (actH D) (actT D) _ hG).1 τ
    exact ⟨y, y.2, rfl⟩
  have hamem : ∀ x : eig C (actT D) τ, alC C D x ∈ eig C (actH D) τ := by
    intro x
    apply (GlobalTheory.T.intertwiner_maps_eigenspaces C O Λ h (actT D) (actH D) _ hF).1 τ
    exact ⟨x, x.2, rfl⟩
  refine ⟨l₀, hl₀v, ?_⟩
  intro X Y hX hY
  have h1 : ∀ i : Fin N, (i : ℕ) < D.lieRank τ →
      ((qT.symm (X i) : eig C (actT D) τ) : Fin h → C) = bC C D (qH.symm (Y i)) := by
    intro i hi
    have hz : qT ⟨bC C D (qH.symm (Y i)), hbmem _⟩ = X i := by
      rw [hqT]
      show πT (redC C D.G (qH.symm (Y i))) = X i
      rw [GlobalTheory.T.theta_projection_intertwining p O C Λ N h f Φ.eM Φ.eT πH πT D.G Φ.G hπH hπT Φ.matG, ← hqH,
        qH.apply_symm_apply, hX i hi]
    rw [← hz, qT.symm_apply_apply]
  have h2 : ∀ i : Fin N, D.lieRank τ ≤ (i : ℕ) →
      ((qH.symm (Y i) : eig C (actH D) τ) : Fin h → C) = alC C D (qT.symm (X i)) := by
    intro i hi
    have hz : qH ⟨alC C D (qT.symm (X i)), hamem _⟩ = Y i := by
      rw [hqH]
      show πH (redC C D.F (qT.symm (X i))) = Y i
      rw [GlobalTheory.T.theta_projection_intertwining p O C Λ N h f Φ.eT Φ.eM πT πH D.F Φ.F hπT hπH Φ.matF, ← hqT,
        qT.apply_symm_apply, hY i hi]
    rw [← hz, qH.symm_apply_apply]
  have e := hl₀ (exteriorPower.ιMulti C N fun i => qT.symm (X i))
  rw [hι _ _ h1 h2, hδH, hδT] at e
  simpa using e
end GlobalTheory.DetInv
