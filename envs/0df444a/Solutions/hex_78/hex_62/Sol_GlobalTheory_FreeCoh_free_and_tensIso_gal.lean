-- Prove2me | solution 1 for GlobalTheory.FreeCoh.free_and_tensIso_gal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:04:28.247193+00:00
-- url     : https://prove2.me/submissions/22dbed46-32b0-406d-a47d-7a5a2c49b30d

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_cc.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteResidueField
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodCoefficientRingPadicIntegersFinExt
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_da.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardH1LocalEulerFormulaStatement
import Definitions.hex_cf.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticePowSmulNhdsZeroBasisStatement
import Definitions.hex_d0.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdicallyCompleteLatticeReductionActionStatement
import Definitions.hex_f3.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeTwistExactSequenceCohomologyStatement
import Definitions.hex_49.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowSmulEqZero
import Theorems.hex_33.hex_35.Thm_GlobalTheory_FreeCoh_free_and_tensIso
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f9.hex_66.Thm_GlobalTheory_T_lattice_pow_smul_nhds_zero_basis
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AdmLoc Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Filter Topology
open scoped TensorProduct
open Formalism.MainNotions.N (twistRep coefRep)
open ReciprocityTheory.Def (Z1 H1 H2 B1 d0)
noncomputable section
open GlobalTheory GlobalTheory.FreeCoh
namespace GlobalTheory.FreeCoh
theorem _root_.solution {G Qp LL O : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Field Qp]
    [Field LL] [Algebra Qp LL] [CommRing O] [Algebra O LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O LL] (Γ : GalData G Qp LL O)
    (hi : Irreducible Γ.lam) (hA : IsAdicComplete (IsLocalRing.maximalIdeal O) O)
    (hF : Finite (IsLocalRing.ResidueField O)) (hO : IsOpen (Set.range (algebraMap O LL)))
    (hU : ∀ U ∈ 𝓝 (0 : LL), ∃ a : ℕ, ∀ x : O, algebraMap O LL (Γ.lam ^ a * x) ∈ U)
    (hχ : Continuous fun g => algebraMap O LL (Γ.χ₁ g)) {l : ℕ} (hl : ¬ IsUnit (l : O))
    (h0 : (GlobalTheory.IndefiniteRowSideFullHecke.InvariantsVanishing.resRep Γ).invariants = ⊥) (h2 : Subsingleton (H2 (GlobalTheory.IndefiniteRowSideFullHecke.InvariantsVanishing.resRep Γ) ⊤)) {r n d : ℕ}
    (hr' : Module.finrank LL Γ.T₀.V = r) (hn : n = d)
    (hE : ∀ (M : Type) [AddCommGroup M] [Module O M] [Finite M] (π : Representation O G M), (∀ m : M, l • m = 0) →
      (∀ m, IsLocallyConstant fun g => π g m) → π.invariants = ⊥ → Subsingleton (H2 π ⊤) →
      Nat.card (H1 π ⊤) = Nat.card M ^ d) :
    (Module.Free O (GlobalTheory.IndefiniteRowSideFullHecke.InvariantsVanishing.HH Γ) ∧ Module.Finite O (GlobalTheory.IndefiniteRowSideFullHecke.InvariantsVanishing.HH Γ) ∧
      Module.finrank O (GlobalTheory.IndefiniteRowSideFullHecke.InvariantsVanishing.HH Γ) = r * n) ∧
    ∀ (X : Type) [AddCommGroup X] [Module O X] [Finite X], TensIso Γ.T₀.L Γ.χ₁ X := by
  subst hr' hn
  have : IsTopologicalAddGroup Γ.T₀.V := IsModuleTopology.topologicalAddGroup LL Γ.T₀.V
  have : ContinuousSMul LL Γ.T₀.V := IsModuleTopology.toContinuousSMul LL Γ.T₀.V
  have hl0 : algebraMap O LL Γ.lam ≠ 0 := fun h =>
    hi.ne_zero (IsFractionRing.injective O LL (h.trans (map_zero _).symm))
  have hr : Module.finrank O ↥Γ.T₀.L.T = Module.finrank LL Γ.T₀.V := by
    have : Submodule.IsLattice LL Γ.T₀.L.T := ⟨Γ.T₀.L.fg, Γ.T₀.L.span⟩
    rw [Module.finrank, Module.finrank, Submodule.IsLattice.rank' LL]
  have hm := hi.maximalIdeal_eq
  have hF' : Finite (O ⧸ IsLocalRing.maximalIdeal O) := hF
  have hd : Γ.lam ∣ (l : O) := by
    rw [← Ideal.mem_span_singleton, ← hm]; exact hl
  rw [hm] at hA hF'
  rw [← hr]
  refine free_and_tensIso Γ.χ₁ hi
    (GlobalTheory.T.lattice_pow_smul_nhds_zero_basis LL O Γ.T₀.V Γ.T₀.L.T Γ.lam Γ.T₀.L.fg Γ.T₀.L.span hO hl0 hU) (fun v => ?_) hl0 h0 h2
    fun _ hlc => hE _ _ (fun m => ?_) hlc h0 h2
  · have h := (hχ.comp continuous_inv).smul (Γ.T₀.cont v)
    refine h.congr fun g => ?_
    change algebraMap O LL (Γ.χ₁ g⁻¹) • Γ.T₀.ρ g v = _
    rw [map_inv]
    rfl
  · rw [← Nat.cast_smul_eq_nsmul O]
    refine smul_tensor_eq_zero (fun x => ?_) m
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton.mpr hd))
end GlobalTheory.FreeCoh
