-- Prove2me | solution 1 for GlobalTheory.FreeCoh.tensCoc_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:22:46.606371+00:00
-- url     : https://prove2.me/submissions/4514785f-6ad0-40b3-863a-8eb9314a30f3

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
import Theorems.hex_89.hex_3f.Thm_GlobalTheory_FreeCoh_lc_tmul
import Theorems.hex_b6.hex_00.Thm_GlobalTheory_FreeCoh_ev_mul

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
variable {G LL O V : Type} [Group G] [TopologicalSpace G] [Field LL] [CommRing O] [Algebra O LL]
  [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousConstSMul LL V] {ρ : Representation LL G V}
  (L : Lattice (O := O) ρ) (χ : G →* Oˣ) (lam : O)
variable {L lam}
namespace GlobalTheory.FreeCoh
theorem _root_.solution (hB : AdicBasis L lam) {X : Type} [AddCommGroup X] [Module O X]
    (hX : ∀ x : X, ∃ a : ℕ, lam ^ a • x = 0) (c : ↥(latticeCocycles (twLattice L χ⁻¹))) (x : X) :
    tensCoc L χ X c x ∈ Z1 (twCoef (latRep L) χ X) ⊤ := by
  obtain ⟨a, ha⟩ := hX x
  refine ⟨⟨lc_tmul hB x a ha (fun g => evT (twLattice L χ⁻¹) g c) c.2.1.1, fun _ => Submodule.mem_top⟩, ?_⟩
  funext p
  change act L χ p.1 (evT (twLattice L χ⁻¹) p.2 c) ⊗ₜ[O] x - (evT (twLattice L χ⁻¹) (p.1 * p.2) c : ↥L.T) ⊗ₜ[O] x
    + (evT (twLattice L χ⁻¹) p.1 c : ↥L.T) ⊗ₜ[O] x = 0
  rw [ev_mul, TensorProduct.add_tmul]
  abel
end GlobalTheory.FreeCoh
