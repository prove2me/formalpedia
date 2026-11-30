-- Prove2me | solution 1 for GlobalTheory.WeakTop.exists_top_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:34:00.936568+00:00
-- url     : https://prove2.me/submissions/7ffb85fc-e332-417b-9e82-62e97f5573ca

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_7d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOrbitPadicComplex
import Definitions.hex_e5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousGaloisLatticeMatrixIntegral
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_a1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeakTopologyWittTiltTensor
import Theorems.hex_16.hex_aa.Thm_GlobalTheory_WeakTop_exists_top_tensor
import Theorems.hex_07.hex_4a.Thm_GlobalTheory_WeakTop_compact_of_basis
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_42.hex_2a.Thm_GlobalTheory_Cyc_continuous_coord_lat
import Theorems.hex_f9.hex_d3.Thm_GlobalTheory_Cyc_continuous_form_of_moduleTopology
import Theorems.hex_12.hex_ab.Thm_GlobalTheory_Cyc_exists_basis_lat
import Theorems.hex_76.hex_50.Thm_GlobalTheory_Cyc_exists_form_lat
import Theorems.hex_f4.hex_e0.Thm_GlobalTheory_HasTriangularWeight_smul
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_f4.hex_cf.Thm_GlobalTheory_IsPolynomialFunction_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology TensorProduct
open GlobalTheory GlobalTheory.WeakTop
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l}
namespace GlobalTheory.WeakTop
theorem _root_.solution {G L O W : Type} [Group G] [TopologicalSpace G] [Field L] [Algebra ℚ_[l] L]
    [CommRing O] [Algebra O L] [TopologicalSpace L] [Algebra ℤ_[l] O] [FiniteDimensional ℚ_[l] L]
    [IsTopologicalRing L] [T2Space L] [ContinuousSMul ℚ_[l] L] [Module.Free ℤ_[l] O]
    [Module.Finite ℤ_[l] O]
    (hc : ∀ c : ℤ_[l], algebraMap O L (algebraMap ℤ_[l] O c) =
      algebraMap ℚ_[l] L (algebraMap ℤ_[l] ℚ_[l] c))
    [CommRing W] [Algebra ℤ_[l] W] [TopologicalSpace W] [IsTopologicalRing W] [T2Space W]
    (hW : Continuous (algebraMap ℤ_[l] W)) (hi : Function.Injective (algebraMap ℤ_[l] W))
    (σ : G → (W →ₐ[ℤ_[l]] W)) (hσ : Continuous fun q : G × W => σ q.1 q.2)
    (T : LocLat G ℚ_[l] L O) :
    ∃ τ : TopologicalSpace (TW (O ⊗[ℤ_[l]] W) T), letI := τ
      T2Space (TW (O ⊗[ℤ_[l]] W) T) ∧ IsTopologicalAddGroup (TW (O ⊗[ℤ_[l]] W) T) ∧
      Continuous (fun q : G × TW (O ⊗[ℤ_[l]] W) T =>
        TWact (Algebra.TensorProduct.map (AlgHom.id O O) (σ q.1)) T q.1 q.2) ∧
      Topology.IsEmbedding (fun t : ↥T.L.T => (1 : O ⊗[ℤ_[l]] W) ⊗ₜ[O] t) ∧
      CompactSpace ↥T.L.T ∧ ∀ U ∈ nhds (0 : ↥T.L.T), ∃ k : ℕ, ∀ t : ↥T.L.T, l ^ k • t ∈ U := by
  letI := Module.compHom ↥T.L.T (algebraMap ℤ_[l] O)
  haveI : IsScalarTower ℤ_[l] O ↥T.L.T := ⟨fun c a x => by
    rw [Algebra.smul_def, mul_smul]; rfl⟩
  obtain ⟨d, ⟨b⟩⟩ := GlobalTheory.Cyc.exists_basis_lat (R := ℤ_[l]) T
  have hemb : Topology.IsInducing (algebraMap ℤ_[l] ℚ_[l]) := Topology.IsInducing.subtypeVal
  have hb : ∀ i, Continuous fun t : ↥T.L.T => b.repr t i := by
    intro i
    obtain ⟨φ, hφ⟩ := GlobalTheory.Cyc.exists_form_lat hc T b i
    have h1 : Continuous φ := GlobalTheory.Cyc.continuous_form_of_moduleTopology (L := L) φ
    exact hemb.continuous_iff.2 ((h1.comp continuous_subtype_val).congr hφ)
  have hρ : ∀ i j, Continuous fun g : G => b.repr (T.actT g (b j)) i := fun i j =>
    hemb.continuous_iff.2 (GlobalTheory.Cyc.continuous_coord_lat hc T b (b j) i)
  have hs : ∀ t : ↥T.L.T, Continuous fun c : ℤ_[l] => c • t := by
    intro t
    refine continuous_induced_rng.2 ?_
    haveI : ContinuousSMul L T.V := IsModuleTopology.toContinuousSMul _ _
    have h1 : Continuous fun c : ℤ_[l] =>
        algebraMap ℚ_[l] L (algebraMap ℤ_[l] ℚ_[l] c) • (t : T.V) :=
      ((continuous_algebraMap ℚ_[l] L).comp hemb.continuous).smul continuous_const
    refine h1.congr fun c => ?_
    rw [← hc, algebraMap_smul]
    rfl
  haveI : ContinuousAdd ↥T.L.T := T.L.T.toAddSubmonoid.continuousAdd
  obtain ⟨hcpt, hU⟩ := compact_of_basis b hs
  obtain ⟨τ, a1, a2, a3, a4⟩ := exists_top_tensor (O := O) (W := W) b hb hW hi σ hσ
    (fun g => T.actT g) hρ
  exact ⟨τ, a1, a2, a3, a4, hcpt, hU⟩
end GlobalTheory.WeakTop
