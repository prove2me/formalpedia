-- Prove2me | solution 1 for GlobalTheory.HWL.FixedBasis.lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:17:24.266652+00:00
-- url     : https://prove2.me/submissions/2a294f2a-372f-4fd1-9e52-4d93dd013fd4

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_e5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousGaloisLatticeMatrixIntegral
import Definitions.hex_e8.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicActionOnRootTower
import Definitions.hex_e1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicKernelFixedBasisWittTensorLattic
import Theorems.hex_82.hex_9a.Thm_GlobalTheory_HWL_FixedBasis_generic
import Theorems.hex_13.hex_94.Thm_GlobalTheory_HWL_FixedBasis_small
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_12.hex_ab.Thm_GlobalTheory_Cyc_exists_basis_lat
import Theorems.hex_ac.hex_e9.Thm_GlobalTheory_PrincipalCompletion_fg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.FixedBasis
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} (AI : LocAinf l P)
variable {G L O : Type} [Group G] [TopologicalSpace G] [Field L] [Algebra ℚ_[l] L] [CommRing O]
  [Algebra O L] [TopologicalSpace L] [Algebra ℤ_[l] O] [FiniteDimensional ℚ_[l] L]
  [IsTopologicalRing L] [T2Space L] [ContinuousSMul ℚ_[l] L]
namespace GlobalTheory.HWL.FixedBasis
theorem _root_.solution [Nontrivial O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
    (hc : ∀ c : ℤ_[l], algebraMap O L (algebraMap ℤ_[l] O c) =
      algebraMap ℚ_[l] L (algebraMap ℤ_[l] ℚ_[l] c)) (T : LocLat G ℚ_[l] L O)
    {W : Type} [CommRing W] [Nontrivial W] [Algebra ℤ_[l] W]
    (hW : IsAdicComplete (Ideal.span {((l : ℕ) : O ⊗[ℤ_[l]] W)}) (O ⊗[ℤ_[l]] W))
    (H : Subgroup G) (a : ↥H →* (W ≃ₐ[ℤ_[l]] W))
    (𝒩 : Set (Subgroup ↥H)) (hnorm : ∀ N ∈ 𝒩, N.Normal)
    (hdir : ∀ N ∈ 𝒩, ∀ N' ∈ 𝒩, ∃ N'' ∈ 𝒩, N'' ≤ N ∧ N'' ≤ N')
    (hfin : ∀ N ∈ 𝒩, Finite (↥H ⧸ N))
    (hopen : ∀ U ∈ nhds (1 : G), ∃ N ∈ 𝒩, ∀ ν ∈ N, (ν : G) ∈ U)
    (hbase : ∀ N ∈ 𝒩, ∀ [Fintype (↥H ⧸ N)] {μ : Type} [Fintype μ] [DecidableEq μ]
      (B : ↥H ⧸ N → Matrix μ μ ℤ_[l]) (q₀ : ↥H ⧸ N), IsUnit (B q₀).det →
      ∃ y : W, (∀ ν ∈ N, a ν y = y) ∧
        IsUnit (∑ q, a q.out y • (B q).map (algebraMap ℤ_[l] W)).det) :
    ∃ e : Module.Basis (Fin (Module.finrank O ↥T.L.T)) (O ⊗[ℤ_[l]] W) (TW (O ⊗[ℤ_[l]] W) T),
      ∀ (g : ↥H) i, TWact (Algebra.TensorProduct.map (AlgHom.id O O) (a g).toAlgHom) T (g : G)
        (e i) = e i := by
  letI := Module.compHom ↥T.L.T (algebraMap ℤ_[l] O)
  obtain ⟨d, ⟨c⟩⟩ := GlobalTheory.Cyc.exists_basis_lat (R := ℤ_[l]) T
  haveI : IsScalarTower ℤ_[l] O ↥T.L.T := ⟨fun c a x => by
    rw [Algebra.smul_def, mul_smul]; rfl⟩
  haveI := T.L.free
  haveI : Module.Finite O ↥T.L.T := Module.Finite.iff_fg.2 T.L.fg
  haveI : Nontrivial (O ⊗[ℤ_[l]] W) :=
    Module.FaithfullyFlat.lTensor_nontrivial ℤ_[l] O W
  let ρ : ↥H →* (↥T.L.T →ₗ[O] ↥T.L.T) :=
    { toFun := fun h => T.actT (h : G)
      map_one' := LinearMap.ext fun x => Subtype.ext (by
        change T.ρ 1 (x : T.V) = x
        rw [map_one]; rfl)
      map_mul' := fun g h => LinearMap.ext fun x => Subtype.ext (by
        change T.ρ ((g : G) * h) (x : T.V) = T.ρ g (T.ρ h (x : T.V))
        rw [map_mul]; rfl) }
  refine generic (Module.finBasis O ↥T.L.T) c ρ a l 𝒩 hnorm hdir hfin (fun m => ?_) hbase
  exact hopen _ (small hc T (Module.finBasis O ↥T.L.T) m c)
end GlobalTheory.HWL.FixedBasis
