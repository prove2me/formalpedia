-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MirFourier.FiniteInversion.fourier_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:46:42.099556+00:00
-- url     : https://prove2.me/submissions/33c3842a-03a7-492a-ad77-20e2da22c657

import Mathlib
import Definitions.hex_53.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnipMir
import Definitions.hex_de.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedKernelOfSmallBoxCharacter
import Theorems.hex_90.hex_c3.Thm_GlobalTheory_CompanionTheory_MirFourier_FiniteInversion_eq_zero_of_orthogonal
import Theorems.hex_52.hex_34.Thm_GlobalTheory_CompanionTheory_MirFourier_FiniteInversion_isCompact_box
import Theorems.hex_35.hex_34.Thm_GlobalTheory_CompanionTheory_MirFourier_FiniteInversion_isOpen_box
import Theorems.hex_6a.hex_69.Thm_GlobalTheory_CompanionTheory_MirFourier_FiniteInversion_dotProduct_mem_valBall
import Theorems.hex_30.hex_fc.Thm_GlobalTheory_CompanionTheory_MirFourier_FiniteInversion_chi_eq_one
import Theorems.hex_86.hex_f2.Thm_GlobalTheory_CompanionTheory_MirFourier_FiniteInversion_isOpen_ker_chiOn
import Theorems.hex_3a.hex_ae.Thm_GlobalTheory_CompanionTheory_MirFourier_FiniteInversion_sum_ev_eq_zero
import Theorems.hex_a3.hex_94.Thm_GlobalTheory_CompanionTheory_MirFourier_FiniteInversion_exists_chi_ne_one
import Theorems.hex_ef.hex_6c.Thm_GlobalTheory_CompanionTheory_TwistedAverage_exists_sum_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.BZMir GroundTheory.LocalField Matrix GlobalTheory.CompanionTheory.MirFourier
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MirFourier GlobalTheory.CompanionTheory.MirFourier.FiniteInversion
open GlobalTheory.CompanionTheory.TwistedAverage
namespace GlobalTheory.CompanionTheory.MirFourier.FiniteInversion
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ψ : AddChar k Circle), Continuous ψ → ψ ≠ 1 → ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (Multiplicative (Fin n → k)) V), IsSmooth ρ → ∀ (v : V) (N J : ℤ), J ≤ N → (∀ x ∈ box k n N, ρ x v = v) → (∀ a : Fin n → k, (∀ i, a i ∈ valBall k (addCharConductor ψ - N)) → v ∈ twKer ρ (box k n J) (chiOn k ψ a (box k n J))) → v = 0 := by
  intro k _ _ _ _ ψ hψ hψ1 n V _ _ ρ hρ v N J hJN hfix htw
  classical
  have hfin : ∀ (A B : Subgroup (Multiplicative (Fin n → k))), IsCompact (A : Set (Multiplicative (Fin n → k))) →
      IsOpen (B : Set (Multiplicative (Fin n → k))) → (B.subgroupOf A).FiniteIndex := by
    intro A B hA hB
    haveI : CompactSpace A := isCompact_iff_compactSpace.mp hA
    haveI : Finite (A ⧸ B.subgroupOf A) := Subgroup.quotient_finite_of_isOpen _ (by
      rw [Subgroup.coe_subgroupOf]
      exact hB.preimage continuous_subtype_val)
    exact Subgroup.finiteIndex_of_finite_quotient
  haveI : ((box k n N).subgroupOf (box k n J)).FiniteIndex :=
    hfin _ _ (isCompact_box n J) (isOpen_box n N)
  haveI : ((box k n (addCharConductor ψ - J)).subgroupOf
      (box k n (addCharConductor ψ - N))).FiniteIndex :=
    hfin _ _ (isCompact_box n (addCharConductor ψ - N)) (isOpen_box n (addCharConductor ψ - J))
  letI : Fintype (box k n (addCharConductor ψ - N) ⧸
      (box k n (addCharConductor ψ - J)).subgroupOf (box k n (addCharConductor ψ - N))) :=
    Subgroup.fintypeQuotientOfFiniteIndex
  refine eq_zero_of_orthogonal ρ (box k n J)
    (I := box k n (addCharConductor ψ - N) ⧸
      (box k n (addCharConductor ψ - J)).subgroupOf (box k n (addCharConductor ψ - N)))
    (fun q => chiOn k ψ (q.out : Multiplicative (Fin n → k)).toAdd (box k n J))
    ((box k n N).subgroupOf (box k n J)) ?_ ?_ ?_ ?_
  · intro x hx
    exact hfix x (Subgroup.mem_subgroupOf.mp hx)
  · intro q
    exact exists_sum_eq_zero hρ (isCompact_box n J) _ (isOpen_ker_chiOn hψ hψ1 _ _)
      (htw _ (fun i => q.out.2 i))
  · intro x hx
    have hxN : (x : Multiplicative (Fin n → k)) ∈ box k n N := Subgroup.mem_subgroupOf.mp hx
    have hone : ∀ q : box k n (addCharConductor ψ - N) ⧸
        (box k n (addCharConductor ψ - J)).subgroupOf (box k n (addCharConductor ψ - N)),
        (((chiOn k ψ (q.out : Multiplicative (Fin n → k)).toAdd (box k n J) x)⁻¹ : ℂˣ) : ℂ) = 1 := by
      intro q
      have hmem := dotProduct_mem_valBall (fun i => q.out.2 i) (fun i => hxN i)
      rw [sub_add_cancel] at hmem
      have h := chi_eq_one hψ hψ1 hmem
      show (((chi k ψ (q.out : Multiplicative (Fin n → k)).toAdd (x : Multiplicative (Fin n → k)))⁻¹ :
        ℂˣ) : ℂ) = 1
      rw [h, inv_one, Units.val_one]
    rw [Finset.sum_congr rfl (fun q _ => hone q), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
  · intro x hx
    have hxN : (x : Multiplicative (Fin n → k)) ∉ box k n N :=
      fun h => hx (Subgroup.mem_subgroupOf.mpr h)
    obtain ⟨l, hl, hne⟩ := exists_chi_ne_one hψ hψ1 hxN
    have hT : ∀ t ∈ box k n (addCharConductor ψ - J),
        chi k ψ (Multiplicative.toAdd t) (x : Multiplicative (Fin n → k)) = 1 := by
      intro t ht
      have hmem := dotProduct_mem_valBall (fun i => ht i) (fun i => x.2 i)
      rw [sub_add_cancel] at hmem
      exact chi_eq_one hψ hψ1 hmem
    exact sum_ev_eq_zero ψ (box k n (addCharConductor ψ - N)) (box k n (addCharConductor ψ - J))
      (x : Multiplicative (Fin n → k)) hT hl hne
end GlobalTheory.CompanionTheory.MirFourier.FiniteInversion
