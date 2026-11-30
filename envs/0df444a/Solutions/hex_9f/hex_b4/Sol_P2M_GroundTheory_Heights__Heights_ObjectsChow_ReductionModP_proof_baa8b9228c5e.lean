-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ObjectsChow_ReductionModP_proof_baa8b9228c5e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:45:10.589822+00:00
-- url     : https://prove2.me/submissions/f2fe482f-ea97-4223-90e2-33c4cd6c6131

import Mathlib
import Definitions.hex_18.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsReductionModP
import Definitions.hex_93.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PGenericFibreIdeal
import Definitions.hex_40.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PReductionModP
import Theorems.hex_9b.hex_60.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_ReductionModP_ker_intCast_eq_bbda8c691849

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open GroundTheory.Heights₂.Heights.ObjectsChow
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsMultiProjPrime)
open GroundTheory.Heights₂.Heights.ObjectsChow.ReductionModP
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GroundTheory.Heights₂.Heights.ObjectsChow.ReductionModP
theorem _root_.solution : ReductionModP.Statement := by
  intro n p W F _ hp hW hpW hsurj hpF
  set e := GenericFibreIdeal.blkRingEquiv n
  set φ : MvPolynomial (Fin n) ℤ →+* MvPolynomial (Fin n) F := MvPolynomial.map (Int.castRingHom F)
  set I := (IndefiniteRowSideFullHecke.ArithBezout.finIdeal W).map φ
  have hφ : Function.Surjective φ := MvPolynomial.map_surjective _ hsurj

  have hker : RingHom.ker φ ≤ IndefiniteRowSideFullHecke.ArithBezout.finIdeal W := by
    rw [MvPolynomial.ker_map, ker_intCast_eq hp hpF, Ideal.map_le_iff_le_comap, Ideal.span_le,
      Set.singleton_subset_iff]
    show rename _ (C (p : ℤ)) ∈ W
    rw [rename_C]
    exact hpW
  have hprime : (IndefiniteRowSideFullHecke.ArithBezout.finIdeal W).IsPrime := by
    have := hW.1
    exact Ideal.comap_isPrime _ _
  have hcomapφ : I.comap φ = IndefiniteRowSideFullHecke.ArithBezout.finIdeal W := by
    rw [Ideal.comap_map_of_surjective _ hφ, ← RingHom.ker_eq_comap_bot]
    exact sup_eq_left.mpr hker

  set ψ : MRing (PBlk n) →+* MvPolynomial (Fin n) F := φ.comp e.symm.toRingHom
  have hψ : Function.Surjective ψ := hφ.comp e.symm.surjective
  have hcomapψ : I.comap ψ = W := by
    ext x
    rw [← Ideal.comap_comap, hcomapφ]
    show rename _ (e.symm x) ∈ W ↔ x ∈ W
    exact Iff.of_eq (congrArg (· ∈ W) (e.apply_symm_apply x))
  have hX : ∀ i : Fin n, ψ (X ⟨(), i⟩) = X i := fun i => by
    show MvPolynomial.map _ ((renameEquiv ℤ (GenericFibreIdeal.blkEquiv n)).symm (X ⟨(), i⟩)) = X i
    rw [renameEquiv_symm, renameEquiv_apply, rename_X, map_X]
    rfl
  have hmem : ∀ i : Fin n, (X i : MvPolynomial (Fin n) F) ∈ I ↔ (X ⟨(), i⟩ : MRing (PBlk n)) ∈ W :=
    fun i => by rw [← hcomapψ, Ideal.mem_comap, hX]

  have hg : Function.Surjective ((Ideal.Quotient.mk I).comp ψ) :=
    Ideal.Quotient.mk_surjective.comp hψ
  have hkerg : RingHom.ker ((Ideal.Quotient.mk I).comp ψ) = W := by
    rw [← RingHom.comap_ker, Ideal.mk_ker, hcomapψ]
  have hdim : ringKrullDim (MvPolynomial (Fin n) F ⧸ I) = ringKrullDim (MRing (PBlk n) ⧸ W) :=
    ringKrullDim_eq_of_ringEquiv
      ((RingHom.quotientKerEquivOfSurjective hg).symm.trans (Ideal.quotEquivOfEq hkerg))

  obtain ⟨-, ⟨S, hS, hWS⟩, hrel⟩ := hW
  have hH : I.IsHomogeneous (homogeneousSubmodule (Fin n) F) := by
    rw [← Ideal.map_comap_of_surjective ψ hψ I, hcomapψ, hWS, Ideal.map_span]
    refine Ideal.homogeneous_span _ _ ?_
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨a, ha⟩ := hS s hs
    refine ⟨a (), (mem_homogeneousSubmodule _ _).mpr ?_⟩
    have hs' : s.IsHomogeneous (a ()) := by
      intro m hm
      change Finsupp.weight (fun _ => 1) m = a ()
      rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum, Fintype.sum_sigma]
      simpa using ha m (mem_support_iff.mpr hm) ()
    exact (IsHomogeneous.rename_isHomogeneous hs').map _
  obtain ⟨i, hi⟩ := hrel ()
  refine ⟨⟨Ideal.map_isPrime_of_surjective hφ hker, fun f hf k => homogeneousComponent_mem_of_mem hH hf k,
    ⟨i, fun h => hi ((hmem i).mp h)⟩⟩, hdim, hmem⟩
end GroundTheory.Heights₂.Heights.ObjectsChow.ReductionModP
