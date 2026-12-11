-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.XXb.deg_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T21:20:33.059957+00:00
-- url     : https://prove2.me/submissions/c402a66d-e368-468c-ba77-07b82b96e0e1

import Definitions.hex_b2.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PosULeIff
import Definitions.hex_46.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PosTLSurj
import Definitions.hex_ce.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ThresholdGeOddPosition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.Proposition5Numerics.XXb
variable {O : Type} [CommRing O] {r K : ℕ}
theorem solution (A : MvPolynomial (ℤ × Fin r) O) (B : MvPolynomial (ℤ × Fin K) O) (mm : ℤ × Fin (r + K) →₀ ℕ)
    (hmm : mm ∈ (plEmb O r K A * nmEmb O r K B).support) :
    ∃ ua ∈ A.support, ∃ ub ∈ B.support, ∀ x, (∀ c : Fin r, mm (x, Fin.castAdd K c) = ua (x, c)) ∧
      ∀ c : Fin K, mm (x, Fin.natAdd r c) = ub (x, c) := by
  unfold plEmb nmEmb at hmm
  have hf : Function.Injective (fun v : ℤ × Fin r => (v.1, Fin.castAdd K v.2)) := by
    intro a b h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Fin.castAdd_injective _ _ h.2)
  have hg : Function.Injective (fun v : ℤ × Fin K => (v.1, Fin.natAdd r v.2)) := by
    intro a b h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Fin.natAdd_injective _ _ h.2)
  have hs := MvPolynomial.support_mul _ _ hmm
  rw [Finset.mem_add] at hs
  obtain ⟨ma, hma, mb, hmb, rfl⟩ := hs
  rw [MvPolynomial.support_rename_of_injective hf, Finset.mem_image] at hma
  rw [MvPolynomial.support_rename_of_injective hg, Finset.mem_image] at hmb
  obtain ⟨ua, hua, rfl⟩ := hma
  obtain ⟨ub, hub, rfl⟩ := hmb
  refine ⟨ua, hua, ub, hub, fun x => ⟨fun c => ?_, fun c => ?_⟩⟩
  · have e1 := Finsupp.mapDomain_apply hf ua (x, c)
    have e2 : Finsupp.mapDomain (fun v : ℤ × Fin K => (v.1, Fin.natAdd r v.2)) ub (x, Fin.castAdd K c) = 0 := by
      apply Finsupp.mapDomain_notin_range
      rintro ⟨w, hw⟩; simp only [Prod.mk.injEq] at hw
      have := congrArg Fin.val hw.2; simp [Fin.natAdd] at this; omega
    rw [Finsupp.add_apply, e2]; simpa using e1
  · have e1 := Finsupp.mapDomain_apply hg ub (x, c)
    have e2 : Finsupp.mapDomain (fun v : ℤ × Fin r => (v.1, Fin.castAdd K v.2)) ua (x, Fin.natAdd r c) = 0 := by
      apply Finsupp.mapDomain_notin_range
      rintro ⟨w, hw⟩; simp only [Prod.mk.injEq] at hw
      have := congrArg Fin.val hw.2; simp [Fin.natAdd] at this; omega
    rw [Finsupp.add_apply, e2]; simpa using e1
