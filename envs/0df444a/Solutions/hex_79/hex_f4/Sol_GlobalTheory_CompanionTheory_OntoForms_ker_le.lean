-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OntoForms.ker_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:45:37.453281+00:00
-- url     : https://prove2.me/submissions/b49ee060-858a-4a49-9843-6cf5b5c5cd13

import Mathlib
import Definitions.hex_e8.hex_c0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormLaws
import Definitions.hex_02.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OntoFormLaws

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison.Onto
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OntoForms
open exteriorPower
namespace GlobalTheory.CompanionTheory.OntoForms
theorem _root_.solution (K A B : Type*) [CommRing K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    [Algebra A B] [IsScalarTower K A B] (hs : Function.Surjective (algebraMap A B))
    (L : Submodule A Ω[A⁄K])
    (h1 : ∀ i, algebraMap A B i = 0 → KaehlerDifferential.D K A i ∈ L)
    (h2 : ∀ c, algebraMap A B c = 0 → ∀ w : Ω[A⁄K], c • w ∈ L) :
    LinearMap.ker (KaehlerDifferential.map K K A B) ≤ L := by
  classical
  rw [KaehlerDifferential.ker_map_of_surjective K A B hs]
  rintro _ ⟨c, hc, rfl⟩
  let σ := Function.surjInv hs
  have hσ : ∀ b, algebraMap A B (σ b) = b := Function.surjInv_eq hs
  have hd : ∀ b, algebraMap A B (Finsupp.mapDomain (algebraMap A B) c b) = 0 := by
    intro b
    have := DFunLike.congr_fun (LinearMap.mem_ker.mp hc) b
    simpa using this
  have e2 : Finsupp.linearCombination A (fun b => KaehlerDifferential.D K A (σ b))
      (Finsupp.mapDomain (algebraMap A B) c) ∈ L := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    exact Submodule.sum_mem _ fun b _ => h2 _ (hd b) _
  have e1 : Finsupp.linearCombination A (KaehlerDifferential.D K A) c -
      Finsupp.linearCombination A (fun b => KaehlerDifferential.D K A (σ b))
        (Finsupp.mapDomain (algebraMap A B) c) ∈ L := by
    rw [Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply,
      Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun x _ => ?_
    simp only [Function.comp_apply]
    rw [← smul_sub, ← map_sub]
    exact L.smul_mem _ (h1 _ (by simp [hσ]))
  simpa using L.add_mem e1 e2
end GlobalTheory.CompanionTheory.OntoForms
