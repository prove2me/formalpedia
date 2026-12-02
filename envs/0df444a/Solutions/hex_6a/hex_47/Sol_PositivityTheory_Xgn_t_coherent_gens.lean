-- Prove2me | solution 1 for PositivityTheory.Xgn.t_coherent_gens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:04:12.101638+00:00
-- url     : https://prove2.me/submissions/f75f98ea-882e-4181-8605-ee9a430929a1

import Mathlib
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_bb.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwistedDualGensExist
import Definitions.hex_34.hex_01.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XCoherentGens
import Theorems.hex_9a.hex_3b.Thm_PositivityTheory_Xgn_A_coherent_gens_mem_spanOver
import Theorems.hex_b3.hex_9f.Thm_PositivityTheory_Xgn_A_coherent_gens_spanOver_le
import Theorems.hex_4f.hex_ad.Thm_PositivityTheory_Xgn_A_coherent_gens_spanOver_mono
import Theorems.hex_12.hex_d7.Thm_PositivityTheory_Xgn_A_coherent_gens_transition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg restrictChart fnField ck rootNum SameGeneric LatLE IsPull IsPullBC)
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (Ω : Type) [Field Ω] [Algebra O Ω] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (x : (Σ k, ι k) → Ω) (V : Type) [AddCommGroup V] [Module Ω V] (Γ : (∀ k, ι k) → AddSubgroup V), IsLatFamily O x Γ → (∀ c, mseg x c ≠ 0 → ∃ S : Finset V, Γ c = spanOver (chartRing O (mseg x) c) (S : Set V)) → ∃ a₁ : K → ℤ, ∀ a : K → ℤ, a₁ ≤ a → ∃ (M : ℕ) (v : Fin M → V), ∀ c, mseg x c ≠ 0 → Γ c = spanOver (chartRing O (mseg x) c) (Set.range fun j => (chartMon x c a)⁻¹ • v j) := by
  classical
  intro O _ _ _ Ω _ _ K _ _ ι _ x V _ _ Γ ⟨hst, hov⟩ hfg
  choose! S hS using hfg
  let I := Σ c : {c : ∀ k, ι k // mseg x c ≠ 0}, S c.1
  have hmem : ∀ i : I, (i.2 : V) ∈ Γ i.1.1 := fun i => by
    rw [hS _ i.1.2]
    exact A_coherent_gens.mem_spanOver _ i.2.2
  have hex : ∀ p : I × {c : ∀ k, ι k // mseg x c ≠ 0}, ∃ m : ℕ,
      (mseg x p.1.1.1 / mseg x p.2.1) ^ m • (p.1.2 : V) ∈ Γ p.2.1 :=
    fun p => hov _ _ p.1.1.2 p.2.2 _ (hmem p.1)
  choose m hm using hex
  refine ⟨fun _ => ((∑ p, m p : ℕ) : ℤ), fun a ha => ?_⟩
  let e := Fintype.equivFin I
  refine ⟨_, fun j => chartMon x (e.symm j).1.1 a • ((e.symm j).2 : V), fun t ht => ?_⟩
  apply le_antisymm
  · rw [hS t ht]
    refine A_coherent_gens.spanOver_mono _ fun w hw => ⟨e ⟨⟨t, ht⟩, ⟨w, hw⟩⟩, ?_⟩
    have hne : chartMon x t a ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ =>
      zpow_ne_zero _ ((Finset.prod_ne_zero_iff.1 ht) k (Finset.mem_univ _))
    dsimp only
    rw [e.symm_apply_apply, smul_smul, inv_mul_cancel₀ hne, one_smul]
  · refine A_coherent_gens.spanOver_le _ (hst t ht) ?_
    rintro _ ⟨j, rfl⟩
    obtain ⟨r, hr, heq⟩ := A_coherent_gens.transition (o := O) x (c := (e.symm j).1.1) ht a
      (m (e.symm j, ⟨t, ht⟩)) fun k => le_trans (by
        exact Nat.cast_le.2
          (Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))) (ha k)
    dsimp only
    rw [smul_smul, heq, mul_smul]
    exact hst t ht r hr _ (hm (e.symm j, ⟨t, ht⟩))
end PositivityTheory.Xgn
