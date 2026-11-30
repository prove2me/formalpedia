-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.FlagPairExt.exists_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:25:24.38888+00:00
-- url     : https://prove2.me/submissions/69a60fd0-7d4d-4e19-afb6-b93204744390

import Mathlib
import Definitions.hex_2e.hex_4d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPreFamilyOfLatticeFamilyTwo
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_48.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Cartier
import Definitions.hex_f4.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinGradedFrameIff
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_5a.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocFreeMapMkQIff
import Definitions.hex_37.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModelDescentValuationFibre
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FlagPairExt
noncomputable section
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {K : Type} [Fintype K] {J : K → Type}
  {N : ℕ} {E : Type} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.Num.FlagPairExt
theorem _root_.solution (y : (Σ k, J k) → Ω) (B : ChartBundle o (segreVec y) N E)
    (w : Module.Basis (Fin N) Ω E) (b : Fin N → K → ℤ) (h : IsFlagFrame y B w b) (c : ∀ k, J k)
    (hc : segreVec y c ≠ 0) :
    ∃ u : Fin N → E, (∀ i, u i ∈ B.lat c) ∧ (∀ i j, i < j → w.repr (u i) j = 0) ∧
      (∀ i, w.repr (u i) i = ∏ k, y ⟨k, c k⟩ ^ b i k) ∧
      ∀ v ∈ B.lat c, ∃ a : Fin N → Ω, (∀ j, a j ∈ chartRing o (segreVec y) c) ∧
        v = ∑ j, a j • u j := by
  classical
  have hm : ∀ i, ∃ v ∈ B.lat c, (∀ j, i < j → w.repr v j = 0) ∧
      w.repr v i = ∏ k, y ⟨k, c k⟩ ^ b i k := by
    intro i
    have hmem : (∏ k, y ⟨k, c k⟩ ^ b i k) ∈
        GroundTheory.Heights₂.Heights.NumbersDVR.degLat o y (b i) c :=
      ⟨1, Subalgebra.one_mem _, (one_mul _).symm⟩
    rw [← h.graded c hc i] at hmem
    exact hmem
  choose u hu hup hdiag using hm
  refine ⟨u, hu, hup, hdiag, ?_⟩
  have key : ∀ n : ℕ, ∀ v ∈ B.lat c, (∀ j : Fin N, n ≤ (j : ℕ) → w.repr v j = 0) →
      ∃ a : Fin N → Ω, (∀ j, a j ∈ chartRing o (segreVec y) c) ∧ v = ∑ j, a j • u j := by
    intro n
    induction n with
    | zero =>
      intro v _ h0
      refine ⟨0, fun _ => Subalgebra.zero_mem _, ?_⟩
      have hv0 : v = 0 := w.repr.injective (by
        ext j
        simpa using h0 j (Nat.zero_le _))
      simp [hv0]
    | succ n ih =>
      intro v hv h0
      by_cases hn : n < N
      · let i : Fin N := ⟨n, hn⟩
        have hs : w.repr v i ∈ GroundTheory.Heights₂.Heights.NumbersDVR.degLat o y (b i) c := by
          rw [← h.graded c hc i]
          exact ⟨v, hv, fun j hj => h0 j hj, rfl⟩
        obtain ⟨t, ht, hts⟩ := hs
        have hv' : v - t • u i ∈ B.lat c := sub_mem hv (B.stable c t ht _ (hu i))
        have hz : ∀ j : Fin N, n ≤ (j : ℕ) → w.repr (v - t • u i) j = 0 := by
          intro j hj
          rcases eq_or_lt_of_le hj with e | e
          · have hji : j = i := Fin.ext e.symm
            subst hji
            simp [hts, hdiag]
          · have hij : i < j := e
            simp [h0 j e, hup i j hij]
        obtain ⟨a, ha, hav⟩ := ih _ hv' hz
        refine ⟨a + Pi.single i t, fun j => ?_, ?_⟩
        · by_cases hji : j = i
          · rw [hji]
            simpa using Subalgebra.add_mem _ (ha i) ht
          · simpa [Pi.single_apply, hji] using ha j
        · have e1 : v = (v - t • u i) + t • u i := by abel
          rw [e1, hav]
          simp [add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul]
      · exact ih v hv fun j hj => absurd j.2 (by omega)
  exact fun v hv => key N v hv fun j hj => absurd j.2 (not_lt.2 hj)
end GlobalTheory.CompanionTheory.Ar.Num.FlagPairExt
