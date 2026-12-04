-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BasisBase.core_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T17:45:53.993266+00:00
-- url     : https://prove2.me/submissions/39cbfbe0-87b3-458a-aa6e-0d78e2bdc53d

import Mathlib
import Definitions.hex_37.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BasisB
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_27.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FilteredCohomologyRestrictionBijectiveStatement
import Definitions.hex_d6.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalarMultiplicationShiftsFiltrationStatement
import Definitions.hex_75.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedSplittingOverFieldStatement
import Definitions.hex_b9.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZKApply
import Definitions.hex_06.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothPullBasisFiltrationStatement
import Definitions.hex_71.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientFiltrationBijectiveOfCoverStatement
import Definitions.hex_54.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BasisBOfBcOn
import Theorems.hex_77.hex_e4.Thm_GlobalTheory_CompanionTheory_BasisBase_gr_decomp
import Theorems.hex_f9.hex_30.Thm_GlobalTheory_CompanionTheory_BasisBase_tens_dual
import Theorems.hex_43.hex_3b.Thm_GlobalTheory_CompanionTheory_BasisBase_tens_span
import Theorems.hex_3a.hex_e2.Thm_GlobalTheory_CompanionTheory_BasisBase_core_expand
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BasisBase
universe w w'
namespace GlobalTheory.CompanionTheory.BasisBase
theorem _root_.solution {K B : Type} [Field K] [CommRing B] [Algebra K B] {I : Ideal B} {γ : DividedPowers I} {m : ℕ}
    (S : GrSplit K γ m) {V : Type w'} [AddCommGroup V] [Module K V] {W : Type w'} {Y : Type w'} [AddCommGroup W] [Module B W]
    [AddCommGroup Y] {M : Fin m → Type w} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    (e : ∀ i, V →ₗ[K] M i) (μ : V → W) (qo : W →+ Y) {f : ∀ i, S.N i → M i → Y}
    (hT : Tens K f) (hf : ∀ i n x, f i n (e i x) = qo (S.ν i n • μ x)) {a : ℕ} (bs : Module.Basis (Fin a) K V)
    (he : ∀ i, Function.Bijective (e i)) (hq : Function.Bijective qo) (w : W) :
    ∃! g : Fin a → B, w = ∑ t, g t • μ (bs t) := by
  obtain ⟨G, hG⟩ := hT
  have uniq : ∀ g : Fin a → B, ∑ t, g t • μ (bs t) = 0 → g = 0 := by
    intro g hg0
    choose n hn using fun t => (gr_decomp γ m S).1 (g t)
    have h1 := core_expand S e μ qo G hG hf (⇑bs) (fun i t => n t i)
    have hsum : (∑ t, (∑ i, S.ν i (n t i)) • μ (bs t)) = 0 := by
      rw [← hg0]; exact Finset.sum_congr rfl fun t _ => by rw [← hn t]
    rw [hsum, map_zero] at h1
    have h2 : (fun i => ∑ t, n t i ⊗ₜ[K] e i (bs t)) = 0 := G.injective (by rw [← h1, map_zero])
    have h3 : ∀ i t', n t' i = 0 := by
      intro i t'
      have hz := congrFun h2 i
      have := tens_dual (e i) (bs.coord t') (fun x hx => by
        rw [(he i).1 (hx.trans (map_zero _).symm)]; simp) (fun t => n t i) (⇑bs) hz
      simpa [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply] using this
    funext t
    rw [hn t]
    simp [h3]
  have ex : ∃ g : Fin a → B, w = ∑ t, g t • μ (bs t) := by
    have hz : ∀ i, ∃ n : Fin a → S.N i, G.symm (qo w) i = ∑ t, n t ⊗ₜ[K] e i (bs t) :=
      fun i => tens_span (e i) (he i).2 bs _
    choose n hn using hz
    refine ⟨fun t => ∑ i, S.ν i (n i t), hq.1 ?_⟩
    rw [core_expand S e μ qo G hG hf (⇑bs) n]
    have : (fun i => ∑ t, n i t ⊗ₜ[K] e i (bs t)) = G.symm (qo w) := funext fun i => (hn i).symm
    rw [this, G.apply_symm_apply]
  obtain ⟨g, hg⟩ := ex
  refine ⟨g, hg, fun g' hg' => ?_⟩
  have := uniq (g' - g) (by
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, ← hg, ← hg', sub_self])
  exact sub_eq_zero.1 this
end GlobalTheory.CompanionTheory.BasisBase
