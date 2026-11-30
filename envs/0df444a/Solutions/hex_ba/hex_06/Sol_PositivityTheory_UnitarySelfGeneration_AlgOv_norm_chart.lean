-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.AlgOv.norm_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T17:08:16.096226+00:00
-- url     : https://prove2.me/submissions/5df2dd67-f908-45b1-b91d-129da0a7f43c

import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_b3.hex_04.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_OAlgoverAlg
import Theorems.hex_b0.hex_bc.Thm_PositivityTheory_UnitarySelfGeneration_AlgOv_map_ev
import Theorems.hex_ff.hex_34.Thm_PositivityTheory_UnitarySelfGeneration_AlgOv_ev_ne_of_notMem
import Theorems.hex_3c.hex_23.Thm_PositivityTheory_UnitarySelfGeneration_AlgOv_coord_ne
import Theorems.hex_97.hex_d7.Thm_PositivityTheory_UnitarySelfGeneration_AlgOv_chart_rel
import Theorems.hex_5c.hex_58.Thm_PositivityTheory_UnitarySelfGeneration_AlgOv_homogenise
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_1c.hex_28.Thm_GlobalTheory_CompanionTheory_Ar_aeval_blockScale


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ)
open scoped TensorProduct
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.AlgOv
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable {I : Type} [Fintype I] (k₀ : K) (ix : I ≃ ι k₀)
namespace PositivityTheory.UnitarySelfGeneration.AlgOv
theorem _root_.solution {y : (Σ k, ι k) → Ω} {Ωf : Type} [Field Ωf] [Algebra Ωf Ω] [Algebra.IsAlgebraic Ωf Ω]
    (yf : I → Ωf) (hyf : ∀ i, y ⟨k₀, ix i⟩ = algebraMap Ωf Ω (yf i))
    (gen : Subfield.closure (Set.range fun ij : I × I => yf ij.1 / yf ij.2) = ⊤)
    {b : MRing ι} {d : K → ℕ} (hd : IsMultiHomog b d) (hb : b ∉ mCoordIdeal y) (c : ∀ k, ι k) :
    ∃ (n : ℕ) (s : MRing (fun _ : Unit => I)), s.IsHomogeneous n ∧
      ((∀ k, y ⟨k, c k⟩ ≠ 0) → aeval (y ∘ blk k₀ ix) s ≠ 0) ∧ (¬ (∀ k, y ⟨k, c k⟩ ≠ 0) → s = 1) ∧
      ∀ w ∈ mcPts (mCoordIdeal y), (∀ k, w ⟨k, c k⟩ ≠ 0) → aeval w b = 0 → aeval (w ∘ blk k₀ ix) s = 0 := by
  by_cases hc : ∀ k, y ⟨k, c k⟩ ≠ 0
  swap
  · exact ⟨0, 1, isHomogeneous_one _ _, fun h => (hc h).elim, fun _ => rfl,
      fun w hw hwc => (hc fun k => coord_ne hw (hwc k)).elim⟩
  obtain ⟨i₀, hi₀⟩ := ix.surjective (c k₀)
  have hf₀ : yf i₀ ≠ 0 := fun h => hc k₀ (by rw [← hi₀, hyf, h, map_zero])
  let a : MRing (fun _ : Unit => I) →+* Ωf := (aeval fun p : Σ _ : Unit, I => yf p.2 / yf i₀).toRingHom
  let A : MRing ι →+* Ω := (aeval fun p : Σ k, ι k => y p / y ⟨p.1, c p.1⟩).toRingHom
  have hAa : ∀ g, A (rename (blk k₀ ix) g) = algebraMap Ωf Ω (a g) := fun g => by
    refine (aeval_rename _ _ g).trans (Eq.trans ?_ (map_ev (algebraMap Ωf Ω) _ g).symm)
    congr 2
    funext p
    show y ⟨k₀, ix p.2⟩ / y ⟨k₀, c k₀⟩ = _
    rw [← hi₀, hyf, hyf, map_div₀]
  have fr : IsFractionRing a.range Ωf := by
    refine IsFractionRing.of_field _ _ fun z => ?_
    have hz : z ∈ Subfield.closure (a.range : Set Ωf) := by
      refine (Subfield.closure_le.2 ?_ : Subfield.closure _ ≤ _) (gen ▸ Subfield.mem_top z)
      rintro _ ⟨⟨i, j⟩, rfl⟩
      have e : yf i / yf j = a (X ⟨(), i⟩) / a (X ⟨(), j⟩) := by
        simp [a, div_div_div_cancel_right₀ hf₀]
      show yf i / yf j ∈ _
      rw [e]
      exact div_mem (Subfield.subset_closure ⟨_, rfl⟩) (Subfield.subset_closure ⟨_, rfl⟩)
    obtain ⟨u, hu, v, hv, rfl⟩ := Subfield.mem_closure_iff.1 hz
    rw [Subring.closure_eq] at hu hv
    exact ⟨⟨u, hu⟩, ⟨v, hv⟩, rfl⟩
  have alg : Algebra.IsAlgebraic a.range Ω := (IsFractionRing.comap_isAlgebraic_iff (K := Ωf)).2 inferInstance
  have ht : A b ≠ 0 := ev_ne_of_notMem hd hb (fun k => y ⟨k, c k⟩) hc
  obtain ⟨t, htm, ⟨_, r, rfl⟩, hr, e⟩ := (alg.isAlgebraic (A b)).exists_nonzero_eq_adjoin_mul
    (mem_nonZeroDivisors_of_ne_zero ht)
  have hr' : a r ≠ 0 := fun h => hr (Subtype.ext h)
  obtain ⟨G, rfl⟩ : ∃ G, A G = t := by
    clear e
    induction htm using Algebra.adjoin_induction with
    | mem x hx => exact ⟨b, hx.symm⟩
    | algebraMap s =>
      obtain ⟨_, g, rfl⟩ := s
      exact ⟨_, hAa g⟩
    | add x x' _ _ h h' =>
      obtain ⟨G, rfl⟩ := h
      obtain ⟨G', rfl⟩ := h'
      exact ⟨G + G', map_add _ _ _⟩
    | mul x x' _ _ h h' =>
      obtain ⟨G, rfl⟩ := h
      obtain ⟨G', rfl⟩ := h'
      exact ⟨G * G', map_mul _ _ _⟩
  have rel : A (b * G - rename (blk k₀ ix) r) = 0 := by
    rw [map_sub, map_mul, e, hAa]
    exact sub_self _
  obtain ⟨n, s, hs, hev⟩ := homogenise i₀ r
  refine ⟨n, s, hs, fun _ => ?_, fun h => (h hc).elim, fun w hw hwc hwb => ?_⟩
  · have h0 : (y ∘ blk k₀ ix) ⟨(), i₀⟩ ≠ 0 := by
      show y ⟨k₀, ix i₀⟩ ≠ 0
      rw [hi₀]; exact hc k₀
    rw [hev Ω _ h0]
    refine mul_ne_zero (pow_ne_zero _ h0) fun h => hr' ((algebraMap Ωf Ω).injective ?_)
    rw [← hAa, map_zero, ← h]
    refine (aeval_rename _ _ r).trans ?_
    congr 2
    funext p
    show y _ / y ⟨k₀, c k₀⟩ = y _ / y ⟨k₀, ix i₀⟩
    rw [hi₀]
  · have h0 : (w ∘ blk k₀ ix) ⟨(), i₀⟩ ≠ 0 := by
      show w ⟨k₀, ix i₀⟩ ≠ 0
      rw [hi₀]; exact hwc k₀
    have h1 := chart_rel hw c hwc _ rel
    have h2 : aeval (fun p : Σ k, ι k => w p / w ⟨p.1, c p.1⟩) b = 0 := by
      simp only [div_eq_inv_mul]
      rw [aeval_blockScale hd (fun k => (w ⟨k, c k⟩)⁻¹) w, hwb, mul_zero]
    rw [map_sub, map_mul, h2, zero_mul, zero_sub, neg_eq_zero, aeval_rename] at h1
    rw [hev ℂ _ h0]
    refine mul_eq_zero_of_right _ (Eq.trans ?_ h1)
    congr 2
    funext p
    show w _ / w ⟨k₀, ix i₀⟩ = w _ / w ⟨k₀, c k₀⟩
    rw [hi₀]
end PositivityTheory.UnitarySelfGeneration.AlgOv
