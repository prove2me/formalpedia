-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EtaleLift.nonempty_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:50:02.462195+00:00
-- url     : https://prove2.me/submissions/8de53f2f-e0f6-4c23-92ab-7d2989f37590

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_64.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEtaleLiftOfSurjective
import Theorems.hex_18.hex_2e.Thm_GlobalTheory_CompanionTheory_EtaleLift_exists_lift_hom
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EtaleLift
open TensorProduct
namespace GlobalTheory.CompanionTheory.EtaleLift
theorem _root_.solution {O R Λ : Type} [CommRing O] [CommRing R] [CommRing Λ] (a : O →+* R) {d : ℕ}
    (T : Fin d → R) (I : Ideal Λ) (κ : O →+* Λ ⧸ I)
    (het : (MvPolynomial.eval₂Hom a T).Etale) : Nonempty (CrystallineSemistableComparison.B.Lift a T Λ I κ) := by
  let μ : MvPolynomial (Fin d) O →+* MvPolynomial (Fin d) (Λ ⧸ I) := MvPolynomial.map κ
  let π : MvPolynomial (Fin d) Λ →+* MvPolynomial (Fin d) (Λ ⧸ I) :=
    MvPolynomial.map (Ideal.Quotient.mk I)
  have hs : Function.Surjective π := MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨D, _, q, hq, hL⟩ := exists_lift_hom (MvPolynomial.eval₂Hom a T) μ π hs het
  let i : Λ →+* D := q.comp MvPolynomial.C
  let t : Fin d → D := fun k => q (MvPolynomial.X k)
  have hqe : MvPolynomial.eval₂Hom i t = q := by
    apply MvPolynomial.ringHom_ext <;> simp [i, t]
  have hker : I.map i = (RingHom.ker π).map q := by
    have h0 : RingHom.ker π = I.map (MvPolynomial.C : Λ →+* MvPolynomial (Fin d) Λ) := by
      ext f
      rw [RingHom.mem_ker, MvPolynomial.mem_map_C_iff]
      constructor
      · intro hf m
        have := congrArg (MvPolynomial.coeff m) hf
        rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at this
        exact Ideal.Quotient.eq_zero_iff_mem.mp this
      · intro hf
        ext m
        rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (hf m)
    rw [h0, Ideal.map_map]
  obtain ⟨jb, j, h1, h2, h3⟩ := hL (I.map i) hker
  have hjbC : ∀ x, jb (MvPolynomial.C (Ideal.Quotient.mk I x)) = Ideal.Quotient.mk _ (i x) := by
    intro x
    have := h1 (MvPolynomial.C x)
    rwa [show π (MvPolynomial.C x) = MvPolynomial.C (Ideal.Quotient.mk I x) by simp [π]] at this
  have hjbX : ∀ k, jb (MvPolynomial.X k) = Ideal.Quotient.mk _ (t k) := by
    intro k
    have := h1 (MvPolynomial.X k)
    rwa [show π (MvPolynomial.X k) = MvPolynomial.X k by simp [π]] at this
  have hj' : ∀ o x, Ideal.Quotient.mk I x = κ o → j (a o) = Ideal.Quotient.mk _ (i x) := by
    intro o x hx
    have e1 : MvPolynomial.eval₂Hom a T (MvPolynomial.C o) = a o := by simp
    have e2 : μ (MvPolynomial.C o) = MvPolynomial.C (Ideal.Quotient.mk I x) := by simp [μ, hx]
    have := DFunLike.congr_fun h2 (MvPolynomial.C o)
    rw [RingHom.comp_apply, RingHom.comp_apply, e1, e2, hjbC] at this
    exact this
  have hT' : ∀ k, j (T k) = Ideal.Quotient.mk _ (t k) := by
    intro k
    have e1 : MvPolynomial.eval₂Hom a T (MvPolynomial.X k) = T k := by simp
    have e2 : μ (MvPolynomial.X k) = MvPolynomial.X k := by simp [μ]
    have := DFunLike.congr_fun h2 (MvPolynomial.X k)
    rw [RingHom.comp_apply, RingHom.comp_apply, e1, e2, hjbX] at this
    exact this
  refine ⟨{ D := D, i := i, t := t, et := by rw [hqe]; exact hq, j := j, hj := hj', hT := hT',
            univ := ?_ }⟩
  intro B _ h g hI hg
  let hb : Λ ⧸ I →+* B := Ideal.Quotient.lift I h hI
  let u : MvPolynomial (Fin d) (Λ ⧸ I) →+* B := MvPolynomial.eval₂Hom hb fun k => g (T k)
  have huC : ∀ x, u (MvPolynomial.C (Ideal.Quotient.mk I x)) = h x := by
    intro x
    simp [u, hb]
  have huX : ∀ k, u (MvPolynomial.X k) = g (T k) := by
    intro k
    simp [u]
  have hc : g.comp (MvPolynomial.eval₂Hom a T) = u.comp μ := by
    apply MvPolynomial.ringHom_ext
    · intro o
      obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (κ o)
      have e2 : μ (MvPolynomial.C o) = MvPolynomial.C (Ideal.Quotient.mk I x) := by simp [μ, hx]
      rw [RingHom.comp_apply, RingHom.comp_apply, e2, huC, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_C]
      exact hg o x hx
    · intro k
      have e2 : μ (MvPolynomial.X k) = MvPolynomial.X k := by simp [μ]
      rw [RingHom.comp_apply, RingHom.comp_apply, e2, huX, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_X]
  obtain ⟨w, ⟨hw1, hw2⟩, hw⟩ := h3 B u g hc
  have hwi : ∀ x, w (Ideal.Quotient.mk _ (i x)) = h x := by
    intro x
    rw [← hjbC, ← huC, ← hw1]
    rfl
  refine ⟨w.comp (Ideal.Quotient.mk _), ⟨RingHom.ext hwi, ?_⟩, ?_⟩
  · intro r z hz
    change w (Ideal.Quotient.mk _ z) = g r
    rw [hz]
    exact DFunLike.congr_fun hw2 r
  · rintro f' ⟨hf1, hf2⟩
    have hk : ∀ y ∈ I.map i, f' y = 0 := by
      have hle : I.map i ≤ RingHom.ker f' := Ideal.map_le_iff_le_comap.mpr fun x hx => by
        rw [Ideal.mem_comap, RingHom.mem_ker]
        exact (DFunLike.congr_fun hf1 x).trans (hI x hx)
      exact fun y hy => hle hy
    let w' : D ⧸ I.map i →+* B := Ideal.Quotient.lift _ f' hk
    have hw' : ∀ z, w' (Ideal.Quotient.mk _ z) = f' z := fun z => rfl
    have hww : w' = w := by
      refine hw w' ⟨?_, ?_⟩
      · apply MvPolynomial.ringHom_ext
        · intro c
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective c
          rw [RingHom.comp_apply, hjbC, hw', huC]
          exact DFunLike.congr_fun hf1 x
        · intro k
          rw [RingHom.comp_apply, hjbX, hw', huX]
          exact hf2 (T k) (t k) (hT' k).symm
      · refine RingHom.ext fun r => ?_
        obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (j r)
        rw [RingHom.comp_apply, ← hz, hw']
        exact hf2 r z hz
    rw [← hww]
    exact RingHom.ext fun z => rfl
end GlobalTheory.CompanionTheory.EtaleLift
