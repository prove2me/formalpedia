-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.genericStratumStep_higherDirectImage
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:37:53.63434+00:00
-- url     : https://prove2.me/submissions/0ee70c4e-cbc4-4919-8a76-e5868b966a1f

import Mathlib
import Definitions.hex_99.hex_04.Def_WeilConjectures_TraceFormula_FinitenessNoethMain
import Definitions.hex_f4.hex_fb.Def_WeilConjectures_TraceFormula_FinitenessRadGenAssemblyHeavy5
import Theorems.hex_e7.hex_99.Thm_FiniteFields_Etale_isConstructibleTorsion_pullback
import Theorems.hex_e0.hex_d7.Thm_WeilConjectures_TraceFormula_Finiteness_awayLcc_of_constructible
import Theorems.hex_43.hex_54.Thm_WeilConjectures_TraceFormula_Finiteness_isIso_higherDirectImageBaseChange_closed

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.genericStratumStep_higherDirectImage`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine

set_option backward.isDefEq.respectTransparency.types false

variable (K : Type) [Field K] [PerfectField K] {A : Type} [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {F : SmallEtaleAbelianSheaf (P1 A)} (hF : IsConstructibleTorsion F)
  (n : ℕ) (hn : IsUnit (n : A)) (hnF : n • 𝟙 F = 0)

include K hF hn hnF in
set_option maxHeartbeats 1600000 in

/-- The generic stratum step for higher direct images of the projective line -/
theorem _root_.solution (q : ℕ) :
    GenericStratumStep ((higherDirectImage (P1.π A) q).obj F) := by
  intro Z hZ
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  obtain ⟨x, hx⟩ := hZ
  let Zs : Set (PrimeSpectrum A) := (Z : Set (Spec (.of A)))
  have hZs : IsClosed Zs := Z.isClosed
  let J := PrimeSpectrum.vanishingIdeal Zs
  have hZJ : ∀ y : PrimeSpectrum A, y ∈ Zs ↔ J ≤ y.asIdeal := by
    intro y
    have h := PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure Zs
    rw [hZs.closure_eq] at h
    rw [← h, PrimeSpectrum.mem_zeroLocus]
    rfl
  obtain ⟨𝔭, h𝔭, -⟩ := Ideal.exists_minimalPrimes_le ((hZJ x).mp hx)
  have : 𝔭.IsPrime := h𝔭.1.1
  obtain ⟨c, hc𝔭, hcq⟩ := exists_not_mem_of_minimalPrimes h𝔭

  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exfalso
      have h01 : (0 : A) = 1 := isUnit_zero_iff.mp (by simpa using hn)
      exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (zero_mem _) (by rw [h01]; exact isUnit_one))
    · exact h

  let B := A ⧸ 𝔭
  have : Algebra.FiniteType K B :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K 𝔭) (Ideal.Quotient.mkₐ_surjective K 𝔭)
  have hnB : IsUnit (n : B) := by simpa using hn.map (algebraMap A B)
  obtain ⟨b, hb, hB⟩ := awayLcc_of_constructible normalizationFiniteHyp radicialSmoothHyp K
    (isConstructibleTorsion_pullback (P1.bcMap A B) hF) n hnB (P1Vanish.nsmul_id_pullback _ hnF)
  have hFt := LambdaInj.isTorsionSheaf_of_nsmul_id hn0 hnF
  have := isIso_higherDirectImageBaseChange_closed K (A' := B) Ideal.Quotient.mk_surjective q F hFt
  obtain ⟨b0, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hc0 : Ideal.Quotient.mk 𝔭 c ≠ 0 := fun h ↦ hc𝔭 (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hd : Ideal.Quotient.mk 𝔭 (b0 * c) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb hc0
  have h1 : IsFiniteLocallyConstant ((smallEtalePullback (ιAway (Ideal.Quotient.mk 𝔭 b0))).obj
      ((smallEtalePullback (gA A B)).obj ((higherDirectImage (P1.π A) q).obj F))) :=
    (isFiniteLocallyConstant_iso ((smallEtalePullback (ιAway _)).mapIso
      (asIso (higherDirectImageBaseChange (P1.isPullback_bcMap A B) q F)).symm)).mp (hB q)
  have h2 : IsFiniteLocallyConstant ((smallEtalePullback (ιAway (Ideal.Quotient.mk 𝔭 (b0 * c)))).obj
      ((smallEtalePullback (gA A B)).obj ((higherDirectImage (P1.π A) q).obj F))) := by
    rw [map_mul]
    exact lcc_away_mul h1 _
  have : IsClosedImmersion (gA A B) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  refine ⟨_, ιAway (Ideal.Quotient.mk 𝔭 (b0 * c)) ≫ gA A B, inferInstance,
    (isFiniteLocallyConstant_iso ((smallEtalePullbackComp _ _).app _)).mpr h2, ?_, ?_, ?_⟩ <;>
    rw [range_ιAway_gA]
  · exact ⟨⟨𝔭, inferInstance⟩, le_rfl, fun h ↦ hd (Ideal.Quotient.eq_zero_iff_mem.mpr h)⟩
  · rintro y ⟨hy, -⟩
    exact (hZJ y).mpr (le_trans h𝔭.1.2 hy)
  · have e : (Z : Set (Spec (.of A))) \ {y : Spec (.of A) | 𝔭 ≤ y.asIdeal ∧ b0 * c ∉ y.asIdeal} =
        (Z : Set (Spec (.of A))) ∩ {y : Spec (.of A) | b0 * c ∈ y.asIdeal} := by
      ext y
      simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq, not_and, not_not]
      constructor
      · rintro ⟨hy, hy'⟩
        refine ⟨hy, ?_⟩
        by_cases hp : 𝔭 ≤ y.asIdeal
        · exact hy' hp
        · obtain ⟨𝔮, h𝔮, h𝔮y⟩ := Ideal.exists_minimalPrimes_le ((hZJ y).mp hy)
          have hne : 𝔮 ≠ 𝔭 := by
            rintro rfl
            exact hp h𝔮y
          exact Ideal.mul_mem_left _ _ (h𝔮y (hcq 𝔮 h𝔮 hne))
      · rintro ⟨hy, hd'⟩
        exact ⟨hy, fun _ ↦ hd'⟩
    have hcl : IsClosed {y : Spec (.of A) | b0 * c ∈ y.asIdeal} := by
      have h0 := PrimeSpectrum.isClosed_zeroLocus (R := A) {b0 * c}
      have heq : PrimeSpectrum.zeroLocus (R := A) {b0 * c} = {y | b0 * c ∈ y.asIdeal} := by
        ext y
        simp [PrimeSpectrum.mem_zeroLocus]
      rw [heq] at h0
      exact h0
    rw [e]
    exact Z.isClosed.inter hcl

end WeilConjectures.TraceFormula.Finiteness
end

end
