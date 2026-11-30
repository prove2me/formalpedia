-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.DimF.dim_quot_add_height
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T05:26:56.768287+00:00
-- url     : https://prove2.me/submissions/a6fbd3b7-21ee-4e4d-bdcc-7ca0e5c75d4b

import Mathlib
import Definitions.hex_bb.hex_53.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSuppAA
import Theorems.hex_30.hex_56.Thm_ReciprocityTheory_ChartRestriction_G_Geo_DimF_isPrime_map_mk
import Theorems.hex_9e.hex_ff.Thm_ReciprocityTheory_ChartRestriction_G_Geo_DimF_height_add_height_map_le
import Theorems.hex_ab.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_Geo_DimF_height_map_le_height_map
import Theorems.hex_45.hex_c0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_DimF_le_natSub_of_add_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.DimF
variable {A : Type*} [CommRing A]
namespace ReciprocityTheory.ChartRestriction.G.Geo.DimF
theorem _root_.solution [IsNoetherianRing A] [IsJacobsonRing A] [FiniteRingKrullDim A]
    (hA : ∀ M N : Ideal A, M.IsMaximal → N.IsMaximal → M.height = N.height) (q : Ideal A)
    [q.IsPrime] : ringKrullDim (A ⧸ q) + (q.height : WithBot ℕ∞) = ringKrullDim A := by
  obtain ⟨M₀, hM₀, hqM₀⟩ := Ideal.exists_le_maximal q Ideal.IsPrime.ne_top'
  set N := M₀.height with hN
  have hNtop : N ≠ ⊤ := Ideal.height_ne_top_of_isPrime
  have hqtop : q.height ≠ ⊤ := Ideal.height_ne_top_of_isPrime
  set n := N.toNat
  set k := q.height.toNat
  have hn : N = n := (ENat.natCast_toNat hNtop).symm
  have hk : q.height = k := (ENat.natCast_toNat hqtop).symm
  have hmax : ∀ M : Ideal A, M.IsMaximal → M.height = n := fun M hM => hn ▸ hA M M₀ hM hM₀

  have hdimA : ringKrullDim A = n := by
    refine le_antisymm ((ringKrullDim_le_iff_isMaximal_height_le _).mpr fun M hM => ?_) ?_
    · rw [hmax M hM]; rfl
    · have := Ideal.height_le_ringKrullDim_of_ne_top (I := M₀) Ideal.IsPrime.ne_top'
      rwa [hmax M₀ hM₀] at this

  have hup : ringKrullDim (A ⧸ q) ≤ ((n - k : ℕ) : WithBot ℕ∞) := by
    refine (ringKrullDim_le_iff_isMaximal_height_le _).mpr fun Mb hMb => ?_
    set M := Mb.comap (Ideal.Quotient.mk q)
    have hM : M.IsMaximal := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
    have hqM : q ≤ M := fun x hx => by
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact Ideal.zero_mem _
    have hMb' : Mb = M.map (Ideal.Quotient.mk q) :=
      (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective Mb).symm
    have h1 := height_add_height_map_le (q := q) (M := M) hqM
    rw [← hMb', hmax M hM, hk] at h1
    have h2 := le_natSub_of_add_le h1
    have h3 : ((Mb.height : ℕ∞) : WithBot ℕ∞) ≤ (((n - k : ℕ) : ℕ∞) : WithBot ℕ∞) :=
      WithBot.coe_le_coe.mpr h2
    exact h3.trans_eq (by norm_cast)

  have hlow : ((n - k : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ q) := by
    obtain ⟨s, hs, hcard⟩ := Ideal.exists_finset_card_eq_height_of_isNoetherianRing q
    set I := Ideal.span (s : Set A)
    have hIq : I ≤ q := hs.1.2
    have hfin : I.minimalPrimes.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing A I
    classical
    set T := hfin.toFinset.erase q
    have hT : ¬ T.inf id ≤ q := by
      rw [Ideal.IsPrime.inf_le' inferInstance]
      rintro ⟨P, hPT, hPq⟩
      have hP : P ∈ I.minimalPrimes := hfin.mem_toFinset.mp (Finset.mem_of_mem_erase hPT)
      have : q ≤ P := hs.2 hP.1 hPq
      exact Finset.ne_of_mem_erase hPT (le_antisymm hPq this)
    obtain ⟨g, hgT, hgq⟩ := SetLike.not_le_iff_exists.mp hT
    have hjac : q.jacobson = q := IsJacobsonRing.out' q (Ideal.IsPrime.isRadical inferInstance)
    rw [← hjac, Ideal.jacobson, Submodule.mem_sInf] at hgq
    push Not at hgq
    obtain ⟨M, ⟨hqM, hM⟩, hgM⟩ := hgq
    have hH : ∀ P : Ideal A, P.IsPrime → I ≤ P → P ≤ M → q ≤ P := by
      intro P hP hIP hPM
      obtain ⟨P', hP', hP'P⟩ := Ideal.exists_minimalPrimes_le hIP
      by_cases e : P' = q
      · exact e ▸ hP'P
      · have hP'T : P' ∈ T := Finset.mem_erase.mpr ⟨e, hfin.mem_toFinset.mpr hP'⟩
        exact absurd (hP'P.trans hPM (Finset.inf_le (f := id) hP'T hgT)) hgM
    have hsM : (s : Set A) ⊆ M := fun x hx => hqM (hIq (Ideal.subset_span hx))
    have hkr := Ideal.height_le_height_add_encard_of_subset (s : Set A) hsM
    rw [Set.encard_coe_eq_coe_finsetCard, hmax M hM, hcard, hk] at hkr
    have hq1 := height_map_le_height_map (I := I) (q := q) (M := M) hIq hqM hH
    have h2 : (n : ℕ∞) ≤ (Ideal.map (Ideal.Quotient.mk q) M).height + k :=
      hkr.trans (add_le_add hq1 le_rfl)
    have h3 : ((n - k : ℕ) : ℕ∞) ≤ (Ideal.map (Ideal.Quotient.mk q) M).height := by
      induction h : (Ideal.map (Ideal.Quotient.mk q) M).height using ENat.recTopCoe with
      | top => exact le_top
      | coe y =>
        rw [h] at h2
        have : n ≤ y + k := by exact_mod_cast h2
        exact_mod_cast (by omega : n - k ≤ y)
    have : (Ideal.map (Ideal.Quotient.mk q) M).IsPrime := isPrime_map_mk hqM
    calc ((n - k : ℕ) : WithBot ℕ∞) ≤ ((Ideal.map (Ideal.Quotient.mk q) M).height : WithBot ℕ∞) := by
          rw [← WithBot.coe_natCast]; exact WithBot.coe_le_coe.mpr h3
      _ ≤ _ := Ideal.height_le_ringKrullDim_of_ne_top Ideal.IsPrime.ne_top'
  have hkn : k ≤ n := by
    have := height_add_height_map_le (q := q) (M := M₀) hqM₀
    rw [hmax M₀ hM₀, hk] at this
    have h' : (k : ℕ∞) ≤ n := le_trans le_self_add this
    exact_mod_cast h'
  rw [le_antisymm hup hlow, hdimA, hk]
  rw [WithBot.coe_natCast, ← Nat.cast_add, Nat.sub_add_cancel hkn]
end ReciprocityTheory.ChartRestriction.G.Geo.DimF
