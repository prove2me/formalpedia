-- Prove2me | solution 1 for ExtendedRiemannHypothesis.statement_v2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T11:28:17.899394+00:00
-- url     : https://prove2.me/submissions/93c12cee-47a1-472e-98c8-1327b20ef219
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_04.hex_2f.Def_ExtendedRiemannHypothesis_Statement_v2
import Theorems.hex_5e.hex_79.Thm_OAI_NumberTheory_ERH_extended_riemann_hypothesis
import Theorems.hex_80.hex_87.Thm_NumberField_exists_differentiable_eq_sub_one_mul_dedekindZeta_and_apply_neg_two_mul_add_one_eq_zero
import Theorems.hex_91.hex_96.Thm_NumberField_dedekindZeta_ne_zero_of_one_lt_re
import Theorems.hex_4d.hex_2f.Thm_NumberField_hasProd_inv_one_sub_absNorm_cpow_neg_dedekindZeta
import Theorems.hex_40.hex_97.Thm_MasulloGRH_heckeLFunction_no_zero_re_ge_one
import Theorems.hex_27.hex_74.Thm_MasulloGRH_heckeLFunction_exists_meromorphic_continuation

set_option autoImplicit false

namespace BridgeErhStatementV2

open NumberField IsDedekindDomain Filter Topology

variable (F : Type) [Field F] [NumberField F]

/-- Every finite place has a uniformizer in the completion. -/
theorem exists_isUniformizerAt (v : HeightOneSpectrum (𝓞 F)) :
    ∃ x : (v.adicCompletion F)ˣ, MasulloGRH.IsUniformizerAt v x := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer F
  have hv : Valued.v (π : v.adicCompletion F) = WithZero.exp (-1 : ℤ) := by
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', hπ]
  have hπ0 : (π : v.adicCompletion F) ≠ 0 := by
    intro h
    rw [h, map_zero] at hv
    exact WithZero.zero_ne_coe hv
  exact ⟨Units.mk0 _ hπ0, hv⟩

/-- The trivial Hecke character takes the value `1` at every prime. -/
theorem primeValue_one (v : HeightOneSpectrum (𝓞 F)) :
    (1 : MasulloGRH.HeckeCharacter F).primeValue v = 1 := by
  have hloc : ∀ x, (1 : MasulloGRH.HeckeCharacter F).localComponent v x = 1 := by
    intro x
    simp [MasulloGRH.HeckeCharacter.localComponent]
  have hun : (1 : MasulloGRH.HeckeCharacter F).IsUnramifiedAt v := fun x _ => hloc x
  unfold MasulloGRH.HeckeCharacter.primeValue
  rw [dif_pos ⟨hun, exists_isUniformizerAt F v⟩]
  exact hloc _

/-- The Euler product of the trivial Hecke character is the Dedekind zeta function. -/
theorem heckeEulerProduct_one {s : ℂ} (hs : 1 < s.re) :
    MasulloGRH.heckeEulerProduct (1 : MasulloGRH.HeckeCharacter F) s =
      NumberField.dedekindZeta F s := by
  unfold MasulloGRH.heckeEulerProduct
  simp only [primeValue_one, one_mul]
  exact (NumberField.hasProd_inv_one_sub_absNorm_cpow_neg_dedekindZeta F s hs).tprod_eq

/-- The continuation `R s / (s - 1)` of the Dedekind zeta function has no zero on the line
`Re s = 1` away from `s = 1`. -/
theorem div_ne_zero_of_re_eq_one (R : ℂ → ℂ) (hR : Differentiable ℂ R)
    (hRz : ∀ s : ℂ, 1 < s.re → R s = (s - 1) * NumberField.dedekindZeta F s)
    {s : ℂ} (hs : s.re = 1) (hs1 : s ≠ 1) : R s / (s - 1) ≠ 0 := by
  set Z : ℂ → ℂ := fun z => R z / (z - 1) with hZdef
  set L := MasulloGRH.heckeLFunction (1 : MasulloGRH.HeckeCharacter F)
  have hex := MasulloGRH.heckeLFunction_exists_meromorphic_continuation F
    (1 : MasulloGRH.HeckeCharacter F)
  have hLdef : L = hex.choose := by
    simp only [L, MasulloGRH.heckeLFunction, dif_pos hex]
  have hLspec := hex.choose_spec
  rw [← hLdef] at hLspec
  -- `Z` is meromorphic on `ℂ`
  have hZmero : MeromorphicOn Z Set.univ := by
    intro z _
    have h1 : MeromorphicAt R z := (hR.analyticAt z).meromorphicAt
    have h2 : MeromorphicAt (fun w : ℂ => w - 1) z := (by fun_prop : AnalyticAt ℂ (fun w : ℂ => w - 1) z).meromorphicAt
    exact h1.div h2
  have hdiff : MeromorphicOn (L - Z) Set.univ :=
    hLspec.1.meromorphicOn.sub hZmero
  -- `L - Z` vanishes on `Re > 1`, so its order at `2` is `⊤`.
  have hEq : ∀ z : ℂ, 1 < z.re → L z = Z z := by
    intro z hz
    have hz1 : z - 1 ≠ 0 := by
      intro h; rw [sub_eq_zero] at h; rw [h] at hz; simp at hz
    rw [hLspec.2 z hz, heckeEulerProduct_one F hz, hZdef]
    simp only
    rw [hRz z hz, mul_div_cancel_left₀ _ hz1]
  have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have htop2 : meromorphicOrderAt (L - Z) 2 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) := hopen.mem_nhds (by norm_num)
    filter_upwards [nhdsWithin_le_nhds this] with z hz
    simp [hEq z hz]
  have htops : meromorphicOrderAt (L - Z) s = ⊤ := by
    by_contra h
    exact (hdiff.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ s) (Set.mem_univ 2) h) htop2
  have hev : L =ᶠ[𝓝[≠] s] Z := by
    filter_upwards [meromorphicOrderAt_eq_top_iff.1 htops] with z hz
    simpa [sub_eq_zero] using hz
  have hord : meromorphicOrderAt Z s ≤ 0 := by
    rw [← meromorphicOrderAt_congr hev]
    exact MasulloGRH.heckeLFunction_no_zero_re_ge_one F 1 s hs.ge
  have hZan : AnalyticAt ℂ Z s := by
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    exact (hR.analyticAt s).div (by fun_prop) hs1'
  intro hzero
  rw [hZan.meromorphicOrderAt_eq] at hord
  have h0 : analyticOrderAt Z s ≠ 0 := hZan.analyticOrderAt_ne_zero.mpr hzero
  cases h : analyticOrderAt Z s with
  | top => rw [h] at hord; simp at hord
  | coe n =>
    rw [h] at hord h0
    have : n ≠ 0 := by exact_mod_cast h0
    simp at hord
    omega

end BridgeErhStatementV2

open BridgeErhStatementV2 in
theorem solution : ExtendedRiemannHypothesis.Statement := by
  intro F _ _
  obtain ⟨R, hR, hR1, hRz, -⟩ :=
    NumberField.exists_differentiable_eq_sub_one_mul_dedekindZeta_and_apply_neg_two_mul_add_one_eq_zero F
  refine ⟨R, hR, hRz, ?_⟩
  intro s hs0 hzero
  rcases lt_trichotomy s.re 1 with hlt | heq | hgt
  · -- the critical strip: the Extended Riemann Hypothesis
    have hZ : OAI.NumberTheory.ERH.IsDedekindZeta F (fun z => R z / (z - 1)) := by
      refine ⟨?_, ?_⟩
      · intro z hz
        have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
        exact ((hR z).div (by fun_prop) hz1).differentiableWithinAt
      · intro z hz
        have hz1 : z - 1 ≠ 0 := by
          intro h; rw [sub_eq_zero] at h; rw [h] at hz; simp at hz
        simp only
        rw [hRz z hz, mul_div_cancel_left₀ _ hz1]
    exact OAI.NumberTheory.ERH.extended_riemann_hypothesis F _ hZ s hs0 hlt
      (by simp [hzero])
  · -- the line `Re s = 1`
    exfalso
    by_cases hs1 : s = 1
    · exact hR1 (hs1 ▸ hzero)
    · exact div_ne_zero_of_re_eq_one F R hR hRz heq hs1 (by simp [hzero])
  · -- the half-plane of absolute convergence
    exfalso
    have hs1 : s - 1 ≠ 0 := by
      intro h; rw [sub_eq_zero] at h; rw [h] at hgt; simp at hgt
    rw [hRz s hgt] at hzero
    exact (mul_ne_zero hs1 (NumberField.dedekindZeta_ne_zero_of_one_lt_re F hgt)) hzero
