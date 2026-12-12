-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Claimed50.P04.complement_spindler_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T10:46:45.802964+00:00
-- url     : https://prove2.me/submissions/ff27069c-0abf-4846-91ee-c143fbfec7f3

import Mathlib.Algebra.Lie.Derivation.Killing
import Definitions.hex_be.hex_ad.Def_QAlgorithms_Papers_Independent_Claimed50_P04

noncomputable section

open Set Filter LieAlgebra LieModule
open QAlgorithms.Papers.Independent.Claimed50.P04
open QAlgorithms.Papers.Independent.Frontier30.P26
  (LieAdmissible CompactCartan CompactlyEmbedded bracketSpan recession innerWord)
open QAlgorithms.Papers.Independent.Dependency50.P12.Coordinates (expAd adMap)

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] QAlgorithms.Papers.Independent.Claimed50.P04.lieNormedGroup
attribute [local instance] QAlgorithms.Papers.Independent.Claimed50.P04.lieNormedSpace

namespace SpindlerCoordinates

variable {G : Type*} [LieRing G] [LieAlgebra ℝ G] [FiniteDimensional ℝ G]

private theorem expAd_quadratic (y c : G) (h : ⁅y, ⁅y, ⁅y, c⁆⁆⁆ = 0) (s : ℝ) :
    expAd (s • y) c = c + s • ⁅y, c⁆ + (s ^ 2 / 2) • ⁅y, ⁅y, c⁆⁆ := by
  unfold expAd
  have h3 : ∀ m : ℕ, (adMap (s • y) ^ (m + 3)) c = 0 := by
    intro m
    rw [pow_add, Module.End.mul_apply]
    have : (adMap (s • y) ^ 3) c = 0 := by
      simp [pow_succ, adMap, h]
    rw [this, map_zero]
  rw [tsum_eq_sum (s := Finset.range 3)]
  · simp [Finset.sum_range_succ, adMap, pow_succ, smul_smul, Nat.factorial]
    module
  · intro k hk
    simp only [Finset.mem_range, not_lt] at hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
    rw [h3, smul_zero]


private theorem bracket_center_right {z : G} (hz : z ∈ center ℝ G) (x : G) :
    ⁅x, z⁆ = 0 := (mem_maxTrivSubmodule ℝ G G z).1 hz x

private theorem bracket_center_left {z : G} (hz : z ∈ center ℝ G) (x : G) :
    ⁅z, x⁆ = 0 := by rw [← lie_skew, bracket_center_right hz, neg_zero]

private theorem recession_of_ray {C : Set G} (hcl : IsClosed C) (hcv : Convex ℝ C)
    {c d : G} (hray : ∀ s : ℝ, 0 ≤ s → c + s • d ∈ C) : d ∈ recession C := by
  intro y hy
  have hcont : Continuous (fun t : ℝ => (1 - t) • y + t • c + d) := by fun_prop
  have ht := (hcont.continuousAt (x := 0)).continuousWithinAt (s := Set.Ioi 0)
  change Tendsto _ (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds ((1 - 0 : ℝ) • y + (0 : ℝ) • c + d)) at ht
  simp only [sub_zero, one_smul, zero_smul, add_zero] at ht
  refine hcl.mem_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  have h := hcv hy (hray t⁻¹ (inv_nonneg.2 ht.1.le))
    (by linarith [ht.2] : 0 ≤ 1 - t) ht.1.le (by ring)
  rwa [smul_add, smul_smul, mul_inv_cancel₀ ht.1.ne', one_smul, ← add_assoc] at h

/-- If a square of the adjoint action vanishes on one point of a pointed invariant set,
its exponential orbit is a line and the adjoint action already vanishes there. -/
private theorem lie_eq_zero_of_square_zero_on {C : Set G} (hcl : IsClosed C)
    (hcv : Convex ℝ C) (hpt : QAlgorithms.Papers.Independent.Frontier30.P26.Pointed C)
    (hinv : QAlgorithms.Papers.Independent.Frontier30.P26.Invariant C)
    {x c : G} (hc : c ∈ C) (h : ⁅x, ⁅x, c⁆⁆ = 0) : ⁅x, c⁆ = 0 := by
  have hray (s : ℝ) : c + s • ⁅x, c⁆ ∈ C := by
    have hm : expAd (s • x) c ∈ C := by
      rw [← hinv (s • x)]
      exact ⟨c, hc, rfl⟩
    simpa [expAd_quadratic x c (by rw [h, lie_zero]), h] using hm
  exact hpt _ (recession_of_ray hcl hcv (fun s _ => hray s))
    (recession_of_ray hcl hcv (c := c) (d := -⁅x, c⁆) (fun s _ => by
      rw [smul_neg, ← neg_smul]; exact hray (-s)))

private theorem central_of_square_zero (ha : LieAdmissible (G := G)) {x : G}
    (hx : ∀ y : G, ⁅x, ⁅x, y⁆⁆ = 0) : x ∈ center ℝ G := by
  obtain ⟨C, hcl, hcv, hpt, hinv, hspan⟩ := ha
  have hle : Submodule.span ℝ C ≤ LinearMap.ker (ad ℝ G x) :=
    Submodule.span_le.mpr (fun c hc => lie_eq_zero_of_square_zero_on hcl hcv hpt hinv hc (hx c))
  rw [hspan] at hle
  apply (mem_maxTrivSubmodule ℝ G G x).2
  intro y
  have hy : ⁅x, y⁆ = 0 := hle (Submodule.mem_top (R := ℝ) (x := y))
  rw [← lie_skew, hy, neg_zero]

private theorem abelian_ideal_central (ha : LieAdmissible (G := G)) (I : LieIdeal ℝ G)
    (h : ⁅I, I⁆ = ⊥) : I ≤ center ℝ G := by
  intro x hx
  apply central_of_square_zero ha
  intro y
  apply (LieSubmodule.lie_eq_bot_iff I I).mp h x hx
  rw [← lie_skew]
  exact I.neg_mem (I.lie_mem hx)

private theorem nilpotent_ideal_brackets_central (ha : LieAdmissible (G := G))
    (U : LieIdeal ℝ G) (hu : LieRing.IsNilpotent U) : ⁅U, U⁆ ≤ center ℝ G := by
  let J (n : ℕ) : LieIdeal ℝ G := (U.lcs U n).map (LieSubmodule.incl U)
  have hzero : J 0 = U := by
    simp [J, LieModuleHom.map_top]
  have hsucc (n : ℕ) : J (n + 1) = ⁅U, J n⁆ := by
    simp [J, LieSubmodule.map_bracket_eq]
  have hle (n : ℕ) : J (n + 1) ≤ J n := by
    rw [hsucc]; exact LieSubmodule.lie_le_right _ _
  have hant : Antitone J := antitone_nat_of_succ_le hle
  obtain ⟨m, hm⟩ := (LieModule.isNilpotent_iff ℝ U U).mp hu
  have hjm : J m = ⊥ := by
    have h : U.lcs U m = ⊥ := by
      apply LieSubmodule.toSubmodule_injective
      rw [LieIdeal.coe_lcs_eq, hm]
      rfl
    simp [J, h, LieSubmodule.map_bot]
  have hbr (k : ℕ) : ⁅J 1, J k⁆ ≤ J (k + 2) := by
    apply (LieSubmodule.lie_le_iff _ _ _).mpr
    intro a ha' z hz
    have hsub : (J 1).toSubmodule ≤ LinearMap.ker ((J (k + 2)).toSubmodule.mkQ.comp (ad ℝ G z)) := by
      rw [show J 1 = ⁅U, U⁆ by simpa [hzero] using hsucc 0,
        LieSubmodule.lieIdeal_oper_eq_linear_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨u, v, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, ad_apply,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      rw [leibniz_lie, hsucc (k + 1)]
      have hmem (w : U) : ⁅(w : G), z⁆ ∈ J (k + 1) := hsucc k ▸
        LieSubmodule.lie_mem_lie (I := U) w.property hz
      refine (⁅U, J (k + 1)⁆ : LieIdeal ℝ G).add_mem ?_ (LieSubmodule.lie_mem_lie u.property (by rw [← lie_skew]; exact (J (k + 1)).neg_mem (hmem v)))
      rw [← lie_skew, ← lie_skew z (u : G), lie_neg, neg_neg]
      exact LieSubmodule.lie_mem_lie v.property (hmem u)
    have hh := hsub ha'
    rw [LinearMap.mem_ker, LinearMap.comp_apply, ad_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hh
    rw [← lie_skew]
    exact (J (k + 2)).neg_mem hh
  have hdown (k : ℕ) (hk : J (k + 3) = ⊥) : J (k + 2) = ⊥ := by
    have hi : ⁅J (k + 1), J (k + 1)⁆ = ⊥ := by
      rw [eq_bot_iff, ← hk]
      exact (LieSubmodule.mono_lie (hant (by omega : 1 ≤ k + 1)) le_rfl).trans (hbr (k + 1))
    have hc := abelian_ideal_central ha _ hi
    rw [hsucc, LieSubmodule.lie_eq_bot_iff]
    exact fun x _ y hy => bracket_center_right (hc hy) x
  have h2 : J 2 = ⊥ := by
    have h : ∀ n, J (n + 2) = ⊥ → J 2 = ⊥ := by
      intro n
      induction n with
      | zero => exact id
      | succ n ih => exact fun h => ih (hdown n h)
    exact h m (eq_bot_iff.mpr (hjm ▸ hant (Nat.le_add_right m 2)))
  apply abelian_ideal_central ha
  have hJ1 : J 1 = ⁅U, U⁆ := by simpa [hzero] using hsucc 0
  rw [← hJ1, eq_bot_iff, ← h2, hsucc 1]
  exact LieSubmodule.mono_lie (hzero ▸ hle 0) le_rfl

/-- The generalized zero space of a bounded one-parameter group is its fixed space. -/
private theorem lie_eq_zero_of_bounded_pow {A : Type*} [LieRing A] [LieAlgebra ℝ A]
    [FiniteDimensional ℝ A] (T : LieSubalgebra ℝ A) (hT : CompactlyEmbedded (T : Set A))
    (t : T) {x : A} (n : ℕ) (hx : (ad ℝ A (t : A) ^ n) x = 0) : ⁅(t : A), x⁆ = 0 := by
  let a : A →L[ℝ] A := LinearMap.toContinuousLinearMap (ad ℝ A (t : A))
  have hp (k : ℕ) (y : A) : (a ^ k) y = (ad ℝ A (t : A) ^ k) y := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, Module.End.mul_apply, ih]; rfl
  obtain ⟨B, hB⟩ := hT.isBounded.exists_norm_le
  have hbound (s : ℝ) : ‖NormedSpace.exp (s • a)‖ ≤ B := by
    apply hB _ (subset_closure ?_)
    refine ⟨[s • (t : A)], ?_, ?_⟩
    · simpa using T.smul_mem s t.property
    · change NormedSpace.exp (s • a) =
        (NormedSpace.exp (LinearMap.toContinuousLinearMap (ad ℝ A (s • (t : A))))).comp (ContinuousLinearMap.id ℝ A)
      rw [ContinuousLinearMap.comp_id]
      congr 1
      ext y
      simp [a]
  have htwo (y : A) (hy : a (a y) = 0) : a y = 0 := by
    have hexp (s : ℝ) : NormedSpace.exp (s • a) y = y + s • a y := by
      have _ : CompleteSpace A := FiniteDimensional.complete ℝ A
      let f : A →L[ℝ] A := s • a
      have ht := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) f).mapL (ContinuousLinearMap.apply ℝ A y)
      simp only [ContinuousLinearMap.apply_apply] at ht
      have hsum : HasSum (fun k : ℕ => (((k.factorial : ℝ)⁻¹) • f ^ k) y)
          (∑ k ∈ Finset.range 2, (((k.factorial : ℝ)⁻¹) • f ^ k) y) := by
        apply hasSum_sum_of_ne_finset_zero
        intro k hk
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (by simp only [Finset.mem_range, not_lt] at hk; exact hk : 2 ≤ k)
        rw [Nat.add_comm, smul_apply, pow_add, mul_apply_eq_comp]
        have hf : (f ^ 2) y = 0 := by simp [pow_two, f, mul_apply_eq_comp, hy]
        rw [hf, map_zero, smul_zero]
      rw [ht.unique hsum]
      simp [Finset.sum_range_succ, f]
    by_contra hne
    have hpos : 0 < ‖a y‖ := norm_pos_iff.mpr hne
    let s := (B * ‖y‖ + ‖y‖ + 1) / ‖a y‖
    have hs : 0 ≤ s := by
      apply div_nonneg _ hpos.le
      have hB0 := (norm_nonneg _).trans (hbound 0)
      positivity
    have h1 := (NormedSpace.exp (s • a)).le_opNorm y
    rw [hexp] at h1
    have h2 : ‖s • a y‖ ≤ ‖y + s • a y‖ + ‖y‖ := by
      simpa [add_sub_cancel_left] using norm_sub_le (y + s • a y) y
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs] at h2
    have h3 : s * ‖a y‖ = B * ‖y‖ + ‖y‖ + 1 := div_mul_cancel₀ _ hpos.ne'
    have h4 := mul_le_mul_of_nonneg_right (hbound s) (norm_nonneg y)
    linarith
  have hh : ∀ n : ℕ, (a ^ n) x = 0 → a x = 0 := by
    intro k
    induction k with
    | zero => intro h; change x = 0 at h; simp [h]
    | succ k ih =>
      intro h
      cases k with
      | zero => simpa using h
      | succ k =>
        apply ih
        rw [pow_succ', mul_apply_eq_comp]
        apply htwo
        simpa only [pow_succ', mul_apply_eq_comp] using h
  exact hh n ((hp n x).trans hx)

private theorem cartan_decomposition {A : Type*} [LieRing A] [LieAlgebra ℝ A]
    [FiniteDimensional ℝ A] (T : LieSubalgebra ℝ A) (ht : CompactCartan T) :
    T.toSubmodule ⊔ (lowerCentralSeries ℝ T A 1).toSubmodule = ⊤ := by
  let _ : LieRing.IsNilpotent T := by
    have _ : IsLieAbelian T := ⟨fun x y => Subtype.ext (ht.2.1 x x.property y y.property)⟩
    infer_instance
  let W := genWeightSpace A (0 : T → ℝ)
  have hF := isCompl_genWeightSpace_zero_posFittingComp ℝ T A
  have hW : W.toSubmodule ≤ T.toSubmodule := by
    intro y hy
    apply ht.2.2
    intro t ht'
    obtain ⟨n, hn⟩ := (mem_genWeightSpace A (0 : T → ℝ) y).mp hy ⟨t, ht'⟩
    rw [Pi.zero_apply, zero_smul, sub_zero] at hn
    rw [← lie_skew, lie_eq_zero_of_bounded_pow T ht.1 ⟨t, ht'⟩ n hn, neg_zero]
  have hF1 : (posFittingComp ℝ T A).toSubmodule ≤ (lowerCentralSeries ℝ T A 1).toSubmodule :=
    (posFittingComp_le_iInf_lowerCentralSeries ℝ T A).trans (iInf_le _ 1)
  apply top_unique
  rw [← (LieSubmodule.isCompl_toSubmodule.mpr hF).sup_eq_top]
  exact sup_le_sup hW hF1

private theorem centralizer_mod_center (ha : LieAdmissible (G := G)) (U : LieIdeal ℝ G)
    (hUU : ⁅U, U⁆ ≤ center ℝ G) (L : LieSubalgebra ℝ G) (hc : Complement U L)
    (T : LieSubalgebra ℝ L) (ht : CompactCartan T) {u : G} (hu : u ∈ U)
    (hT : ∀ t : T, ⁅((t : L) : G), u⁆ ∈ center ℝ G) : u ∈ center ℝ G := by
  apply central_of_square_zero ha
  let f : G →ₗ[ℝ] G := (ad ℝ G u).comp (ad ℝ G u)
  have hf (x : G) : f x = ⁅u, ⁅u, x⁆⁆ := rfl
  have hU : U.toSubmodule ≤ f.ker := by
    intro x hx
    exact bracket_center_right (hUU (LieSubmodule.lie_mem_lie hu hx)) u
  have hL : L.toSubmodule ≤ f.ker := by
    change ∀ x, x ∈ L → f x = 0
    let g : L →ₗ[ℝ] G := f.comp L.incl.toLinearMap
    have hTl : T.toSubmodule ≤ g.ker := by
      intro t htl
      change ⁅u, ⁅u, (t : G)⁆⁆ = 0
      rw [← lie_skew u (t : G), lie_neg, bracket_center_right (hT ⟨t, htl⟩), neg_zero]
    have hLcs : (lowerCentralSeries ℝ T L 1).toSubmodule ≤ g.ker := by
      rw [show (1 : ℕ) = 0 + 1 by rfl, LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
        LieSubmodule.lieIdeal_oper_eq_linear_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨t, x, rfl⟩
      change ⁅u, ⁅u, ⁅(((t : T) : L) : G), ((x : L) : G)⁆⁆⁆ = 0
      let y : G := ((t : T) : L)
      have hcy : ⁅u, y⁆ ∈ center ℝ G := by
        rw [← lie_skew]; exact (center ℝ G).neg_mem (hT (t : T))
      have hfcomm (a : G) : ⁅u, ⁅y, a⁆⁆ = ⁅y, ⁅u, a⁆⁆ := by
        rw [leibniz_lie, bracket_center_left hcy, zero_add]
      have hux : ⁅u, ((x : L) : G)⁆ ∈ U := by
        rw [← lie_skew]; exact U.neg_mem (U.lie_mem hu)
      change ⁅u, ⁅u, ⁅y, ((x : L) : G)⁆⁆⁆ = 0
      rw [hfcomm, hfcomm, bracket_center_right (hUU (LieSubmodule.lie_mem_lie hu hux))]
    intro x hx
    have hg : (⊤ : Submodule ℝ L) ≤ g.ker :=
      (cartan_decomposition T ht) ▸ sup_le hTl hLcs
    exact hg (Submodule.mem_top (x := (⟨x, hx⟩ : L)))
  intro x
  have htop : (⊤ : Submodule ℝ G) ≤ f.ker := hc.sup_eq_top ▸ sup_le hU hL
  exact htop (Submodule.mem_top (x := x))

private theorem center_le_maximal_nilpotent (U : LieIdeal ℝ G) (hu : MaximalNilpotent U) :
    center ℝ G ≤ U := by
  apply hu.2
  have _ : IsLieAbelian (center ℝ G) := ⟨fun x y => Subtype.ext (bracket_center_right y.property x)⟩
  infer_instance

private theorem cartan_fitting_on_nilradical (ha : LieAdmissible (G := G)) (U : LieIdeal ℝ G)
    (hu : MaximalNilpotent U) (L : LieSubalgebra ℝ G) (hc : Complement U L)
    (T : LieSubalgebra ℝ L) (ht : CompactCartan T) :
    let V := bracketSpan (T.map L.incl).toSubmodule U.toSubmodule
    let j := U.toSubmodule.subtype
    let Z := (center ℝ G).toSubmodule
    let VU := (LieModule.lowerCentralSeries ℝ T U 1).toSubmodule
    V = VU.map j ∧ IsCompl VU (Z.comap j) ∧ Disjoint V Z ∧ V ⊔ Z = U.toSubmodule := by
  let _ : LieRing.IsNilpotent T := by
    have _ : IsLieAbelian T := ⟨fun x y => Subtype.ext (ht.2.1 x x.property y y.property)⟩
    infer_instance
  let V := bracketSpan (T.map L.incl).toSubmodule U.toSubmodule
  let Z := center ℝ G
  let j : U →ₗ[ℝ] G := (LieSubmodule.incl U).toLinearMap
  let W := genWeightSpace U (0 : T → ℝ)
  let F := posFittingComp ℝ T U
  have hF : IsCompl W F := isCompl_genWeightSpace_zero_posFittingComp ℝ T U
  have hcenter := center_le_maximal_nilpotent U hu
  have hUU := nilpotent_ideal_brackets_central ha U hu.1
  have hWle : W.toSubmodule ≤ Z.toSubmodule.comap j := by
    let J (n : ℕ) := lowerCentralSeries ℝ T W n
    have hstep (n : ℕ) (h : ∀ w : W, w ∈ J (n + 1) → (((w : U) : G) ∈ Z)) :
        ∀ w : W, w ∈ J n → (((w : U) : G) ∈ Z) := by
      intro w hw
      apply centralizer_mod_center ha U hUU L hc T ht (w : U).property
      intro t
      apply h ⁅t, w⁆
      change _ ∈ lowerCentralSeries ℝ T W (n + 1)
      rw [LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top t) hw
    obtain ⟨n, hn⟩ := (LieModule.isNilpotent_iff ℝ T W).mp inferInstance
    have hend (w : W) (hw : w ∈ J n) : (((w : U) : G) ∈ Z) := by
      change w ∈ lowerCentralSeries ℝ T W n at hw
      rw [hn, LieSubmodule.mem_bot] at hw
      subst w
      exact Z.zero_mem
    have hbase : ∀ k, (∀ w : W, w ∈ J k → (((w : U) : G) ∈ Z)) →
        ∀ w : W, w ∈ J 0 → (((w : U) : G) ∈ Z) := by
      intro k
      induction k with
      | zero => exact id
      | succ k ih => exact fun hk => ih (hstep k hk)
    intro u hu'
    exact hbase n hend ⟨u, hu'⟩ (by simp [J])
  have hW : W.toSubmodule = Z.toSubmodule.comap j := by
    apply le_antisymm hWle
    intro u h
    change (u : G) ∈ Z at h
    apply (mem_genWeightSpace U (0 : T → ℝ) u).mpr
    intro t
    refine ⟨1, ?_⟩
    simp only [Pi.zero_apply, zero_smul, sub_zero, pow_one, toEnd_apply_apply]
    exact Subtype.ext (bracket_center_right h _)
  have hVfirst : V = (lowerCentralSeries ℝ T U 1).toSubmodule.map j := by
    rw [show (1 : ℕ) = 0 + 1 by rfl, LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
      LieSubmodule.lieIdeal_oper_eq_linear_span, Submodule.map_span]
    unfold V bracketSpan
    congr 1
    ext x
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      obtain ⟨t, ht', rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp ha
      exact ⟨_, ⟨⟨⟨t, ht'⟩, trivial⟩, ⟨⟨b, hb⟩, trivial⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, u, rfl⟩, rfl⟩
      exact ⟨((t : T) : L), ⟨(t : T), (t : T).property, rfl⟩,
        ((u : U) : G), (u : U).property, rfl⟩
  have hFlcs : F.toSubmodule = (lowerCentralSeries ℝ T U 1).toSubmodule := by
    apply congrArg LieSubmodule.toSubmodule
    apply le_antisymm ((posFittingComp_le_iInf_lowerCentralSeries ℝ T U).trans (iInf_le _ 1))
    rw [show (1 : ℕ) = 0 + 1 by rfl, LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]
    apply (LieSubmodule.lie_le_iff _ _ _).mpr
    intro t _ u _
    have hu0 : u ∈ W.toSubmodule ⊔ F.toSubmodule := by
      rw [(LieSubmodule.isCompl_toSubmodule.mpr hF).sup_eq_top]
      trivial
    obtain ⟨w, hw, v, hv, rfl⟩ := Submodule.mem_sup.mp hu0
    rw [lie_add]
    have hw0 : ⁅t, w⁆ = 0 := by
      rw [hW] at hw
      exact Subtype.ext (bracket_center_right hw _)
    rw [hw0, zero_add]
    exact F.lie_mem hv
  have hVm : V = F.toSubmodule.map j := hVfirst.trans (by rw [hFlcs])
  have hWm : W.toSubmodule.map j = Z.toSubmodule := by
    rw [hW, Submodule.map_comap_eq]
    apply inf_eq_right.mpr
    intro z hz
    exact ⟨⟨z, hcenter hz⟩, rfl⟩
  have hj : Function.Injective j := Subtype.val_injective
  change V = (LieModule.lowerCentralSeries ℝ T U 1).toSubmodule.map j ∧
    IsCompl (LieModule.lowerCentralSeries ℝ T U 1).toSubmodule (Z.toSubmodule.comap j) ∧
    Disjoint V Z.toSubmodule ∧ V ⊔ Z.toSubmodule = U.toSubmodule
  refine ⟨hVfirst, ?_, ?_, ?_⟩
  · rw [← hFlcs, ← hW]
    exact (LieSubmodule.isCompl_toSubmodule.mpr hF).symm
  · rw [hVm, ← hWm, Submodule.disjoint_def]
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, he⟩
    have hv' : v ∈ W.toSubmodule := hj he ▸ hw
    have hz := Submodule.disjoint_def.mp (LieSubmodule.isCompl_toSubmodule.mpr hF).disjoint v hv' hv
    simp [hz]
  · rw [hVm, ← hWm, ← Submodule.map_sup, sup_comm, (LieSubmodule.isCompl_toSubmodule.mpr hF).sup_eq_top]
    rw [Submodule.map_top]
    exact Submodule.range_subtype U.toSubmodule

open Module
open scoped TensorProduct

section SolvableAction

variable {A : Type*} [LieRing A] [LieAlgebra ℂ A]

/-- The commutator of a solvable ideal with its ambient algebra acts nilpotently.
Lie's theorem gives an ambient-invariant nonzero weight space on which the commutator
vanishes. Repeat in the quotient to obtain nilpotence. -/
private theorem commutator_solvable_action_nilpotent
    {M : Type*} [AddCommGroup M] [Module ℂ M] [LieRingModule A M] [LieModule ℂ A M]
    [FiniteDimensional ℂ M] (I : LieIdeal ℂ A) [IsSolvable I]
    (x : A) (hx : x ∈ ⁅(⊤ : LieIdeal ℂ A), I⁆) : IsNilpotent (toEnd ℂ A M x) := by
  obtain hM | hM := subsingleton_or_nontrivial M
  · exact ⟨1, Subsingleton.elim _ _⟩
  obtain ⟨χ, hχ⟩ := exists_nontrivial_weightSpace_of_isSolvable ℂ I M
  let W : LieSubmodule ℂ A M := weightSpaceOfIsLieTower ℂ M χ
  have hW : Nontrivial W := hχ
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  have hweight (v : W) (y : I) : ⁅y, (v : M)⁆ = χ y • (v : M) :=
    (mem_weightSpace χ (v : M)).mp v.property y
  have hchi (z : A) (i : I) : χ ⟨⁅z, (i : A)⁆, I.lie_mem i.property⟩ = 0 := by
    let wz : W := ⟨⁅z, (w : M)⁆, W.lie_mem w.property⟩
    have h := hweight w ⟨⁅z, (i : A)⁆, I.lie_mem i.property⟩
    change ⁅⁅z, (i : A)⁆, (w : M)⁆ = _ at h
    rw [lie_lie] at h
    change ⁅z, ⁅i, (w : M)⁆⁆ - ⁅i, (wz : M)⁆ = _ at h
    rw [hweight w i, lie_smul, hweight wz i] at h
    have h0 : χ ⟨⁅z, (i : A)⁆, I.lie_mem i.property⟩ • (w : M) = 0 := by simpa [wz] using h.symm
    exact (smul_eq_zero.mp h0).resolve_right (fun hzero => hw (Subtype.ext hzero))
  have hxW (v : W) : ⁅x, (v : M)⁆ = 0 := by
    let f : A →ₗ[ℂ] M := (toEnd ℂ A M).toLinearMap.flip (v : M)
    have hle : (⁅(⊤ : LieIdeal ℂ A), I⁆ : LieIdeal ℂ A).toSubmodule ≤ f.ker := by
      rw [LieSubmodule.lieIdeal_oper_eq_linear_span]
      apply Submodule.span_le.mpr
      rintro a ⟨z, i, rfl⟩
      change ⁅⁅(z : A), (i : A)⁆, (v : M)⁆ = 0
      exact (hweight v ⟨_, I.lie_mem i.property⟩).trans (by rw [hchi, zero_smul])
    exact hle hx
  obtain ⟨n, hn⟩ := commutator_solvable_action_nilpotent (M := M ⧸ W) I x hx
  have hmap : ∀ k (v : M), LieSubmodule.Quotient.mk' W ((toEnd ℂ A M x ^ k) v) =
      (toEnd ℂ A (M ⧸ W) x ^ k) (LieSubmodule.Quotient.mk' W v) := by
    intro k v
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]
      exact (LieSubmodule.Quotient.mk' W).map_lie x _
  refine ⟨n + 1, LinearMap.ext fun v => ?_⟩
  rw [pow_succ', Module.End.mul_apply, LinearMap.zero_apply]
  have hv : (toEnd ℂ A M x ^ n) v ∈ W := by
    have hh := hmap n v
    rw [hn, LinearMap.zero_apply] at hh
    exact (LieSubmodule.Quotient.mk_eq_zero W).mp hh
  exact hxW ⟨_, hv⟩
termination_by finrank ℂ M
decreasing_by
  have hpos : 0 < finrank ℂ W := finrank_pos
  have hd := W.toSubmodule.finrank_quotient_add_finrank
  change finrank ℂ (M ⧸ W) + finrank ℂ W = finrank ℂ M at hd
  simpa only [W] using (show finrank ℂ (M ⧸ W) < finrank ℂ M by omega)

end SolvableAction

section RealAlgebra

variable {G : Type*} [LieRing G] [LieAlgebra ℝ G] [FiniteDimensional ℝ G]

private theorem radical_commutator_nilpotent :
    LieRing.IsNilpotent (↥(⁅(⊤ : LieIdeal ℝ G), radical ℝ G⁆ : LieIdeal ℝ G)) := by
  let I := radical ℝ G
  let J : LieIdeal ℝ G := ⁅(⊤ : LieIdeal ℝ G), I⁆
  let Ic : LieIdeal ℂ (ℂ ⊗[ℝ] G) := I.baseChange ℂ
  let _ : IsSolvable Ic := by
    obtain ⟨n, hn⟩ := (LieAlgebra.isSolvable_iff ℝ I).mp inferInstance
    have hI : derivedSeriesOfIdeal ℝ G n I = ⊥ := (LieIdeal.derivedSeries_eq_bot_iff I n).mp hn
    apply (LieAlgebra.isSolvable_iff ℂ Ic).mpr
    refine ⟨n, (LieIdeal.derivedSeries_eq_bot_iff Ic n).mpr ?_⟩
    simp [Ic, hI]
  apply (LieAlgebra.isNilpotent_iff_forall (R := ℝ)).mpr
  intro ⟨x, hx⟩
  have hxc : (1 : ℂ) ⊗ₜ[ℝ] x ∈ ⁅(⊤ : LieIdeal ℂ (ℂ ⊗[ℝ] G)), Ic⁆ := by
    rw [← LieSubmodule.baseChange_top, ← LieSubmodule.lie_baseChange]
    exact LieSubmodule.tmul_mem_baseChange_of_mem 1 hx
  have hc := commutator_solvable_action_nilpotent (M := ℂ ⊗[ℝ] G) Ic _ hxc
  rw [LieModule.toEnd_baseChange] at hc
  change IsNilpotent ((Module.End.baseChangeHom ℝ ℂ G) (ad ℝ G x)) at hc
  have h := (IsNilpotent.map_iff (f := Module.End.baseChangeHom ℝ ℂ G)
    (LinearMap.baseChangeHom_injective ℝ G ℂ)).mp hc
  obtain ⟨n, hn⟩ := h
  refine ⟨n, LinearMap.ext fun v => Subtype.ext ?_⟩
  have he (k : ℕ) : (((ad ℝ J ⟨x, hx⟩ ^ k) v : J) : G) = (ad ℝ G x ^ k) (v : G) := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [pow_succ', Module.End.mul_apply, ad_apply]
      change ⁅x, _⁆ = ⁅x, _⁆
      rw [ih]
  change _ = (0 : G)
  rw [he, hn, LinearMap.zero_apply]

/-- Solvability ascends through the inverse image of a solvable ideal under a map
whose kernel is solvable. -/
private theorem solvable_comap {A B : Type*} [LieRing A] [LieAlgebra ℝ A]
    [LieRing B] [LieAlgebra ℝ B] (f : A →ₗ⁅ℝ⁆ B) (I : LieIdeal ℝ B)
    [IsSolvable I] [IsSolvable f.ker] : IsSolvable (I.comap f) := by
  let J := I.comap f
  let g : J →ₗ⁅ℝ⁆ I :=
    { toLinearMap := (f.comp J.incl).toLinearMap.codRestrict I.toSubmodule (fun x => x.property)
      map_lie' := by
        intro x y
        exact Subtype.ext (f.map_lie (x : A) (y : A)) }
  obtain ⟨m, hm⟩ := IsSolvable.solvable ℝ I
  obtain ⟨n, hn⟩ := IsSolvable.solvable ℝ f.ker
  have hJ : (derivedSeries ℝ J m).map J.incl ≤ f.ker := by
    apply LieIdeal.map_le_iff_le_comap.mpr
    intro y hy
    have hgy : g y ∈ (derivedSeries ℝ J m).map g := LieIdeal.mem_map hy
    have hg0 : g y = 0 := (LieSubmodule.mem_bot (g y)).mp (hm ▸ LieIdeal.derivedSeries_map_le (f := g) m hgy)
    exact congrArg Subtype.val hg0
  rw [LieIdeal.derivedSeries_eq_derivedSeriesOfIdeal_map] at hJ
  refine (LieAlgebra.isSolvable_iff ℝ J).mpr ⟨n + m, (LieIdeal.derivedSeries_eq_bot_iff J _).mpr ?_⟩
  rw [derivedSeriesOfIdeal_add, eq_bot_iff, ← (LieIdeal.derivedSeries_eq_bot_iff f.ker n).mp hn]
  exact derivedSeriesOfIdeal_mono hJ n

private theorem complement_reductive (U : LieIdeal ℝ G) (hu : MaximalNilpotent U)
    (L : LieSubalgebra ℝ G) (hc : Complement U L) : HasCentralRadical ℝ L := by
  let e : (U × L) ≃ₗ[ℝ] G := U.toSubmodule.prodEquivOfIsCompl L.toSubmodule hc
  let f : G →ₗ⁅ℝ⁆ L :=
    { toLinearMap := (LinearMap.snd ℝ U L).comp e.symm.toLinearMap
      map_lie' := by
        intro x y
        rcases e.surjective x with ⟨⟨u, a⟩, rfl⟩
        rcases e.surjective y with ⟨⟨v, b⟩, rfl⟩
        have he (u : U) (a : L) : e (u, a) = (u : G) + (a : G) := rfl
        have huv : ⁅(u : G), (v : G)⁆ + ⁅(a : G), (v : G)⁆ + ⁅(u : G), (b : G)⁆ ∈ U := by
          refine U.add_mem (U.add_mem (U.lie_mem v.property) (U.lie_mem v.property)) ?_
          rw [← lie_skew]; exact U.neg_mem (U.lie_mem u.property)
        change (e.symm ⁅e (u, a), e (v, b)⁆).2 = ⁅(e.symm (e (u, a))).2, (e.symm (e (v, b))).2⁆
        rw [e.symm_apply_apply, e.symm_apply_apply]
        have hx : ⁅e (u, a), e (v, b)⁆ = e (⟨_, huv⟩, ⁅a, b⁆) := by
          rw [he, he, he, add_lie, lie_add, lie_add]
          change _ = (⁅(u : G), (v : G)⁆ + ⁅(a : G), (v : G)⁆ + ⁅(u : G), (b : G)⁆) + ⁅(a : G), (b : G)⁆
          abel
        rw [hx, e.symm_apply_apply] }
  have hf (a : L) : f (a : G) = a := by
    change (e.symm (a : G)).2 = a
    have h : e (0, a) = (a : G) := by
      change (0 : G) + (a : G) = _
      simp
    rw [← h, e.symm_apply_apply]
  have hker : f.ker = U := by
    ext x
    rcases e.surjective x with ⟨⟨u, a⟩, rfl⟩
    simp only [LieHom.mem_ker]
    change (e.symm (e (u, a))).2 = 0 ↔ e (u, a) ∈ U
    rw [e.symm_apply_apply]
    change a = 0 ↔ (u : G) + (a : G) ∈ U
    constructor
    · rintro rfl; simp [u.property]
    · intro h
      have ha : (a : G) ∈ U := by simpa using U.sub_mem h u.property
      apply Subtype.ext
      exact Submodule.disjoint_def.mp hc.disjoint (a : G) ha a.property
  let _ : IsSolvable f.ker := hker ▸ (by let _ := hu.1; infer_instance : IsSolvable U)
  let I := (radical ℝ L).comap f
  have hI : I ≤ radical ℝ G := (LieIdeal.solvable_iff_le_radical ℝ G I).mp (solvable_comap f _)
  have hnil : ⁅(⊤ : LieIdeal ℝ G), radical ℝ G⁆ ≤ U := hu.2 _ radical_commutator_nilpotent
  apply hasCentralRadical_of_radical_le
  intro a ha
  apply (mem_maxTrivSubmodule ℝ L L a).mpr
  intro b
  have ha' : (a : G) ∈ I := by change f (a : G) ∈ radical ℝ L; rwa [hf]
  have hb : ⁅(b : G), (a : G)⁆ ∈ U :=
    hnil (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (hI ha'))
  apply Subtype.ext
  exact Submodule.disjoint_def.mp hc.disjoint _ hb (L.lie_mem b.property a.property)

end RealAlgebra

section SemisimpleAction

variable {A : Type*} [LieRing A] [LieAlgebra ℝ A]

private def idealQuotient (J : LieIdeal ℝ A) : A →ₗ⁅ℝ⁆ (A ⧸ J) :=
  { J.toSubmodule.mkQ with
    map_lie' := by intros; rfl }

private theorem idealQuotient_surjective (J : LieIdeal ℝ A) :
    Function.Surjective (idealQuotient J) := Submodule.mkQ_surjective _

private theorem idealQuotient_ker (J : LieIdeal ℝ A) : (idealQuotient J).ker = J := by
  ext x
  exact Submodule.Quotient.mk_eq_zero J.toSubmodule

variable [FiniteDimensional ℝ A]

private theorem quotient_center_semisimple [HasCentralRadical ℝ A] :
    HasTrivialRadical ℝ (A ⧸ center ℝ A) := by
  let Z := center ℝ A
  let Q := A ⧸ Z
  let q : A →ₗ⁅ℝ⁆ Q := idealQuotient Z
  have hker : q.ker = Z := idealQuotient_ker _
  let _ : IsSolvable q.ker := by rw [hker]; infer_instance
  let I := (radical ℝ Q).comap q
  have hI : I ≤ radical ℝ A := (LieIdeal.solvable_iff_le_radical ℝ A I).mp (solvable_comap q _)
  constructor
  apply eq_bot_iff.mpr
  intro x hx
  obtain ⟨y, rfl⟩ := idealQuotient_surjective Z x
  have hy : y ∈ radical ℝ A := hI hx
  rw [radical_eq_center] at hy
  change (idealQuotient Z) y = 0
  exact LieHom.mem_ker.mp (show y ∈ (idealQuotient Z).ker by rwa [idealQuotient_ker])

private theorem semisimple_perfect [HasTrivialRadical ℝ A] :
    ⁅(⊤ : LieIdeal ℝ A), (⊤ : LieIdeal ℝ A)⁆ = ⊤ := by
  let D : LieIdeal ℝ A := ⁅(⊤ : LieIdeal ℝ A), (⊤ : LieIdeal ℝ A)⁆
  let R := D.killingCompl
  have hcompl : IsCompl D R := D.isCompl_killingCompl
  suffices hR : R = ⊥ by
    have htop := hcompl.sup_eq_top
    rwa [hR, sup_bot_eq] at htop
  apply eq_bot_iff.mpr
  intro x hx
  suffices hxc : x ∈ center ℝ A by
    simpa only [center_eq_bot] using hxc
  apply (mem_maxTrivSubmodule ℝ A A x).2
  intro y
  apply (IsKilling.killingForm_nondegenerate ℝ A).1
  intro z
  rw [LieModule.traceForm_apply_lie_apply', LieModule.traceForm_comm]
  have hh : (killingForm ℝ A) ⁅y, z⁆ x = 0 :=
    ((D.mem_killingCompl).mp hx) _ (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _))
  rw [hh, neg_zero]

variable {M : Type*} [AddCommGroup M] [Module ℝ M] [LieRingModule A M] [LieModule ℝ A M]
  [FiniteDimensional ℝ M]

/-- The trace pairing of a faithful action of a semisimple Lie algebra is nondegenerate. -/
private theorem trace_form_nondegenerate [HasTrivialRadical ℝ A]
    (hfaithful : Function.Injective (toEnd ℝ A M)) : (traceForm ℝ A M).Nondegenerate := by
  let B := traceForm ℝ A M
  let J : LieIdeal ℝ A := InvariantForm.orthogonal B (traceForm_lieInvariant ℝ A M) ⊤
  have ht : traceForm ℝ J M = 0 := by
    ext x y
    exact (InvariantForm.mem_orthogonal B (traceForm_lieInvariant ℝ A M) ⊤ (y : A)).mp y.property _ (LieSubmodule.mem_top _)
  have hnil : LieModule.IsNilpotent (derivedSeries ℝ J 1) M := isNilpotent_derivedSeries_of_traceForm_eq_zero ht
  have hnil' : LieRing.IsNilpotent (derivedSeries ℝ J 1) := by
    let D := derivedSeries ℝ J 1
    apply (LieAlgebra.isNilpotent_iff_forall (R := ℝ)).mpr
    intro x
    have hnx : IsNilpotent (toEnd ℝ D M x) := (LieModule.isNilpotent_iff_forall' (R := ℝ)).mp hnil x
    let i : D →ₗ⁅ℝ⁆ Module.End ℝ M := toEnd ℝ D M
    have hi : Function.Injective i := hfaithful.comp (Subtype.val_injective.comp Subtype.val_injective)
    let ir : D ≃ₗ⁅ℝ⁆ i.range := LieEquiv.ofInjective i hi
    have hnr : IsNilpotent (ad ℝ i.range (ir x)) :=
      LieAlgebra.isNilpotent_ad_of_isNilpotent (L := i.range) hnx
    have hx := (IsNilpotent.map_iff (f := ir.toLinearEquiv.conjRingEquiv) (ir.toLinearEquiv.conjRingEquiv.injective)).mp
      (by rwa [LieAlgebra.conj_ad_apply] : IsNilpotent (ir.toLinearEquiv.conj (ad ℝ D x)))
    exact hx
  have hsol : IsSolvable J := by
    let _ := hnil'
    obtain ⟨n, hn⟩ := IsSolvable.solvable ℝ (derivedSeries ℝ J 1)
    refine IsSolvable.mk (R := ℝ) (k := n + 1) ?_
    rw [derivedSeries_def, derivedSeriesOfIdeal_add]
    have hn' := (LieIdeal.derivedSeries_eq_bot_iff (derivedSeries ℝ J 1) n).mp hn
    change derivedSeriesOfIdeal ℝ J n (derivedSeries ℝ J 1) = ⊥
    exact hn'
  have hJ : J = ⊥ := HasTrivialRadical.eq_bot_of_isSolvable J
  apply (traceForm_isSymm ℝ A M).isRefl.nondegenerate_iff_separatingLeft.mpr
  intro x hx
  have h : x ∈ J := (InvariantForm.mem_orthogonal B (traceForm_lieInvariant ℝ A M) ⊤ x).mpr
    fun y _ => (traceForm_comm ℝ A M y x).trans (hx y)
  rwa [hJ, LieSubmodule.mem_bot] at h

private theorem dual_basis_invariance {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : LinearMap.BilinForm ℝ A) (hn : B.Nondegenerate) (hs : ∀ x y, B x y = B y x)
    (hi : ∀ x y z : A, B ⁅x, y⁆ z = - B y ⁅x, z⁆)
    (b : Basis (Fin (finrank ℝ A)) ℝ A) (P : A →ₗ[ℝ] A →ₗ[ℝ] E) (x : A) :
    let c := B.dualBasis hn b
    (∑ i, P ⁅x, b i⁆ (c i)) + (∑ i, P (b i) ⁅x, c i⁆) = 0 := by
  classical
  let c := B.dualBasis hn b
  change (∑ i, P ⁅x, b i⁆ (c i)) + (∑ i, P (b i) ⁅x, c i⁆) = 0
  have hB (i j : Fin (finrank ℝ A)) : B (b i) (c j) = if i = j then 1 else 0 :=
    (hs _ _).trans (LinearMap.BilinForm.apply_dualBasis_left hn b j i)
  have hcoeff (x : A) (i j : Fin (finrank ℝ A)) :
      c.repr ⁅x, c j⁆ i = - b.repr ⁅x, b i⁆ j := by
    rw [show c.repr ⁅x, c j⁆ i = B ⁅x, c j⁆ (b i) from
      LinearMap.BilinForm.dualBasis_repr_apply hn b _ _]
    have hdual (a : A) : b.repr a j = B a (c j) := by
      calc b.repr a j = ∑ i, b.repr a i * (if i = j then 1 else 0) := by simp
        _ = B (∑ i, b.repr a i • b i) (c j) := by
          simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hB]
        _ = B a (c j) := by rw [b.sum_repr]
    rw [hdual]
    rw [hi, hs (c j)]
  -- Invariance of the dual-basis tensor, evaluated against arbitrary linear maps.

  have h1 (i : Fin (finrank ℝ A)) :
        P ⁅x, b i⁆ (c i) = ∑ j, b.repr ⁅x, b i⁆ j • P (b j) (c i) := by
      calc P ⁅x, b i⁆ (c i) = P (∑ j, b.repr ⁅x, b i⁆ j • b j) (c i) := by rw [b.sum_repr]
        _ = _ := by
          simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
  have h2 (i : Fin (finrank ℝ A)) :
        P (b i) ⁅x, c i⁆ = ∑ j, -(b.repr ⁅x, b j⁆ i) • P (b i) (c j) := by
      calc P (b i) ⁅x, c i⁆ = P (b i) (∑ j, c.repr ⁅x, c i⁆ j • c j) := by rw [c.sum_repr]
        _ = _ := by simp only [map_sum, map_smul, hcoeff]
  simp_rw [h1, h2, neg_smul, Finset.sum_neg_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  exact add_neg_cancel _

private theorem inner_of_faithful_irreducible [HasTrivialRadical ℝ A]
    (hfaithful : Function.Injective (toEnd ℝ A M))
    (hirr : ∀ N : LieSubmodule ℝ A M, N = ⊥ ∨ N = ⊤)
    (D : LieDerivation ℝ A M) : ∃ m : M, ∀ x : A, D x = ⁅x, m⁆ := by
  classical
  obtain hA | hA := subsingleton_or_nontrivial A
  · exact ⟨0, fun x => by rw [Subsingleton.elim x 0, map_zero, lie_zero]⟩
  let ρ := toEnd ℝ A M
  let B := traceForm ℝ A M
  have hn := trace_form_nondegenerate hfaithful
  let b := finBasis ℝ A
  let c := B.dualBasis hn b
  let K : Module.End ℝ M := ∑ i, ρ (b i) * ρ (c i)
  let v : M := ∑ i, ρ (b i) (D (c i))
  have hB (i j : Fin (finrank ℝ A)) : B (b i) (c j) = if i = j then 1 else 0 :=
    (traceForm_comm ℝ A M _ _).trans (LinearMap.BilinForm.apply_dualBasis_left hn b j i)
  let P : A →ₗ[ℝ] A →ₗ[ℝ] M →ₗ[ℝ] M :=
    (LinearMap.mul ℝ (Module.End ℝ M)).compl₁₂ ρ.toLinearMap ρ.toLinearMap
  have hP (x y : A) (m : M) : P x y m = ⁅x, ⁅y, m⁆⁆ := rfl
  have hcomm (x : A) (m : M) : ⁅x, K m⁆ = K ⁅x, m⁆ := by
    have h0 := congrArg (fun f : Module.End ℝ M => f m) (dual_basis_invariance B hn (traceForm_comm ℝ A M) (traceForm_apply_lie_apply' ℝ A M) b P x)
    change ((∑ i, P ⁅x, b i⁆ (c i)) + (∑ i, P (b i) ⁅x, c i⁆)) m = 0 at h0
    simp only [LinearMap.add_apply, LinearMap.sum_apply, hP] at h0
    change ⁅x, (∑ i, ρ (b i) * ρ (c i)) m⁆ = (∑ i, ρ (b i) * ρ (c i)) ⁅x, m⁆
    simp only [LinearMap.sum_apply, Module.End.mul_apply, ρ, toEnd_apply_apply, lie_sum]
    have hsum (i : Fin (finrank ℝ A)) : ⁅x, ⁅b i, ⁅c i, m⁆⁆⁆ =
        (⁅⁅x, b i⁆, ⁅c i, m⁆⁆ + ⁅b i, ⁅⁅x, c i⁆, m⁆⁆) + ⁅b i, ⁅c i, ⁅x, m⁆⁆⁆ := by
      rw [leibniz_lie x (b i), leibniz_lie x (c i), lie_add]; abel
    simp_rw [hsum, Finset.sum_add_distrib, h0, zero_add]
  have htK : LinearMap.trace ℝ M K = (finrank ℝ A : ℝ) := by
    dsimp [K]
    rw [map_sum]
    change (∑ i, B (b i) (c i)) = _
    simp [hB]
  have hK : K ≠ 0 := by
    intro h0
    rw [h0, map_zero] at htK
    exact (Nat.cast_pos.mpr (finrank_pos (R := ℝ) (M := A)) : 0 < (finrank ℝ A : ℝ)).ne htK
  let N : LieSubmodule ℝ A M :=
    { K.range with
      lie_mem := by
        rintro x _ ⟨m, rfl⟩
        exact ⟨⁅x, m⁆, (hcomm x m).symm⟩ }
  have hsurj : Function.Surjective K := by
    rw [← LinearMap.range_eq_top]
    rcases hirr N with h | h
    · exact (hK (LinearMap.range_eq_bot.mp (congrArg LieSubmodule.toSubmodule h))).elim
    · exact congrArg LieSubmodule.toSubmodule h
  have hinj := (LinearMap.injective_iff_surjective (f := K)).mpr hsurj
  obtain ⟨m, hm⟩ := hsurj v
  refine ⟨m, fun x => hinj ?_⟩
  rw [← hcomm, hm]
  let Q : A →ₗ[ℝ] A →ₗ[ℝ] M :=
    (LinearMap.lcomp ℝ M D.toLinearMap).comp ρ.toLinearMap
  have hQ (a b : A) : Q a b = ⁅a, D b⁆ := rfl
  have h0 := dual_basis_invariance B hn (traceForm_comm ℝ A M) (traceForm_apply_lie_apply' ℝ A M) b Q x
  change (∑ i, Q ⁅x, b i⁆ (c i)) + (∑ i, Q (b i) ⁅x, c i⁆) = 0 at h0
  simp only [hQ] at h0
  change (∑ i, ρ (b i) * ρ (c i)) (D x) = ⁅x, ∑ i, ρ (b i) (D (c i))⁆
  simp only [LinearMap.sum_apply, Module.End.mul_apply, ρ, toEnd_apply_apply, lie_sum]
  have hsum (i : Fin (finrank ℝ A)) : ⁅x, ⁅b i, D (c i)⁆⁆ =
      (⁅⁅x, b i⁆, D (c i)⁆ + ⁅b i, D ⁅x, c i⁆⁆) + ⁅b i, ⁅c i, D x⁆⁆ := by
    rw [leibniz_lie x (b i), D.apply_lie_eq_sub, lie_sub]
    abel
  simp_rw [hsum, Finset.sum_add_distrib, h0, zero_add]

/-- If a module is irreducible, the kernel of its action is a perfect ideal. A
cocycle therefore vanishes on the kernel and can be handled by the faithful case. -/
private theorem inner_of_irreducible [HasTrivialRadical ℝ A]
    (hirr : ∀ N : LieSubmodule ℝ A M, N = ⊥ ∨ N = ⊤)
    (D : LieDerivation ℝ A M) : ∃ m : M, ∀ x : A, D x = ⁅x, m⁆ := by
  let ρ := toEnd ℝ A M
  let J := ρ.ker
  have hcomp := J.isCompl_killingCompl
  let K := J.killingCompl
  have ideal_trivial (I I' : LieIdeal ℝ A) (h : IsCompl I I') : HasTrivialRadical ℝ I := by
    apply hasTrivialRadical_of_no_solvable_ideals
    intro R hR
    let e : A →ₗ⁅ℝ⁆ I :=
      { toLinearMap := I.toSubmodule.projectionOnto I'.toSubmodule
          (LieSubmodule.isCompl_toSubmodule.mpr h)
        map_lie' := by
          intro x y
          let h' := LieSubmodule.isCompl_toSubmodule.mpr h
          let E : (I × I') ≃ₗ[ℝ] A := I.toSubmodule.prodEquivOfIsCompl I'.toSubmodule h'
          obtain ⟨⟨i, i'⟩, rfl⟩ := E.surjective x
          obtain ⟨⟨j, j'⟩, rfl⟩ := E.surjective y
          have hbr (u : I) (v : I') : ⁅(u : A), (v : A)⁆ = 0 :=
            (LieSubmodule.mem_bot _).mp (h.disjoint.le_bot
              (LieSubmodule.lie_le_inf _ _ (LieSubmodule.lie_mem_lie u.property v.property)))
          change (E.symm ⁅E (i, i'), E (j, j')⁆).1 =
            ⁅(E.symm (E (i, i'))).1, (E.symm (E (j, j'))).1⁆
          rw [E.symm_apply_apply, E.symm_apply_apply]
          have hsum : ⁅E (i, i'), E (j, j')⁆ = E (⁅i, j⁆, ⁅i', j'⁆) := by
            change ⁅(i : A) + (i' : A), (j : A) + (j' : A)⁆ =
              ⁅(i : A), (j : A)⁆ + ⁅(i' : A), (j' : A)⁆
            simp [add_lie, lie_add, hbr, ← lie_skew (i' : A) (j : A)]
          rw [hsum, E.symm_apply_apply] }
    have he (x : I) : e (x : A) = x :=
      Submodule.projectionOnto_apply_left (LieSubmodule.isCompl_toSubmodule.mpr h) x
    have hleft (x : A) (y : I) : ⁅x, (y : A)⁆ = (⁅e x, y⁆ : I) := by
      let h' := LieSubmodule.isCompl_toSubmodule.mpr h
      let E : (I × I') ≃ₗ[ℝ] A := I.toSubmodule.prodEquivOfIsCompl I'.toSubmodule h'
      obtain ⟨⟨i, j⟩, rfl⟩ := E.surjective x
      change ⁅(i : A) + (j : A), (y : A)⁆ = (⁅(E.symm (E (i, j))).1, y⁆ : I)
      rw [E.symm_apply_apply, add_lie]
      have h0 : ⁅(j : A), (y : A)⁆ = 0 :=
        (LieSubmodule.mem_bot _).mp (h.symm.disjoint.le_bot
          (LieSubmodule.lie_le_inf _ _ (LieSubmodule.lie_mem_lie j.property y.property)))
      rw [h0, add_zero]
      rfl
    let S : LieIdeal ℝ A :=
      { R.toSubmodule.map I.incl.toLinearMap with
        lie_mem := by
          rintro x _ ⟨y, hy, rfl⟩
          exact ⟨⁅e x, y⁆, R.lie_mem hy, (hleft x y).symm⟩ }
    let F : S →ₗ⁅ℝ⁆ R :=
      { toLinearMap := (e.comp S.incl).toLinearMap.codRestrict R.toSubmodule (by
          rintro ⟨x, ⟨y, hy, rfl⟩⟩
          change e (y : A) ∈ R
          rwa [he])
        map_lie' := by
          intro x y
          exact Subtype.ext (e.map_lie (x : A) (y : A)) }
    have hF : Function.Injective F := by
      rintro ⟨x, ⟨a, ha, rfl⟩⟩ ⟨y, ⟨b, hb, rfl⟩⟩ hab
      have hp : e (a : A) = e (b : A) := congrArg Subtype.val hab
      rw [he, he] at hp
      subst b
      rfl
    let _ : IsSolvable S := hF.lieAlgebra_isSolvable (f := F)
    have hS : S = ⊥ := HasTrivialRadical.eq_bot_of_isSolvable S
    apply eq_bot_iff.mpr
    intro x hx
    have hx' : (x : A) ∈ S := ⟨x, hx, rfl⟩
    rw [hS, LieSubmodule.mem_bot] at hx'
    exact (LieSubmodule.mem_bot x).mpr (Subtype.ext hx')
  let _ : HasTrivialRadical ℝ J := ideal_trivial J K hcomp
  let _ : HasTrivialRadical ℝ K := ideal_trivial K J hcomp.symm
  have hJ (j : J) (m : M) : ⁅(j : A), m⁆ = 0 :=
    LinearMap.congr_fun (LieHom.mem_ker.mp j.property) m
  have hDj (j : J) : D (j : A) = 0 := by
    let f : J →ₗ[ℝ] M := D.toLinearMap.comp J.incl.toLinearMap
    have h : (⁅(⊤ : LieIdeal ℝ J), (⊤ : LieIdeal ℝ J)⁆ : LieIdeal ℝ J).toSubmodule ≤ f.ker := by
      rw [LieSubmodule.lieIdeal_oper_eq_linear_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨x, y, rfl⟩
      change D ⁅((x : J) : A), ((y : J) : A)⁆ = 0
      rw [D.apply_lie_eq_sub, hJ, hJ, sub_zero]
    rw [semisimple_perfect] at h
    exact h (Submodule.mem_top (x := j))
  let _ : LieRingModule K M := LieRingModule.compLieHom M K.incl
  let _ : LieModule ℝ K M := LieModule.compLieHom M K.incl
  have hco : ∀ x : A, ∃ j : J, ∃ k : K, (j : A) + (k : A) = x := by
    intro x
    have hx : x ∈ J ⊔ K := hcomp.sup_eq_top ▸ LieSubmodule.mem_top _
    obtain ⟨j, hj, k, hk, he⟩ := (LieSubmodule.mem_sup J K x).mp hx
    exact ⟨⟨j, hj⟩, ⟨k, hk⟩, he⟩
  have hfaith : Function.Injective (toEnd ℝ K M) := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro k hk
    have hk' : (k : A) ∈ J := hk
    exact (Submodule.mem_bot ℝ).mpr (Subtype.ext ((LieSubmodule.mem_bot _).mp
      (hcomp.disjoint.le_bot (show (k : A) ∈ J ⊓ K from ⟨hk', k.property⟩))))
  have hKir (N : LieSubmodule ℝ K M) : N = ⊥ ∨ N = ⊤ := by
    let N' : LieSubmodule ℝ A M :=
      { N.toSubmodule with
        lie_mem := by
          intro x y hy
          obtain ⟨j, k, rfl⟩ := hco x
          rw [add_lie, hJ, zero_add]
          exact N.lie_mem (x := k) hy }
    rcases hirr N' with h | h
    · left
      apply LieSubmodule.toSubmodule_injective
      exact congrArg (fun L : LieSubmodule ℝ A M => L.toSubmodule) h
    · right
      apply LieSubmodule.toSubmodule_injective
      exact congrArg (fun L : LieSubmodule ℝ A M => L.toSubmodule) h
  let Dk : LieDerivation ℝ K M := ⟨D.toLinearMap.comp K.incl.toLinearMap,
    fun x y => D.apply_lie_eq_sub (x : A) (y : A)⟩
  obtain ⟨m, hm⟩ := inner_of_faithful_irreducible hfaith hKir Dk
  refine ⟨m, fun x => ?_⟩
  obtain ⟨j, k, rfl⟩ := hco x
  rw [map_add, add_lie, hDj, hJ, zero_add, zero_add]
  exact hm k

/-- The first Whitehead lemma, reducing a general module to the irreducible case. -/
private theorem whitehead_one [HasTrivialRadical ℝ A]
    {N : Type*} [AddCommGroup N] [Module ℝ N] [LieRingModule A N] [LieModule ℝ A N]
    [FiniteDimensional ℝ N] (D : LieDerivation ℝ A N) : ∃ m : N, ∀ x : A, D x = ⁅x, m⁆ := by
  by_cases h : ∀ W : LieSubmodule ℝ A N, W = ⊥ ∨ W = ⊤
  · exact inner_of_irreducible h D
  push Not at h
  obtain ⟨W, hW0, hW1⟩ := h
  let q := LieSubmodule.Quotient.mk' W
  let Eq : LieDerivation ℝ A (N ⧸ W) :=
    ⟨q.toLinearMap.comp D.toLinearMap, fun x y => by
      change q (D ⁅x, y⁆) = _
      rw [D.apply_lie_eq_sub, map_sub, q.map_lie, q.map_lie]
      rfl⟩
  obtain ⟨mq, hmq⟩ := whitehead_one Eq
  obtain ⟨m, hm⟩ := (LieSubmodule.Quotient.surjective_mk' W) mq
  let E := D - LieDerivation.inner ℝ A N m
  have hE (a : A) : E a ∈ W := by
    apply (LieSubmodule.Quotient.mk_eq_zero W).mp
    change q (D a - ⁅a, m⁆) = 0
    rw [map_sub, q.map_lie, hm]
    exact sub_eq_zero.mpr (hmq a)
  let Ew : LieDerivation ℝ A W :=
    ⟨E.toLinearMap.codRestrict W.toSubmodule hE,
      fun x y => Subtype.ext (E.apply_lie_eq_sub x y)⟩
  obtain ⟨w, hw⟩ := whitehead_one Ew
  refine ⟨m + w, fun x => ?_⟩
  have hx : D x - ⁅x, m⁆ = ⁅x, (w : N)⁆ := congrArg Subtype.val (hw x)
  rw [lie_add, add_comm]
  exact sub_eq_iff_eq_add.mp hx
termination_by finrank ℝ N
decreasing_by
  · have hm : Nontrivial W.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr
      (fun h => hW0 (LieSubmodule.toSubmodule_injective h))
    have hpos : 0 < finrank ℝ W := Module.finrank_pos_iff.mpr hm
    have hd := W.toSubmodule.finrank_quotient_add_finrank
    change finrank ℝ (N ⧸ W) + finrank ℝ W = finrank ℝ N at hd
    omega
  · change finrank ℝ W.toSubmodule < finrank ℝ N
    rw [← finrank_top ℝ N]
    exact Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr
      (fun h => hW1 (LieSubmodule.toSubmodule_injective h)))

/-- The derived ideal of an algebra with central radical is a semisimple complement
of the center. Nondegeneracy of the quotient Killing form splits the central extension. -/
private theorem derived_complement [HasCentralRadical ℝ A] :
    let S := ⁅(⊤ : LieIdeal ℝ A), (⊤ : LieIdeal ℝ A)⁆
    HasTrivialRadical ℝ S ∧ IsCompl S.toSubmodule (center ℝ A).toSubmodule := by
  classical
  let C := center ℝ A
  let Q := A ⧸ C
  let q := idealQuotient C
  let _ : HasTrivialRadical ℝ Q := quotient_center_semisimple
  let S := ⁅(⊤ : LieIdeal ℝ A), (⊤ : LieIdeal ℝ A)⁆
  have hqtop : S.map q = ⊤ := by
    have hs := idealQuotient_surjective C
    have ht : (⊤ : LieIdeal ℝ A).map q = ⊤ := by
      rw [← q.idealRange_eq_map, q.idealRange_eq_top_of_surjective hs]
    change (⁅(⊤ : LieIdeal ℝ A), (⊤ : LieIdeal ℝ A)⁆ : LieIdeal ℝ A).map q = ⊤
    rw [LieIdeal.map_bracket_eq (f := q) hs, ht, semisimple_perfect]
  have hdisj : Disjoint S C := by
    obtain ⟨b, hb'⟩ := q.toLinearMap.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr (idealQuotient_surjective C))
    have hb (x : Q) : q (b x) = x := LinearMap.congr_fun hb' x
    -- Test central commutators against the trace pairing on the quotient.
    -- For each linear functional on the center the defect of the section is an
    -- alternating cocycle; its adjoint for the Killing form is a derivation.
    let h : A →ₗ[ℝ] A := LinearMap.id - b.comp q.toLinearMap
    have hh (x : A) : h x ∈ C := by
      rw [← idealQuotient_ker C, LieHom.mem_ker]
      change q (x - b (q x)) = 0
      rw [map_sub, hb, sub_self]
    let hc : A →ₗ[ℝ] C := h.codRestrict C.toSubmodule hh
    have hhc (x : A) : (hc x : A) = x - b (q x) := rfl
    have hcz (x : C) : hc (x : A) = x := by
      apply Subtype.ext
      have hq0 : q (x : A) = 0 := LieHom.mem_ker.mp (by rw [idealQuotient_ker]; exact x.property)
      simp only [hhc, hq0, map_zero, sub_zero]
    have hb_h (x : A) : b (q x) = x - (hc x : A) := by rw [hhc]; abel
    have hbr (x y : A) : ⁅b (q x), b (q y)⁆ = ⁅x, y⁆ := by
      rw [hb_h, hb_h, sub_lie, lie_sub, lie_sub]
      have h₁ := (mem_maxTrivSubmodule ℝ A A _).mp (hc x).property
      have h₂ := (mem_maxTrivSubmodule ℝ A A _).mp (hc y).property
      rw [h₂, ← lie_skew (hc x : A) y, h₁, ← lie_skew (hc x : A) (hc y : A), h₁]
      simp
    rw [disjoint_iff_inf_le]
    intro x hx
    have hz : x ∈ C := hx.2
    suffices hzero : ∀ φ : Module.Dual ℝ C, φ ⟨x, hz⟩ = 0 by
      rw [LieSubmodule.mem_bot]
      exact congrArg Subtype.val (LinearMap.eval_separatingLeft (K := ℝ) (V := C) ⟨x, hz⟩ hzero)
    intro φ
    let g : A →ₗ[ℝ] ℝ := φ.comp hc
    let ω : LinearMap.BilinForm ℝ Q :=
      ((ad ℝ A).toLinearMap.compl₁₂ b b).compr₂ g
    have hω (a b' : Q) : ω a b' = g ⁅b a, b b'⁆ := rfl
    let B := killingForm ℝ Q
    let e := B.toDual (IsKilling.killingForm_nondegenerate ℝ Q)
    let D₀ : Q →ₗ[ℝ] Q := e.symm.toLinearMap.comp ω
    have hD (a b' : Q) : B (D₀ a) b' = ω a b' := by
      change (e (e.symm (ω a))) b' = ω a b'
      rw [e.apply_symm_apply]
    have hJac (a b' c : Q) : ω ⁅a, b'⁆ c = ω a ⁅b', c⁆ - ω b' ⁅a, c⁆ := by
      have hab (u v w : Q) : ⁅b ⁅u, v⁆, b w⁆ = ⁅⁅b u, b v⁆, b w⁆ := by
        rw [← hbr ⁅b u, b v⁆ (b w), q.map_lie, hb, hb, hb]
      rw [hω, hω, hω, hab, lie_lie, map_sub]
      have he (u v w : Q) : ⁅b u, b ⁅v, w⁆⁆ = ⁅b u, ⁅b v, b w⁆⁆ := by
        rw [← lie_skew (b u), hab, lie_skew]
      rw [he, he]
    let D : LieDerivation ℝ Q Q :=
      ⟨D₀, fun a b' => by
        change D₀ ⁅a, b'⁆ = ⁅a, D₀ b'⁆ - ⁅b', D₀ a⁆
        apply sub_eq_zero.mp
        apply (IsKilling.killingForm_nondegenerate ℝ Q).1
        intro c
        simp only [map_sub, LinearMap.sub_apply]
        change B (D₀ ⁅a, b'⁆) c -
          (B ⁅a, D₀ b'⁆ c - B ⁅b', D₀ a⁆ c) = 0
        have hi (u v w : Q) : B ⁅u, v⁆ w = - B v ⁅u, w⁆ := traceForm_apply_lie_apply' ℝ Q Q u v w
        rw [hi, hi, hD, hD, hD, hJac]
        abel⟩
    obtain ⟨z, hz'⟩ := LieDerivation.IsKilling.exists_eq_ad D
    let r : A →ₗ[ℝ] ℝ := g - (B z).comp q.toLinearMap
    have hr : S.toSubmodule ≤ r.ker := by
      change (⁅(⊤ : LieIdeal ℝ A), (⊤ : LieIdeal ℝ A)⁆ : LieIdeal ℝ A).toSubmodule ≤ r.ker
      rw [LieSubmodule.lieIdeal_oper_eq_linear_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨a', b', rfl⟩
      let a : A := a'
      let b₁ : A := b'
      change g ⁅a, b₁⁆ - B z (q ⁅a, b₁⁆) = 0
      rw [q.map_lie, ← traceForm_apply_lie_apply, ← hbr a b₁, ← hω, ← hD]
      have hd : D₀ (q a) = ⁅z, q a⁆ := by
        change D (q a) = _
        rw [← hz']
        exact lie_skew z (q a)
      rw [hd, sub_self]
    have hx' : r x = 0 := hr hx.1
    have hqx : q x = 0 := LieHom.mem_ker.mp (by rwa [idealQuotient_ker])
    change φ (hc x) - B z (q x) = 0 at hx'
    rw [hqx, map_zero, sub_zero] at hx'
    exact hcz ⟨x, hz⟩ ▸ hx'
  let f : S →ₗ⁅ℝ⁆ Q := q.comp S.incl
  have hfinj : Function.Injective f := by
    apply (LinearMap.ker_eq_bot (f := f.toLinearMap)).mp
    apply eq_bot_iff.mpr
    intro s hs
    have hs' : (s : A) ∈ q.ker := hs
    rw [idealQuotient_ker] at hs'
    exact (Submodule.mem_bot ℝ).mpr (Subtype.ext ((LieSubmodule.mem_bot _).mp
      (hdisj.le_bot (show (s : A) ∈ S ⊓ C from ⟨s.property, hs'⟩))))
  have hfsurj : Function.Surjective f := by
    intro x
    have hx : x ∈ S.map q := hqtop ▸ LieSubmodule.mem_top _
    exact LieIdeal.mem_map_of_surjective (idealQuotient_surjective C) hx
  have hS : HasTrivialRadical ℝ S := by
    apply hasTrivialRadical_of_no_solvable_ideals
    intro I hI
    let g : I →ₗ⁅ℝ⁆ Q := f.comp I.incl
    have h0 : I = ⊥ := by
      have hmap : IsSolvable (I.map f) := by
        let g' : I →ₗ⁅ℝ⁆ I.map f :=
          { toLinearMap := g.toLinearMap.codRestrict _ (fun x => LieIdeal.mem_map x.property)
            map_lie' := by intro x y; exact Subtype.ext (g.map_lie x y) }
        apply Function.Surjective.lieAlgebra_isSolvable (f := g')
        intro y
        obtain ⟨x, he⟩ := LieIdeal.mem_map_of_surjective hfsurj y.property
        exact ⟨x, Subtype.ext he⟩
      have hz : I.map f = ⊥ := HasTrivialRadical.eq_bot_of_isSolvable _
      exact LieIdeal.bot_of_map_eq_bot hfinj hz
    exact h0
  refine ⟨hS, ⟨LieSubmodule.disjoint_toSubmodule.mpr hdisj, codisjoint_iff.mpr ?_⟩⟩
  apply eq_top_iff.mpr
  intro x _
  obtain ⟨s, hs⟩ := hfsurj (q x)
  have hxc : x - (s : A) ∈ C := by
    rw [← idealQuotient_ker C, LieHom.mem_ker, map_sub]
    change q x - f s = 0
    rw [hs, sub_self]
  exact Submodule.mem_sup.mpr ⟨s, s.property, _, hxc, add_sub_cancel _ _⟩

/-- A projection onto a trivial submodule of a semisimple Lie algebra can be
corrected on the quotient to make it annihilate the Lie action. -/
private theorem invariant_projection [HasTrivialRadical ℝ A]
    (Z : LieSubmodule ℝ A M) (hZ : ∀ (a : A) (z : Z), ⁅a, (z : M)⁆ = 0)
    (p : M →ₗ[ℝ] Z) (hp : ∀ z : Z, p (z : M) = z) :
    ∃ s : M →ₗ[ℝ] Z, (∀ z : Z, s (z : M) = z) ∧ ∀ (a : A) (m : M), s ⁅a, m⁆ = 0 := by
  classical
  let W := M ⧸ Z
  let π := LieSubmodule.Quotient.mk' Z
  have hp_lie (a : A) (m : M) : (⁅a, π m⁆ : W) = π ⁅a, m⁆ := (π.map_lie a m).symm
  -- Apply Whitehead to each coordinate of the projection onto Z.
  let b := finBasis ℝ Z
  let l (i : Fin (finrank ℝ Z)) : M →ₗ[ℝ] ℝ := (b.coord i).comp p
  let ρ := toEnd ℝ A M
  let lin (i : Fin (finrank ℝ Z)) (x : A) : Module.Dual ℝ W :=
    Z.toSubmodule.liftQ ((l i).comp (ρ x)) (fun m hm => by
      change l i ⁅x, m⁆ = 0
      rw [hZ x ⟨m, hm⟩, map_zero])
  have hlin (i : Fin (finrank ℝ Z)) (x : A) (m : M) : lin i x (π m) = l i ⁅x, m⁆ := rfl
  let D (i : Fin (finrank ℝ Z)) : LieDerivation ℝ A (Module.Dual ℝ W) :=
    { toFun := lin i
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro w
        obtain ⟨m, rfl⟩ := (LieSubmodule.Quotient.surjective_mk' Z) w
        change l i ⁅x + y, m⁆ = lin i x (π m) + lin i y (π m)
        rw [add_lie, map_add, hlin, hlin]
      map_smul' := by
        intro c x
        apply LinearMap.ext
        intro w
        obtain ⟨m, rfl⟩ := (LieSubmodule.Quotient.surjective_mk' Z) w
        change l i ⁅c • x, m⁆ = c • lin i x (π m)
        rw [smul_lie, map_smul, hlin]
      leibniz' := by
        intro x y
        apply LinearMap.ext
        intro w
        obtain ⟨m, rfl⟩ := (LieSubmodule.Quotient.surjective_mk' Z) w
        change lin i ⁅x, y⁆ (π m) = (⁅x, lin i y⁆ - ⁅y, lin i x⁆) (π m)
        rw [LinearMap.sub_apply, Module.Dual.lie_apply, Module.Dual.lie_apply,
          hp_lie, hp_lie, hlin, hlin, hlin]
        change l i ⁅⁅x, y⁆, m⁆ = -l i ⁅y, ⁅x, m⁆⁆ - -l i ⁅x, ⁅y, m⁆⁆
        rw [lie_lie, map_sub]
        abel }
  choose d hd using fun i => whitehead_one (D i)
  let s : M →ₗ[ℝ] Z := ∑ i, ((l i) + (d i).comp π.toLinearMap).smulRight (b i)
  refine ⟨s, ?_, ?_⟩
  · intro z
    change (∑ i, ((l i) + (d i).comp π.toLinearMap).smulRight (b i)) (z : M) = z
    have hz : π (z : M) = 0 := (LieSubmodule.Quotient.mk_eq_zero Z).mpr z.property
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.add_apply,
      LinearMap.comp_apply, LieModuleHom.coe_toLinearMap, hz, map_zero, add_zero, l, hp, Basis.coord_apply]
    exact b.sum_repr z
  · intro a m
    have hz (i : Fin (finrank ℝ Z)) : l i ⁅a, m⁆ + d i (π ⁅a, m⁆) = 0 := by
      have he := LinearMap.congr_fun (hd i a) (π m)
      change lin i a (π m) = ⁅a, d i⁆ (π m) at he
      rw [hlin, Module.Dual.lie_apply, hp_lie] at he
      change l i ⁅a, m⁆ = -d i (π ⁅a, m⁆) at he
      rw [he, neg_add_cancel]
    simp only [s, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.add_apply,
      LinearMap.comp_apply, LieModuleHom.coe_toLinearMap, hz, zero_smul, Finset.sum_const_zero]

/-- A Cartan bracket span complementary to a trivial subspace is invariant.
The derived ideal acts through its commutator summand, and the center commutes
with the Cartan action. -/
private theorem stable_of_cartan_span [HasCentralRadical ℝ A] (T : LieSubalgebra ℝ A)
    (Z : Submodule ℝ M) (hZ : ∀ (x : A) (z : M), z ∈ Z → ⁅x, z⁆ = 0)
    (hV : IsCompl (lowerCentralSeries ℝ T M 1).toSubmodule Z) :
    ∀ (x : A) (v : M), v ∈ lowerCentralSeries ℝ T M 1 →
      ⁅x, v⁆ ∈ lowerCentralSeries ℝ T M 1 := by
  let S : LieIdeal ℝ A := ⁅(⊤ : LieIdeal ℝ A), (⊤ : LieIdeal ℝ A)⁆
  have hS : HasTrivialRadical ℝ S ∧ IsCompl S.toSubmodule (center ℝ A).toSubmodule :=
    derived_complement
  let _ : HasTrivialRadical ℝ S := hS.1
  let _ : LieRingModule S M := LieRingModule.compLieHom M S.incl
  let _ : LieModule ℝ S M := LieModule.compLieHom M S.incl
  let K := maxTrivSubmodule ℝ S M
  let F := ⁅S, (⊤ : LieSubmodule ℝ A M)⁆
  let V := (lowerCentralSeries ℝ T M 1).toSubmodule
  have hK {m : M} (hm : m ∈ K) (x : A) : ⁅x, m⁆ ∈ K := by
    apply (mem_maxTrivSubmodule ℝ S M _).mpr
    intro s
    change ⁅(s : A), ⁅x, m⁆⁆ = 0
    have hs : ⁅(s : A), m⁆ = 0 := (mem_maxTrivSubmodule ℝ S M _).mp hm s
    rw [leibniz_lie, hs, lie_zero, add_zero]
    have hmem : ⁅(s : A), x⁆ ∈ S := by
      rw [← lie_skew]; exact S.neg_mem (S.lie_mem s.property)
    exact (mem_maxTrivSubmodule ℝ S M _).mp hm ⟨_, hmem⟩
  have hKF : IsCompl K.toSubmodule F.toSubmodule := by
    obtain ⟨J, hJ⟩ := Submodule.exists_isCompl K.toSubmodule
    obtain ⟨r, hrK, hrF⟩ := invariant_projection K
      (fun s z => (mem_maxTrivSubmodule ℝ S M _).mp z.property s)
      (K.toSubmodule.projectionOnto J hJ) (Submodule.projectionOnto_apply_left hJ)
    refine ⟨?_, codisjoint_iff.mpr ?_⟩
    · rw [Submodule.disjoint_def]
      intro x hxK hxF
      have h : F.toSubmodule ≤ r.ker := by
        change (⁅S, (⊤ : LieSubmodule ℝ A M)⁆).toSubmodule ≤ r.ker
        rw [LieSubmodule.lieIdeal_oper_eq_linear_span]
        apply Submodule.span_le.mpr
        rintro _ ⟨s, m, rfl⟩
        exact hrF s m
      exact congrArg Subtype.val ((hrK ⟨x, hxK⟩).symm.trans (h hxF))
    · apply eq_top_iff.mpr
      intro m _
      let _ : LieRingModule S F := LieRingModule.compLieHom F S.incl
      let _ : LieModule ℝ S F := LieModule.compLieHom F S.incl
      let D : LieDerivation ℝ S F :=
        { toFun := fun s => ⟨⁅(s : A), m⁆, LieSubmodule.lie_mem_lie s.property (LieSubmodule.mem_top _)⟩
          map_add' := fun s t => Subtype.ext (add_lie (s : A) (t : A) m)
          map_smul' := fun c s => Subtype.ext (smul_lie c (s : A) m)
          leibniz' := fun s t => Subtype.ext (lie_lie (s : A) (t : A) m) }
      obtain ⟨f, hf⟩ := whitehead_one D
      have hmem : m - (f : M) ∈ K := by
        apply (mem_maxTrivSubmodule ℝ S M _).mpr
        intro s
        change ⁅(s : A), m - (f : M)⁆ = 0
        rw [lie_sub, sub_eq_zero]
        exact congrArg Subtype.val (hf s)
      exact Submodule.mem_sup.mpr ⟨_, hmem, f, f.property, sub_add_cancel _ _⟩
  let p := K.toSubmodule.projection F.toSubmodule hKF
  have hp (x : A) (m : M) : p ⁅x, m⁆ = ⁅x, p m⁆ := by
    have hm : m ∈ K.toSubmodule ⊔ F.toSubmodule := hKF.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨k, hk, f, hf, rfl⟩ := Submodule.mem_sup.mp hm
    rw [lie_add, map_add, Submodule.projection_apply_of_mem_left hKF (hK hk x),
      Submodule.projection_apply_of_mem_right hKF (F.lie_mem hf), map_add,
      Submodule.projection_apply_of_mem_left hKF hk,
      Submodule.projection_apply_of_mem_right hKF hf, add_zero, add_zero]
  have hspan : V = Submodule.span ℝ {m : M | ∃ (t : T) (n : M), m = ⁅(t : A), n⁆} := by
    change (lowerCentralSeries ℝ T M 1).toSubmodule = _
    rw [show (1 : ℕ) = 0 + 1 by rfl, LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
      LieSubmodule.lieIdeal_oper_eq_linear_span]
    congr 1
    ext m
    constructor
    · rintro ⟨t, n, rfl⟩
      exact ⟨t, n, rfl⟩
    · rintro ⟨t, n, rfl⟩
      exact ⟨⟨t, trivial⟩, ⟨n, trivial⟩, rfl⟩
  have hpV : V ≤ V.comap p := by
    conv_lhs => rw [hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨t, n, rfl⟩
    change p ⁅(t : A), n⁆ ∈ V
    rw [hp, hspan]
    exact Submodule.subset_span ⟨t, p n, rfl⟩
  have hFV : F.toSubmodule ≤ V := by
    intro f hf
    have hf' : f ∈ V ⊔ Z := hV.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨v, hv, z, hz, rfl⟩ := Submodule.mem_sup.mp hf'
    have hzK : z ∈ K := (mem_maxTrivSubmodule ℝ S M _).mpr (fun s => hZ s z hz)
    have h := Submodule.projection_apply_of_mem_right hKF hf
    change p (v + z) = 0 at h
    rw [map_add, Submodule.projection_apply_of_mem_left hKF hzK] at h
    have hzV : z ∈ V := by
      rw [eq_neg_of_add_eq_zero_right h]
      exact V.neg_mem (hpV hv)
    rwa [Submodule.disjoint_def.mp hV.disjoint z hzV hz, add_zero]
  have hcenter (z : A) (hz : z ∈ center ℝ A) : V ≤ V.comap (toEnd ℝ A M z) := by
    conv_lhs => rw [hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨t, n, rfl⟩
    change ⁅z, ⁅(t : A), n⁆⁆ ∈ V
    have he : ⁅z, (t : A)⁆ = 0 := by
      rw [← lie_skew]; simp [(mem_maxTrivSubmodule ℝ A A z).mp hz (t : A)]
    rw [leibniz_lie, he, zero_lie, zero_add, hspan]
    exact Submodule.subset_span ⟨t, ⁅z, n⁆, rfl⟩
  intro x v hv
  have hx : x ∈ S.toSubmodule ⊔ (center ℝ A).toSubmodule := hS.2.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨s, hs, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  rw [add_lie]
  exact V.add_mem (hFV (LieSubmodule.lie_mem_lie hs (LieSubmodule.mem_top _))) (hcenter z hz hv)

end SemisimpleAction

end SpindlerCoordinates

open SpindlerCoordinates

/-- Corollary 2.25 of Oeh, with the coordinates determined by the specified
nilpotent ideal, complement, and compactly embedded Cartan subalgebra. -/
theorem solution {G : Type*} [LieRing G] [LieAlgebra ℝ G] [FiniteDimensional ℝ G]
    (ha : LieAdmissible (G := G)) (U : LieIdeal ℝ G) (hu : MaximalNilpotent U)
    (L : LieSubalgebra ℝ G) (hc : Complement U L)
    (TL : LieSubalgebra ℝ L) (ht : CompactCartan TL) :
    ∃ P : SpindlerPresentation (G := G), P.L = L ∧
      P.V = bracketSpan (TL.map L.incl).toSubmodule U.toSubmodule ∧
      ∀ v : P.V, (∀ x : L, x ∈ TL → ⁅(x : G), (v : G)⁆ = 0) → v = 0 := by
  let V := bracketSpan (TL.map L.incl).toSubmodule U.toSubmodule
  let Z := center ℝ G
  let VU := (LieModule.lowerCentralSeries ℝ TL U 1).toSubmodule
  let j : U →ₗ[ℝ] G := (LieSubmodule.incl U).toLinearMap
  obtain ⟨hmap, hcompl, hdisj, hsum⟩ := cartan_fitting_on_nilradical ha U hu L hc TL ht
  change V = VU.map j at hmap
  change IsCompl VU (Z.toSubmodule.comap j) at hcompl
  change Disjoint V Z.toSubmodule at hdisj
  change V ⊔ Z.toSubmodule = U.toSubmodule at hsum
  have hVU : V ≤ U.toSubmodule := hsum ▸ le_sup_left
  have hZU : Z.toSubmodule ≤ U.toSubmodule := hsum ▸ le_sup_right
  let hred : HasCentralRadical ℝ L := complement_reductive U hu L hc
  let _ : HasCentralRadical ℝ L := hred
  have hstable (x : L) (v : V) : ⁅(x : G), (v : G)⁆ ∈ V := by
    have hv : (v : G) ∈ VU.map j := hmap ▸ v.property
    obtain ⟨w, hw, he⟩ := Submodule.mem_map.mp hv
    rw [← he, hmap]
    refine Submodule.mem_map.mpr ⟨⁅x, w⁆, ?_, rfl⟩
    apply stable_of_cartan_span TL (Z.toSubmodule.comap j) _ hcompl x w hw
    intro y z hz
    exact Subtype.ext (bracket_center_right hz (y : G))
  let sumCoords : (V × Z × L) →ₗ[ℝ] G :=
    V.subtype.coprod (Z.toSubmodule.subtype.coprod L.toSubmodule.subtype)
  have hsumCoords (w : V × Z × L) : sumCoords w = (w.1 : G) + ((w.2.1 : G) + (w.2.2 : G)) := rfl
  have hb : Function.Bijective sumCoords := by
    constructor
    · apply (LinearMap.ker_eq_bot (f := sumCoords)).mp
      apply eq_bot_iff.mpr
      rintro ⟨v, z, l⟩ hx
      rw [LinearMap.mem_ker, hsumCoords, ← add_assoc] at hx
      change (v : G) + (z : G) + (l : G) = 0 at hx
      have hl : (l : G) ∈ U.toSubmodule := by
        rw [eq_neg_of_add_eq_zero_right hx]
        exact U.toSubmodule.neg_mem (U.toSubmodule.add_mem (hVU v.property) (hZU z.property))
      have hl0 : (l : G) = 0 := Submodule.disjoint_def.mp hc.disjoint _ hl l.property
      rw [hl0, add_zero] at hx
      have hz : (z : G) ∈ V := by
        rw [eq_neg_of_add_eq_zero_right hx]
        exact V.neg_mem v.property
      have hz0 : (z : G) = 0 := Submodule.disjoint_def.mp hdisj _ hz z.property
      rw [hz0, add_zero] at hx
      exact (Submodule.mem_bot ℝ).mpr
        (Prod.ext (Subtype.ext hx) (Prod.ext (Subtype.ext hz0) (Subtype.ext hl0)))
    · intro x
      have hx : x ∈ U.toSubmodule ⊔ L.toSubmodule := hc.sup_eq_top ▸ Submodule.mem_top
      obtain ⟨u, hu', l, hl, rfl⟩ := Submodule.mem_sup.mp hx
      have h : u ∈ V ⊔ Z.toSubmodule := hsum.symm ▸ hu'
      obtain ⟨v, hv, z, hz, rfl⟩ := Submodule.mem_sup.mp h
      exact ⟨(⟨v, hv⟩, ⟨z, hz⟩, ⟨l, hl⟩), (add_assoc v z l).symm⟩
  let e := LinearEquiv.ofBijective sumCoords hb
  have hUU := nilpotent_ideal_brackets_central ha U hu.1
  let P : SpindlerPresentation (G := G) :=
    { L := L
      V := V
      coordinates := e.symm
      reconstruct := fun x => (add_assoc _ _ _).trans (e.apply_symm_apply x)
      reductive := hred
      vv_central := fun v w => hUU (LieSubmodule.lie_mem_lie (hVU v.property) (hVU w.property))
      lv_stable := hstable }
  refine ⟨P, rfl, rfl, ?_⟩
  intro v hv
  have hz : (v : G) ∈ Z := centralizer_mod_center ha U hUU L hc TL ht (hVU v.property)
    (fun t => (hv t t.property).symm ▸ Z.zero_mem)
  exact Subtype.ext (Submodule.disjoint_def.mp hdisj _ v.property hz)
