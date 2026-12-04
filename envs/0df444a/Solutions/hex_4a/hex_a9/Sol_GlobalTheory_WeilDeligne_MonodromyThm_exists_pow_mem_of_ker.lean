-- Prove2me | solution 1 for GlobalTheory.WeilDeligne.MonodromyThm.exists_pow_mem_of_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T07:22:04.508597+00:00
-- url     : https://prove2.me/submissions/77c14394-8d6a-4d55-80e0-aba88998d4c5

import Mathlib
import Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_27.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfMapEq
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneParamMonodromyEqZeroIff
import Theorems.hex_0d.hex_23.Thm_GlobalTheory_WeilDeligne_MonodromyThm_exists_pow_mem_of_wild
import Theorems.hex_fe.hex_23.Thm_GlobalTheory_WeilDeligne_MonodromyThm_exists_zpow_of_tameGen
import Theorems.hex_29.hex_a8.Thm_Formalism_BasicNotions_HNeZero_ne_one
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_50.hex_30.Thm_GlobalTheory_IsKroneckerChar_ne_one
import Theorems.hex_78.hex_97.Thm_GlobalTheory_MemTame_exists_tameGenAt
import Theorems.hex_36.hex_6a.Thm_GlobalTheory_TameCharUnique_eq_zero_of_wild
import Theorems.hex_da.hex_e5.Thm_GlobalTheory_TameInertiaGen_exists_tameGenAt
import Theorems.hex_44.hex_c8.Thm_GlobalTheory_WeilDeligne_compactSpace_Ine
import Theorems.hex_15.hex_9b.Thm_ReciprocityTheory_Gal_Ine_le_Dec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module IsNilpotent
open GlobalTheory GlobalTheory.WeilDeligne
open GlobalTheory.WeilDeligne.MonodromyThm
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
variable {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
variable {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.WeilDeligne.MonodromyThm
theorem _root_.solution (h : IsPlaceOver A w) (hl : ((l : ℕ) : 𝓞 E) ∉ w.asIdeal)
    {t : Ine (F := E) A →* Multiplicative ℤ_[l]} (ht : IsTameChar t) {σ : Ine (F := E) A}
    (hσ : t σ = 1) (V : Subgroup (Ine (F := E) A)) [V.Normal]
    (hV : IsOpen (V : Set (Ine (F := E) A))) : ∃ m : ℕ, ¬ l ∣ m ∧ σ ^ m ∈ V := by
  have hp : l.Prime := Fact.out
  have := compactSpace_Ine (E := E) A
  obtain ⟨g, hγ⟩ : ∃ g : Ine (F := E) A, Formalism.BasicNotions.TameGenAt A (g : G E Ω) := by
    obtain ⟨γ, hγ⟩ := GlobalTheory.TameInertiaGen.exists_tameGenAt E Ω w A h
    exact ⟨⟨γ, hγ.1⟩, hγ⟩
  set P := (Wild E A).subgroupOf (Ine (F := E) A)
  have hP : P.Normal := ⟨fun x hx y => conj_mem_Wild (Ine_le_Dec A y.2) hx⟩

  let T : ℕ → Subgroup (Ine (F := E) A) := fun a =>
    (Ideal.span {(l : ℤ_[l]) ^ a}).toAddSubgroup.toSubgroup.comap t
  have hT : ∀ a x, x ∈ T a ↔ (l : ℤ_[l]) ^ a ∣ (t x).toAdd := fun a x => Ideal.mem_span_singleton
  have hTo : ∀ a, IsOpen (T a : Set (Ine (F := E) A)) := fun a => by
    have : (T a : Set (Ine (F := E) A)) =
        (fun x => (t x).toAdd) ⁻¹' Metric.closedBall 0 ((l : ℝ) ^ (-a : ℤ)) := by
      ext x
      rw [SetLike.mem_coe, hT, Set.mem_preimage, mem_closedBall_zero_iff,
        PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
    rw [this]
    exact (IsUltrametricDist.isOpen_closedBall _
      (zpow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero))).preimage (continuous_toAdd.comp ht.1)
  have hPT : ∀ a, P ≤ T a := fun a x hx => by
    rw [hT, GlobalTheory.TameCharUnique.eq_zero_of_wild h hl t ht.1 x hx]; exact dvd_zero _
  have hu : IsUnit (t g).toAdd := by
    obtain ⟨σ₀, h0⟩ := ht.2 (Multiplicative.ofAdd 1)
    obtain ⟨k, hk⟩ := exists_zpow_of_tameGen hγ (T 1) (hTo 1) (hPT 1) σ₀
    rw [hT, map_mul, map_inv, map_zpow, h0, toAdd_mul, toAdd_inv, toAdd_zpow, toAdd_ofAdd,
      pow_one, zsmul_eq_mul] at hk
    by_contra hn
    have h1 : (l : ℤ_[l]) ∣ (t g).toAdd := (PadicInt.norm_lt_one_iff_dvd _).mp
      (lt_of_le_of_ne (PadicInt.norm_le_one _) (mt PadicInt.isUnit_iff.mpr hn))
    have h2 := dvd_add (h1.mul_left k) hk
    rw [add_neg_cancel_left] at h2
    exact PadicInt.irreducible_p.not_isUnit (isUnit_of_dvd_one h2)
  have hPV : IsOpen ((P ⊔ V : Subgroup _) : Set (Ine (F := E) A)) :=
    Subgroup.isOpen_mono le_sup_right hV
  have : Finite (Ine (F := E) A ⧸ (P ⊔ V)) := Subgroup.quotient_finite_of_isOpen _ hPV
  obtain ⟨a, m, hm, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Subgroup.index_ne_zero_of_finite (H := P ⊔ V)) l hp.ne_one
  obtain ⟨k, hk⟩ := exists_zpow_of_tameGen hγ ((P ⊔ V) ⊓ T a) (hPV.inter (hTo a))
    (le_inf le_sup_left (hPT a)) σ
  obtain ⟨hk1, hk2⟩ := Subgroup.mem_inf.mp hk
  rw [hT, map_mul, map_inv, map_zpow, hσ, mul_one, toAdd_inv, toAdd_zpow,
    zsmul_eq_mul, dvd_neg, hu.dvd_mul_right, ← Ideal.mem_span_singleton,
    ← PadicInt.norm_le_pow_iff_mem_span_pow, PadicInt.norm_int_le_pow_iff_dvd] at hk2
  obtain ⟨c, rfl⟩ := hk2
  have h3 : σ ^ m ∈ P ⊔ V := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← QuotientGroup.eq.mpr hk1,
      QuotientGroup.mk_zpow, ← zpow_natCast, ← zpow_mul, mul_right_comm, zpow_mul]
    have : (l : ℤ) ^ a * m = ((P ⊔ V).index : ℕ) := by rw [e]; push_cast; rfl
    rw [this, zpow_natCast, ← QuotientGroup.mk_pow,
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.pow_index_mem (P ⊔ V) g), one_zpow]
  obtain ⟨p, hp', v, hv, e'⟩ := Subgroup.mem_sup_of_normal_right.mp h3
  obtain ⟨U, hU, hUV⟩ := isOpen_induced_iff.1 hV
  obtain ⟨m', hm', h4⟩ := exists_pow_mem_of_wild h hl hp' (V := U)
    (hU.mem_nhds (show (1 : Ine (F := E) A) ∈ Subtype.val ⁻¹' U by rw [hUV]; exact V.one_mem))
  have h5 : p ^ m' ∈ V := by rw [← SetLike.mem_coe, ← hUV]; exact h4
  refine ⟨m * m', fun H => (hp.dvd_mul.mp H).elim hm hm', ?_⟩
  rw [← QuotientGroup.eq_one_iff, pow_mul, ← e', QuotientGroup.mk_pow, QuotientGroup.mk_mul,
    (QuotientGroup.eq_one_iff v).mpr hv, mul_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  exact h5
end GlobalTheory.WeilDeligne.MonodromyThm
