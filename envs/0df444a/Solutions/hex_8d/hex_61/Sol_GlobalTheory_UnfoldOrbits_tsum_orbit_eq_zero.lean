-- Prove2me | solution 1 for GlobalTheory.UnfoldOrbits.tsum_orbit_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:41:18.752792+00:00
-- url     : https://prove2.me/submissions/673629d8-b107-42fa-a8aa-a862b0258dcc

import Mathlib
import Definitions.hex_c0.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldIntegralFundamentalDomain
import Theorems.hex_8d.hex_cb.Thm_GlobalTheory_UnfoldOrbits_setIntegral_smul_set
import Theorems.hex_42.hex_a8.Thm_GlobalTheory_UnfoldOrbits_setLIntegral_smul_set
import Theorems.hex_6a.hex_bf.Thm_GlobalTheory_UnfoldOrbits_tsum_setLIntegral_enorm_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Pointwise
open GlobalTheory GlobalTheory.UnfoldOrbits
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
namespace GlobalTheory.UnfoldOrbits
theorem _root_.solution (Γ : Subgroup G) [Countable Γ] (μ : Measure G) [μ.IsMulLeftInvariant]
    (𝓕 : Set G) {Q : Type} [Countable Q]
    (act : Q → Γ → Q) (T : Q → G → ℂ) (f : G → ℂ)
    (h𝓕 : IsFundamentalDomain Γ 𝓕 μ) (h1 : ∀ q, act q 1 = q)
    (hm : ∀ q a b, act (act q a) b = act q (a * b))
    (hT : ∀ q (δ : Γ) x, T q ((δ : G) * x) = T (act q δ) x) (hTm : ∀ q, AEStronglyMeasurable (T q) μ)
    (hf : ∀ δ ∈ Γ, ∀ x, f (δ * x) = f x) (hfm : AEStronglyMeasurable f μ)
    (hfin : ∫⁻ x in 𝓕, ‖f x‖ₑ * ∑' q, ‖T q x‖ₑ ∂μ ≠ ⊤)
    (hvan : ∀ q (S : Subgroup G), (∀ g, g ∈ S ↔ ∃ hg : g ∈ Γ, act q ⟨g, hg⟩ = q) →
      ∀ D : Set G, IsFundamentalDomain S D μ →
      IntegrableOn (fun x => f x * T q x) D μ → ∫ x in D, f x * T q x ∂μ = 0)
    (q₀ : Q) :
    ∑' q : ({q | ∃ γ, act q₀ γ = q} : Set Q), ∫ x in 𝓕, f x * T q x ∂μ = 0 := by
  classical
  set O : Set Q := {q | ∃ γ, act q₀ γ = q} with hO
  choose γ hγ using (fun q : O => q.2)

  obtain ⟨S, hS⟩ : ∃ S : Subgroup G, ∀ g, g ∈ S ↔ ∃ hg : g ∈ Γ, act q₀ ⟨g, hg⟩ = q₀ := by
    refine ⟨{ carrier := {g | ∃ hg : g ∈ Γ, act q₀ ⟨g, hg⟩ = q₀}
              one_mem' := ⟨Γ.one_mem, h1 q₀⟩
              mul_mem' := ?_
              inv_mem' := ?_ }, fun g => Iff.rfl⟩
    · rintro a b ⟨ha, hqa⟩ ⟨hb, hqb⟩
      refine ⟨Γ.mul_mem ha hb, ?_⟩
      have : (⟨a * b, Γ.mul_mem ha hb⟩ : Γ) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
      rw [this, ← hm, hqa, hqb]
    · rintro a ⟨ha, hqa⟩
      refine ⟨Γ.inv_mem ha, ?_⟩
      have : (⟨a⁻¹, Γ.inv_mem ha⟩ : Γ) = (⟨a, ha⟩ : Γ)⁻¹ := rfl
      rw [this]
      conv_lhs => rw [← hqa]
      rw [hm, mul_inv_cancel, h1]
  set D : Set G := ⋃ q : O, (γ q : G) • 𝓕 with hD_def
  have hγinj : Function.Injective γ := fun q q' h => Subtype.ext (by rw [← hγ q, ← hγ q', h])
  have hmeas : ∀ q : O, NullMeasurableSet ((γ q : G) • 𝓕) μ := fun q => h𝓕.nullMeasurableSet_smul (γ q)
  have hdisj : Pairwise (Function.onFun (AEDisjoint μ) fun q : O => (γ q : G) • 𝓕) :=
    fun q q' hne => h𝓕.aedisjoint (hγinj.ne hne)
  have hpt : ∀ (q : O) x, f ((γ q : G) * x) * T q₀ ((γ q : G) * x) = f x * T q x := by
    intro q x
    rw [hf _ (γ q).2, hT, hγ]
  have hchange : ∀ q : O, ∫ x in (γ q : G) • 𝓕, f x * T q₀ x ∂μ = ∫ x in 𝓕, f x * T q x ∂μ := by
    intro q
    rw [setIntegral_smul_set]
    simp only [hpt]
  have hlchange : ∀ q : O,
      ∫⁻ x in (γ q : G) • 𝓕, ‖f x * T q₀ x‖ₑ ∂μ = ∫⁻ x in 𝓕, ‖f x * T q x‖ₑ ∂μ := by
    intro q
    rw [setLIntegral_smul_set]
    simp only [hpt]
  have hint : IntegrableOn (fun x => f x * T q₀ x) D μ := by
    refine ⟨(hfm.mul (hTm q₀)).restrict, ?_⟩
    show ∫⁻ x in D, ‖f x * T q₀ x‖ₑ ∂μ < ⊤
    rw [hD_def, lintegral_iUnion₀ hmeas hdisj]
    simp only [hlchange]
    calc ∑' q : O, ∫⁻ x in 𝓕, ‖f x * T q x‖ₑ ∂μ
        ≤ ∑' q : Q, ∫⁻ x in 𝓕, ‖f x * T q x‖ₑ ∂μ :=
          ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _
      _ = ∫⁻ x in 𝓕, ‖f x‖ₑ * ∑' q, ‖T q x‖ₑ ∂μ := tsum_setLIntegral_enorm_mul μ 𝓕 T f hTm hfm
      _ < ⊤ := hfin.lt_top
  have hDfd : IsFundamentalDomain S D μ := by
    refine IsFundamentalDomain.mk'' (NullMeasurableSet.iUnion hmeas) ?_ ?_ ?_
    · filter_upwards [h𝓕.ae_covers] with x hx
      obtain ⟨δ, hδ⟩ := hx
      have hq : act q₀ δ⁻¹ ∈ O := ⟨δ⁻¹, rfl⟩
      have hs : ((γ ⟨_, hq⟩ : G) * δ) ∈ S := by
        refine (hS _).2 ⟨Γ.mul_mem (γ ⟨_, hq⟩).2 δ.2, ?_⟩
        have : (⟨(γ ⟨_, hq⟩ : G) * δ, Γ.mul_mem (γ ⟨_, hq⟩).2 δ.2⟩ : Γ) = γ ⟨_, hq⟩ * δ := rfl
        rw [this, ← hm, hγ ⟨_, hq⟩, hm, inv_mul_cancel, h1]
      refine ⟨⟨_, hs⟩, Set.mem_iUnion.2 ⟨⟨_, hq⟩, Set.mem_smul_set.2 ⟨δ • x, hδ, ?_⟩⟩⟩
      show (γ ⟨_, hq⟩ : G) * ((δ : G) * x) = ((γ ⟨_, hq⟩ : G) * δ) * x
      rw [mul_assoc]
    · intro s hs1
      obtain ⟨hsΓ, hsq⟩ := (hS s).1 s.2
      have hsD : s • D = ⋃ q : O, (((⟨s, hsΓ⟩ * γ q : Γ)) : G) • 𝓕 := by
        show (s : G) • D = _
        rw [hD_def, Set.smul_set_iUnion]
        simp only [smul_smul, Subgroup.coe_mul]
      rw [hsD, hD_def, AEDisjoint.iUnion_left_iff]
      intro q
      rw [AEDisjoint.iUnion_right_iff]
      intro q'
      refine h𝓕.aedisjoint (?_ : (⟨s, hsΓ⟩ * γ q : Γ) ≠ γ q')
      intro heq
      have hqq : q = q' := by
        apply Subtype.ext
        rw [← hγ q, ← hγ q', ← heq, ← hm, hsq]
      subst hqq
      apply hs1
      have h1' : (⟨s, hsΓ⟩ : Γ) = 1 := by
        simpa using heq
      exact Subtype.ext (congrArg Subtype.val h1' : (s : G) = 1)
    · intro s
      exact (measurePreserving_mul_left μ (s : G)).quasiMeasurePreserving
  have hzero := hvan q₀ S hS D hDfd hint
  rw [hD_def, integral_iUnion_ae hmeas hdisj (hD_def ▸ hint)] at hzero
  simpa only [hchange] using hzero
end GlobalTheory.UnfoldOrbits
