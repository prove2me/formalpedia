-- Prove2me | solution 1 for GlobalTheory.StalkJet.jet_of_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:02:36.395017+00:00
-- url     : https://prove2.me/submissions/5f8ad90c-406b-4f42-9a1b-f91531e56092

import Mathlib
import Definitions.hex_8c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_TopLeAlgOverHom
import Definitions.hex_64.hex_70.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsLocalRingOfAug
import Theorems.hex_8a.hex_0c.Thm_GlobalTheory_AddCurve_algOverHom_comp
import Theorems.hex_14.hex_5d.Thm_GlobalTheory_AddCurve_algOverHom_id
import Theorems.hex_5e.hex_8b.Thm_GlobalTheory_ChartUniv_jetAug_eq
import Theorems.hex_68.hex_00.Thm_GlobalTheory_ChartUniv_univ_all
import Theorems.hex_ba.hex_9e.Thm_GlobalTheory_CubeFib_CubeSer_unique
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_c8.hex_ee.Thm_GlobalTheory_HolHom_IsDerivAt_unique
import Theorems.hex_ea.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_Chart_ker_jetAug_pow
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF GlobalTheory.CubeFib
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AddCurve
open GlobalTheory GlobalTheory.StalkJet
variable {k : Type} [Field k]
namespace GlobalTheory.StalkJet
theorem _root_.solution {B : Over (Sp k)} [GrpObj B] [Smooth B.hom] {κ : Type} {m : ℕ}
    (x : algOver k (JetR k κ m) ⟶ B) (h0 : algOverHom (jetZeroR k κ m) ≫ x = 1)
    (hu : ∀ (κ' : Type) (y : algOver k (JetR k κ' m) ⟶ B), algOverHom (jetZeroR k κ' m) ≫ y = 1 →
      ∃! ψ : JetR k κ m →ₐ[k] JetR k κ' m, (∀ j, jetZeroR k κ' m (ψ (zR m j)) = 0) ∧ y = algOverHom ψ ≫ x)
    {O : Type} [CommRing O] [Algebra k O] (s : algOver k O ⟶ B) [Mono s.left]
    (ε : O →ₐ[k] k) (hε : algOverHom ε ≫ s = 1) (τ : O →ₐ[k] JetR k κ m) (hτ : algOverHom τ ≫ s = x) :
    Function.Surjective τ ∧ ∀ a, τ a = 0 ↔ a ∈ RingHom.ker ε ^ (m + 1) := by
  have canc : ∀ {A : Type} [CommRing A] [Algebra k A] (f f' : O →ₐ[k] A),
      algOverHom f ≫ s = algOverHom f' ≫ s → f = f' := by
    intro A _ _ f f' h
    have h1 : (algOverHom f).left ≫ s.left = (algOverHom f').left ≫ s.left := congrArg (·.left) h
    have h2 : spMap (f : O →+* A) = spMap (f' : O →+* A) := (cancel_mono s.left).1 h1
    have h3 := Spec.map_injective h2
    ext a
    exact congrArg (fun q => q.hom a) h3
  let aJ : JetR k κ m →ₐ[k] k := Chart.jetAug k κ m
  have hJ : RingHom.ker aJ ^ (m + 1) = ⊥ := Chart.ker_jetAug_pow κ m
  have hxa : algOverHom aJ ≫ x = 1 := by
    have : aJ = (Chart.jetAug k κ 0).comp (jetZeroR k κ m) := GlobalTheory.ChartUniv.jetAug_eq κ m
    rw [this, ← algOverHom_comp, Category.assoc, h0, MonObj.comp_one]
  have haug : aJ.comp τ = ε := canc _ _ (by rw [← algOverHom_comp, Category.assoc, hτ, hxa, hε])
  set I : Ideal O := RingHom.ker ε ^ (m + 1) with hI
  have hkill : ∀ a ∈ I, τ a = 0 := by
    intro a ha
    have hle : RingHom.ker ε ≤ (RingHom.ker aJ).comap τ := fun c hc => by
      show aJ (τ c) = 0
      rw [← AlgHom.comp_apply, haug]; exact hc
    have h2 := Ideal.le_comap_pow τ (m + 1) (Ideal.pow_right_mono hle (m + 1) ha)
    rw [hJ] at h2
    simpa using h2
  have hε0 : ∀ a ∈ I, ε a = 0 := fun a ha => Ideal.pow_le_self (Nat.succ_ne_zero m) ha
  let aA : (O ⧸ I) →ₐ[k] k := Ideal.Quotient.liftₐ I ε hε0
  have haA : aA.comp (Ideal.Quotient.mkₐ k I) = ε := by ext a; rfl
  have hA : RingHom.ker aA ^ (m + 1) = ⊥ := by
    have hle : RingHom.ker aA ≤ (RingHom.ker ε).map (Ideal.Quotient.mk I) := by
      intro c hc
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
      exact Ideal.mem_map_of_mem _ hc
    rw [← le_bot_iff]
    refine (Ideal.pow_right_mono hle _).trans ?_
    rw [← Ideal.map_pow, ← hI, Ideal.map_quotient_self]
  obtain ⟨ψ, ⟨h1, h2⟩, -⟩ := GlobalTheory.ChartUniv.univ_all (G := B) x h0 hu (O ⧸ I) aA hA
    (algOverHom (Ideal.Quotient.mkₐ k I) ≫ s) (by
      show algOverHom aA ≫ algOverHom (Ideal.Quotient.mkₐ k I) ≫ s = 1
      rw [← Category.assoc, algOverHom_comp, haA, hε])
  have h1' : aA.comp ψ = aJ := h1
  have h2' : algOverHom (Ideal.Quotient.mkₐ k I) ≫ s = algOverHom ψ ≫ x := h2
  have hψτ : ψ.comp τ = Ideal.Quotient.mkₐ k I :=
    canc _ _ (by rw [← algOverHom_comp, Category.assoc, hτ, h2'])
  let τ' : (O ⧸ I) →ₐ[k] JetR k κ m := Ideal.Quotient.liftₐ I τ hkill
  have hτ' : τ'.comp (Ideal.Quotient.mkₐ k I) = τ := by ext a; rfl
  have haτ' : aJ.comp τ' = aA := by
    refine Ideal.Quotient.algHom_ext k ?_
    rw [AlgHom.comp_assoc, hτ', haug, haA]
  have hid : τ'.comp ψ = AlgHom.id k _ := by
    refine (GlobalTheory.ChartUniv.univ_all (G := B) x h0 hu (JetR k κ m) aJ hJ x hxa).unique ⟨?_, ?_⟩ ⟨rfl, ?_⟩
    · show aJ.comp (τ'.comp ψ) = aJ
      rw [← AlgHom.comp_assoc, haτ', h1']
    · show x = algOverHom (τ'.comp ψ) ≫ x
      rw [← algOverHom_comp, Category.assoc, ← h2', ← Category.assoc, algOverHom_comp, hτ', hτ]
    · show x = algOverHom (AlgHom.id k _) ≫ x
      rw [algOverHom_id, Category.id_comp]
  refine ⟨fun c => ?_, fun a => ⟨fun ha => ?_, hkill a⟩⟩
  · obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (ψ c)
    refine ⟨a, ?_⟩
    have := AlgHom.congr_fun hid c
    rw [AlgHom.comp_apply, ← ha] at this
    exact this
  · have := AlgHom.congr_fun hψτ a
    rw [AlgHom.comp_apply, ha, map_zero] at this
    exact Ideal.Quotient.eq_zero_iff_mem.1 this.symm
end GlobalTheory.StalkJet
