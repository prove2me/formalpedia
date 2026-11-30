-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ReesBasis.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:45:49.28749+00:00
-- url     : https://prove2.me/submissions/bde6e669-310a-4087-a7f1-4b8a3cb2dfb6

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_90.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordMem
import Theorems.hex_91.hex_fd.Thm_GlobalTheory_CompanionTheory_ReesBasis_co_nat
import Theorems.hex_bf.hex_27.Thm_GlobalTheory_CompanionTheory_ReesBasis_fl_nat
import Theorems.hex_11.hex_7b.Thm_GlobalTheory_CompanionTheory_ReesBasis_co_th
import Theorems.hex_5b.hex_0e.Thm_GlobalTheory_CompanionTheory_ReesBasis_fl_th
import Theorems.hex_52.hex_28.Thm_GlobalTheory_CompanionTheory_ReesBasis_fl_idem
import Theorems.hex_f7.hex_f0.Thm_GlobalTheory_CompanionTheory_ReesBasis_fl_orth
import Theorems.hex_45.hex_a9.Thm_GlobalTheory_CompanionTheory_ReesBasis_fl_sum
import Theorems.hex_c7.hex_62.Thm_GlobalTheory_CompanionTheory_ReesBasis_fl_surj
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CompanionTheory_ReesBasis_fl_inj
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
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
open CategoryTheory AlgebraicGeometry Polynomial DividedPowers GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ReesBasis
open scoped Classical
variable {Λ : Type} [CommRing Λ] {C : Type 1} [Category.{0} C] {F : C ⥤ ModuleCat.{0} Λ} (Φ : Flt F)
  {T₁ T₂ : C} {ι : Type} (e : (ι →₀ F.obj T₁) ≃ₗ[Λ] F.obj T₂)
  (he : ∀ r z, e z ∈ (Φ.S r).S T₂ ↔ ∀ a, z a ∈ (Φ.S r).S T₁)
namespace GlobalTheory.CompanionTheory.ReesBasis
theorem _root_.solution : ∀ {Λ : Type} [CommRing Λ] {C : Type 1} [Category.{0} C] {F : C ⥤ ModuleCat.{0} Λ} (Φ : Flt F) {d : ℕ} (ι₁ ι₂ : SingleObj (Gam d) ⥤ C) (θ : ι₁ ⟶ ι₂) {ι : Type} (a₀ : ι) (e : (ι →₀ F.obj (ι₁.obj (SingleObj.star _))) ≃ₗ[Λ] F.obj (ι₂.obj (SingleObj.star _))) (χ : Gam d → ι → Λ), (∀ m, e (Finsupp.single a₀ m) = (F.map (θ.app _)).hom m) → (∀ (g : Gam d) a m, (F.map (ι₂.map (X := SingleObj.star _) (Y := SingleObj.star _) g)).hom (e (Finsupp.single a m)) = e (Finsupp.single a (χ g a • (F.map (ι₁.map (X := SingleObj.star _) (Y := SingleObj.star _) g)).hom m))) → (∀ g, χ g a₀ = 1) → (∀ r z, e z ∈ (Φ.S r).S _ ↔ ∀ a, z a ∈ (Φ.S r).S _) → (∀ a, a ≠ a₀ → ∃ k : Fin d, (∀ x, χ (gen k) a • (F.map (ι₁.map (X := SingleObj.star _) (Y := SingleObj.star _) (gen k))).hom x = x → Φ.μ • x = 0) ∧ ∀ r, ∀ x ∈ (Φ.S r).S _, ∃ y ∈ (Φ.S (r + 1)).S _, χ (gen k) a • (F.map (ι₁.map (X := SingleObj.star _) (Y := SingleObj.star _) (gen k))).hom y - y = Φ.μ • x) → Nonempty (NI (X : ℤ[X]) (Functor.whiskerRight θ Φ.rees)) := by
  intro Λ _ C _ F Φ d ι₁ ι₂ θ ι a₀ e χ h1 h2 h3 h4 h5
  have hK : ∀ a, ∃ o : Option (Fin d), (a = a₀ ∧ o = none) ∨ (a ≠ a₀ ∧ ∃ k, o = some k ∧
      (∀ x, χ (gen k) a • (F.map (ι₁.map (X := SingleObj.star _) (Y := SingleObj.star _) (gen k))).hom x = x → Φ.μ • x = 0) ∧
      ∀ r, ∀ x ∈ (Φ.S r).S _, ∃ y ∈ (Φ.S (r + 1)).S _,
        χ (gen k) a • (F.map (ι₁.map (X := SingleObj.star _) (Y := SingleObj.star _) (gen k))).hom y - y = Φ.μ • x) := by
    intro a
    by_cases ha : a = a₀
    · exact ⟨none, Or.inl ⟨ha, rfl⟩⟩
    · obtain ⟨k, hk⟩ := h5 a ha
      exact ⟨some k, Or.inr ⟨ha, k, rfl, hk⟩⟩
  choose K hK using hK
  have hKn : ∀ a, K a = none → a = a₀ := fun a h => by
    rcases hK a with h' | ⟨_, k, hk, _⟩
    · exact h'.1
    · simp [hk] at h
  have hK₀ : K a₀ = none := by
    rcases hK a₀ with h' | ⟨h', _⟩
    · exact h'.2
    · exact absurd rfl h'
  have hKs : ∀ a k, K a = some k →
      (∀ x, χ (gen k) a • (F.map (ι₁.map (X := SingleObj.star _) (Y := SingleObj.star _) (gen k))).hom x = x → Φ.μ • x = 0) ∧
      ∀ r, ∀ x ∈ (Φ.S r).S _, ∃ y ∈ (Φ.S (r + 1)).S _,
        χ (gen k) a • (F.map (ι₁.map (X := SingleObj.star _) (Y := SingleObj.star _) (gen k))).hom y - y = Φ.μ • x := by
    intro a k h
    rcases hK a with h' | ⟨_, k', hk', h''⟩
    · simp [h'.2] at h
    · obtain rfl : k = k' := by simpa [h] using hk'
      exact h''
  let ρ : ι₂ ⋙ Φ.rees ⟶ ι₁ ⋙ Φ.rees :=
    { app := fun _ => ModuleCat.ofHom (co Φ e h4 a₀)
      naturality := fun _ _ g => ModuleCat.hom_ext (LinearMap.ext fun x =>
        co_nat Φ e h4 (h2 g) a₀ (h3 g) x) }
  let π : Fin d → (ι₂ ⋙ Φ.rees ⟶ ι₂ ⋙ Φ.rees) := fun k =>
    { app := fun _ => ModuleCat.ofHom (fl Φ e h4 (fun a => K a = some k))
      naturality := fun _ _ g => ModuleCat.hom_ext (LinearMap.ext fun x =>
        fl_nat Φ e h4 (h2 g) _ x) }
  refine ⟨{ ρ := ρ, π := π, αρ := ?_, sum := ?_, απ := ?_, idem := ?_, orth := ?_, surj := ?_, inj := ?_ }⟩
  · exact NatTrans.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun y =>
      co_th Φ e h4 h1 y))
  · refine NatTrans.ext (funext fun X' => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
    simp only [NatTrans.app_add, NatTrans.app_sum, ModuleCat.hom_add, ModuleCat.hom_sum,
      LinearMap.add_apply, LinearMap.sum_apply]
    exact fl_sum Φ e h4 h1 K hKn hK₀ x
  · intro k
    exact NatTrans.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun y =>
      fl_th Φ e h4 h1 (by simp [hK₀]) y))
  · intro k
    exact NatTrans.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun x =>
      fl_idem Φ e h4 _ x))
  · intro k k' hkk
    exact NatTrans.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun x =>
      fl_orth Φ e h4 (fun a ha hb => hkk (by simpa [ha] using hb)) x))
  · intro k x hx
    exact fl_surj Φ e h4 (h2 (gen k)) (fun a ha => (hKs a k ha).2) x hx
  · intro k x hx hg
    exact fl_inj Φ e h4 (h2 (gen k)) (fun a ha => (hKs a k ha).1) x hx hg
end GlobalTheory.CompanionTheory.ReesBasis
