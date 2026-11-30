-- Prove2me | solution 1 for GlobalTheory.ZH.FirstIneq.ff_div_ff_mem_of_specializes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:37:50.306133+00:00
-- url     : https://prove2.me/submissions/4a3deadd-8c6c-47b4-b2b6-aab9ea5fe264

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_65.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FfDivFfMemOfSpecializes
import Theorems.hex_73.hex_f1.Thm_GlobalTheory_ZH_FirstIneq_perp_anti_of_le
import Theorems.hex_9b.hex_cb.Thm_GlobalTheory_ZH_FirstIneq_ff_mem_ring
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_a6.hex_ad.Thm_GlobalTheory_ZH_RatModel_O_le_of_specializes
import Theorems.hex_66.hex_c3.Thm_GlobalTheory_ZH_RatModel_range_eq_singleton
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.FirstIneq
namespace GlobalTheory.ZH.FirstIneq
theorem _root_.solution : ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (S : ThetaSys o Ω) (M : RatModel o Ω) (U₀ : M.Z.Opens), S.Over₀ M U₀ → ((∀ U₁ : M.Z.Opens, U₁ ≤ U₀ → (U₁ : Set M.Z).Nonempty → ∀ z : M.Z, IsClosed ({z} : Set M.Z) → (∃ (p : ℕ) (_ : Fact p.Prime) (y : Sp (OO p) ⟶ M.Z), M.Cen U₁ z y) ∧ ∀ φ ∈ M.ringOn U₁, (∀ (p : ℕ) [Fact p.Prime] (y : Sp (OO p) ⟶ M.Z), M.Cen U₁ z y → ‖M.val (gPt p ≫ y) φ‖ ≤ 1) → φ ∈ M.O z) ∧ JacobsonSpace M.Z) → (∀ (z : M.Z) (p : ℕ) [Fact p.Prime] (y : Sp (OO p) ⟶ M.Z), M.Cen U₀ z y → ∃ y₀ : S.R →+* PadicAlgCl p, S.At M y y₀ ∧ (∀ a : o, ‖y₀ (algebraMap o S.R a)‖ ≤ 1) ∧ Nonempty (S.Test p y₀)) → (∀ (z : M.Z) (p : ℕ) [Fact p.Prime] (y : Sp (OO p) ⟶ M.Z) (y₀ : S.R →+* PadicAlgCl p) (τ : S.Test p y₀), M.Cen U₀ z y → S.At M y y₀ → (∀ x, x ∈ S.supI M z ↔ ‖M.val (gPt p ≫ y) (S.th x)‖ = τ.δ) ∧ S.HH M z = τ.yy.ker) → ((∀ ξ : M.Z, S.IsoFree (S.TT M ξ) ∧ S.perp (S.TT M ξ) = S.HH M ξ) ∧ (∀ ξ z : M.Z, ξ ⤳ z → S.supI M z ⊆ S.supI M ξ) ∧ (∀ ξ ∈ U₀, S.TT M ξ = ⊥) ∧ (∀ (ξ : M.Z) (W : M.Z.Opens), ξ ∈ W → ∃ x ∈ W, IsClosed ({x} : Set M.Z) ∧ ξ ⤳ x ∧ S.supI M x = S.supI M ξ)) → (∀ (p : ℕ) [Fact p.Prime] (y₀ : S.R →+* PadicAlgCl p) (τ : S.Test p y₀), (∀ c : S.perp τ.yy.ker →+ ZMod S.N, ∃ α : τ.X, (∀ v₀, τ.q α ≤ τ.q (α + S.N • v₀)) ∧ τ.wt α = c) ∧ ∀ (T : AddSubgroup S.Gam), S.IsoFree T → T ≤ S.perp τ.yy.ker → ∀ (w : S.Gam → τ.X), (∀ x, τ.yy x = QuotientAddGroup.mk (w x)) → ∀ (I : Set S.Gam), AddSubgroup.closure I = S.perp T → ∀ α : τ.X, (∀ (t : S.Gam) (h₂ : t ∈ S.perp τ.yy.ker), t ∈ T → τ.wt α ⟨t, h₂⟩ = 0) ↔ α ∈ AddSubgroup.closure (w '' I ∪ Set.range fun v₀ : τ.X => S.N • v₀)) → (∀ (p : ℕ) [Fact p.Prime] (y₀ : S.R →+* PadicAlgCl p) (τ : S.Test p y₀), (∀ a : o, ‖y₀ (algebraMap o S.R a)‖ ≤ 1) → ∀ (T : AddSubgroup S.Gam) (c : T →+ ZMod S.N) (k : _) (hk : S.FF T c k ∈ S.R), S.IsoFree T → (S.perp τ.yy.ker ≤ T → T ≤ τ.yy.ker → ∀ α : τ.X, (∀ v₀, τ.q α ≤ τ.q (α + S.N • v₀)) → (∀ (t : S.Gam) (h₁ : t ∈ T) (h₂ : t ∈ S.perp τ.yy.ker), c ⟨t, h₁⟩ = τ.wt α ⟨t, h₂⟩) → ‖y₀ ⟨S.FF T c k, hk⟩‖ ≤ τ.δ * Real.exp (-(τ.q α / S.N))) ∧ (T ≤ S.perp τ.yy.ker → ∃ α : τ.X, (∀ v₀, τ.q α ≤ τ.q (α + S.N • v₀)) ∧ (∀ (t : S.Gam) (h₁ : t ∈ T) (h₂ : t ∈ S.perp τ.yy.ker), c ⟨t, h₁⟩ = τ.wt α ⟨t, h₂⟩) ∧ ‖y₀ ⟨S.FF T c k, hk⟩‖ ≤ τ.δ * Real.exp (-(τ.q α / S.N)))) → (∀ (z : M.Z) (p : ℕ) [Fact p.Prime] (y : Sp (OO p) ⟶ M.Z) (y₀ : S.R →+* PadicAlgCl p) (τ : S.Test p y₀), M.Cen U₀ z y → S.At M y y₀ → ∀ (c : S.TT M z →+ ZMod S.N) (k : _) (α : τ.X), M.Div (S.FF (S.TT M z) c) k z → (∀ v₀, τ.q α ≤ τ.q (α + S.N • v₀)) → (∀ (t : S.Gam) (h₁ : t ∈ S.TT M z) (h₂ : t ∈ S.perp τ.yy.ker), c ⟨t, h₁⟩ = τ.wt α ⟨t, h₂⟩) → ‖M.val (gPt p ≫ y) (S.FF (S.TT M z) c k)‖ = τ.δ * Real.exp (-(τ.q α / S.N))) → (∀ (z ξ : M.Z) (c : S.TT M z →+ ZMod S.N) (c' : S.TT M ξ →+ ZMod S.N) (k : _) (k' : _), IsClosed ({z} : Set M.Z) → ξ ⤳ z → (∀ (t : S.Gam) (h₁ : t ∈ S.TT M z) (h₂ : t ∈ S.TT M ξ), c ⟨t, h₁⟩ = c' ⟨t, h₂⟩) → M.Div (S.FF (S.TT M z) c) k z → M.Div (S.FF (S.TT M ξ) c') k' ξ → S.FF _ c k / S.FF _ c' k' ∈ M.O ξ) := by
  intro o Ω _ _ _ _ S M U₀ hO hLL hT hS hG hW hB hE z ξ c c' k k' _ hs hc _ hd'
  haveI : NeZero (S.r * S.N) := ⟨Nat.mul_ne_zero (by have := S.r_pos; omega) (by have := S.N_ge; omega)⟩
  haveI : NeZero ((S.r * S.N) ^ 2) := ⟨pow_ne_zero _ (NeZero.ne _)⟩
  obtain ⟨x, hxW, hxc, hξx, hI⟩ :=
    hG.2.2.2 ξ ⟨_, M.isOpen_setOf_div (S.FF (S.TT M ξ) c') k'⟩ hd'
  have hH : S.HH M x = S.HH M ξ := by unfold ThetaSys.HH; rw [hI]
  have hTT : S.TT M ξ = S.TT M x := by unfold ThetaSys.TT; rw [hH]
  have hHz : S.HH M z ≤ S.HH M ξ := AddSubgroup.closure_mono (hG.2.1 ξ z hs)
  have hf : S.FF _ c k ∈ M.ringOn U₀ := hO.le (ff_mem_ring S _ c k)
  have hf' : S.FF _ c' k' ∈ M.ringOn U₀ := hO.le (ff_mem_ring S _ c' k')
  have hi : (S.FF _ c' k')⁻¹ ∈ M.ringOn U₀ := hO.FF_unit _ c' k' (hG.1 ξ).1 hd'.1
  refine RatModel.O_le_of_specializes hξx ((hLL.1 U₀ le_rfl hO.ne x hxc).2 _ ?_ ?_)
  · rw [div_eq_mul_inv]
    exact mul_mem hf hi
  intro p _ y hy
  obtain ⟨y₀, hAt, hint, ⟨τ⟩⟩ := hT x p y hy
  have hker : S.HH M ξ = τ.yy.ker := hH ▸ (hS x p y y₀ τ hy hAt).2
  have hperp : S.perp τ.yy.ker = S.TT M ξ := by rw [← hker]; rfl
  obtain ⟨α, hα, hwt⟩ := (hW p y₀ τ).1 (c'.comp (AddSubgroup.inclusion hperp.le))
  have h1 := (hB p y₀ τ hint (S.TT M z) c k (ff_mem_ring S _ c k) (hG.1 z).1).1
    (hperp.le.trans (perp_anti_of_le S hHz))
    (((hG.1 z).1.1.trans (hG.1 z).2.le).trans (hHz.trans hker.le)) α hα
    (fun t h₁ h₂ => by rw [hwt]; exact hc t h₁ (hperp.le h₂))
  have hE' : ∀ (T : AddSubgroup S.Gam), T = S.TT M x → ∀ (c : T →+ ZMod S.N) (k : _),
      M.Div (S.FF T c) k x →
      (∀ (t : S.Gam) (h₁ : t ∈ T) (h₂ : t ∈ S.perp τ.yy.ker), c ⟨t, h₁⟩ = τ.wt α ⟨t, h₂⟩) →
      ‖M.val (gPt p ≫ y) (S.FF T c k)‖ = τ.δ * Real.exp (-(τ.q α / S.N)) := by
    rintro T rfl c k h h'
    exact hE x p y y₀ τ hy hAt c k α h hα h'
  have h2 := hE' _ hTT c' k' hxW (fun t h₁ h₂ => by rw [hwt]; rfl)
  rw [hAt, ← h2] at h1
  set yg := gPt p ≫ y with hyg
  have w : Sp (PadicAlgCl p) := IsLocalRing.closedPoint (PadicAlgCl p)
  have hw : yg w ∈ (U₀ : Set M.Z) := hy.2 ⟨w, rfl⟩
  have hsp := RatModel.specializes_of_range_eq (RatModel.range_eq_singleton yg w)
  have e1 : M.val yg (S.FF _ c' k') * M.val yg (S.FF _ c' k')⁻¹ = 1 := by
    rw [← RatModel.val_mul hsp (RatModel.ringOn_le_O hw hf') (RatModel.ringOn_le_O hw hi),
      mul_inv_cancel₀ hd'.1, RatModel.val_one]
  rw [div_eq_mul_inv, RatModel.val_mul hsp (RatModel.ringOn_le_O hw hf) (RatModel.ringOn_le_O hw hi),
    norm_mul, ← norm_one (α := PadicAlgCl p), ← e1, norm_mul]
  exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
end GlobalTheory.ZH.FirstIneq
