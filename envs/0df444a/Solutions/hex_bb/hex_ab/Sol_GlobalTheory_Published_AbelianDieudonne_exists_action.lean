-- Prove2me | solution 1 for GlobalTheory.Published.AbelianDieudonne.exists_action
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:18:06.903607+00:00
-- url     : https://prove2.me/submissions/fd8171d5-3f68-4888-bd10-3edb855ec7e9

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_11.hex_da.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianDieudonne_9622566a57ac6dcb
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open CategoryTheory AlgebraicGeometry MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Published
open GlobalTheory.Published.AbelianDieudonne
namespace GlobalTheory.Published.AbelianDieudonne
theorem _root_.solution (H : AbelianDieudonne) (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    [PerfectRing k p] {A : Over (Sp k)} [GrpObj A] {g : ℕ} (hA : IsAbelianScheme A)
    (hg : SmoothOfRelativeDimension g A.hom) {O : Type} [CommRing O] (a : OAct O A) :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module (WittVector p k) M)
      (ρ : O →+* Module.End (WittVector p k) M)
      (F : M →ₛₗ[(WittVector.frobenius : WittVector p k →+* WittVector p k)] M)
      (red : M →ₛₗ[(WittVector.constantCoeff : WittVector p k →+* k)] HdR A),
      Module.Free (WittVector p k) M ∧ Module.Finite (WittVector p k) M ∧
      Module.finrank (WittVector p k) M = 2 * g ∧ Function.Injective F ∧
      (∀ x m, ρ x (F m) = F (ρ x m)) ∧ Function.Surjective red ∧
      (∀ m, red m = 0 ↔ ∃ n, m = p • n) ∧
      ∀ x m, red (ρ x m) = act (dp0 k) (𝟙 _) a x (red m) := by
  obtain ⟨M, map, F, V, red, h1, h2, h3⟩ := H p k
  obtain ⟨hfree, hfin, hrk, -, hVF, hs, hk, -, hid⟩ := h1 A g hA hg
  obtain ⟨hnat, hadd⟩ := h2 A A hA hA
  have hc : ∀ {f f' : A ⟶ A} [IsMonHom f] [IsMonHom f'], f = f' → map f = map f' := by
    intro f f' _ _ e; subst e; rfl
  have := a.hom
  let ρ : O →+* Module.End (WittVector p k) (M A) := RingHom.mk'
    { toFun x := map (a.act x)
      map_one' := (hc a.one).trans hid
      map_mul' x y := (hc ((congrArg a.act (mul_comm x y)).trans (a.mul y x))).trans
        (h3 A A A hA hA hA _ _) }
    fun x y ↦ by
      have : IsMonHom (a.act x * a.act y) := a.add x y ▸ a.hom _
      exact (hc (a.add x y)).trans (hadd _ _)
  refine ⟨M A, inferInstance, inferInstance, ρ, F A, red A, hfree, hfin, hrk, ?_,
    fun x m ↦ (hnat _ m).1, hs, hk, fun x m ↦ (hnat _ m).2.2⟩
  refine (injective_iff_map_eq_zero _).2 fun m hm ↦ ?_
  have e := hVF m
  rw [hm, map_zero, ← Nat.cast_smul_eq_nsmul (WittVector p k)] at e
  exact (smul_eq_zero.1 e.symm).resolve_left (WittVector.p_nonzero p k)
end GlobalTheory.Published.AbelianDieudonne
