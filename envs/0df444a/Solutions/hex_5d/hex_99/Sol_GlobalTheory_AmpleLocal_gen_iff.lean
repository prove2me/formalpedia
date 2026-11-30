-- Prove2me | solution 1 for GlobalTheory.AmpleLocal.gen_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:08:55.035477+00:00
-- url     : https://prove2.me/submissions/7bfeda28-1e5a-4693-bbcf-f1c1f835d0a7

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsOneAddKill
import Definitions.hex_97.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RelAmpleOfLocallyOnBase
import Theorems.hex_43.hex_bf.Thm_GlobalTheory_AmpleLocal_gs_id
import Theorems.hex_78.hex_b5.Thm_GlobalTheory_AmpleLocal_mem_reg_iff
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_fd.hex_d7.Thm_GlobalTheory_AmpleLocal_sec_ext
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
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
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AmpleLocal
variable {X Y Z : Scheme.{0}}
namespace GlobalTheory.AmpleLocal
theorem _root_.solution {R T : Type} [CommRing R] {D : Z.Opens} (ψ : R →+* Γ(Z, D)) (r : T → Γ(Z, D)) (φ : R → Fn Z)
    (ρ : T → Fn Z) (hψ : ∀ c, ∀ z ∈ D, gs (𝟙 Z) z D (ψ c) = φ c z) (hr : ∀ t, ∀ z ∈ D, gs (𝟙 Z) z D (r t) = ρ t z) :
    Gen D (Set.range φ ∪ Set.range ρ) ↔ Function.Surjective (MvPolynomial.eval₂Hom ψ r) := by
  constructor
  · intro H x
    obtain ⟨b, hb, e⟩ := H (fun z => gs (𝟙 Z) z D x) (mem_reg_iff.2 ⟨x, fun _ _ => rfl⟩)
    suffices ∃ p, ∀ z (hz : z ∈ D), (Z.presheaf.germ D z hz).hom (MvPolynomial.eval₂Hom ψ r p) = b z by
      obtain ⟨p, hp⟩ := this
      exact ⟨p, sec_ext fun z hz => (hp z hz).trans ((e z hz).symm.trans (gs_id D z hz x))⟩
    clear e
    induction hb using Subring.closure_induction with
    | mem x hx =>
      rcases hx with ⟨c, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨MvPolynomial.C c, fun z hz => by rw [MvPolynomial.eval₂Hom_C, ← gs_id, hψ c z hz]⟩
      · exact ⟨MvPolynomial.X t, fun z hz => by rw [MvPolynomial.eval₂Hom_X', ← gs_id, hr t z hz]⟩
    | zero => exact ⟨0, fun z hz => by rw [map_zero, map_zero]; rfl⟩
    | one => exact ⟨1, fun z hz => by rw [map_one, map_one]; rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨p, hp⟩ := hx
      obtain ⟨q, hq⟩ := hy
      exact ⟨p + q, fun z hz => by rw [map_add, map_add, hp, hq]; rfl⟩
    | neg x _ hx =>
      obtain ⟨p, hp⟩ := hx
      exact ⟨-p, fun z hz => by rw [map_neg, map_neg, hp]; rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨p, hp⟩ := hx
      obtain ⟨q, hq⟩ := hy
      exact ⟨p * q, fun z hz => by rw [map_mul, map_mul, hp, hq]; rfl⟩
  · rintro H F ⟨x, hx⟩
    obtain ⟨p, rfl⟩ := H x
    suffices ∃ b ∈ Subring.closure (Set.range φ ∪ Set.range ρ),
        ∀ z (hz : z ∈ D), (Z.presheaf.germ D z hz).hom (MvPolynomial.eval₂Hom ψ r p) = b z by
      obtain ⟨b, hb, e⟩ := this
      exact ⟨b, hb, fun z hz => (hx z hz).symm.trans (e z hz)⟩
    clear hx
    induction p using MvPolynomial.induction_on with
    | C c => exact ⟨φ c, Subring.subset_closure (Or.inl ⟨c, rfl⟩), fun z hz => by
        rw [MvPolynomial.eval₂Hom_C, ← gs_id, hψ c z hz]⟩
    | add p q hp hq =>
      obtain ⟨a, ha, e⟩ := hp
      obtain ⟨b, hb, e'⟩ := hq
      exact ⟨a + b, add_mem ha hb, fun z hz => by rw [map_add, map_add, e, e']; rfl⟩
    | mul_X p t hp =>
      obtain ⟨a, ha, e⟩ := hp
      exact ⟨a * ρ t, mul_mem ha (Subring.subset_closure (Or.inr ⟨t, rfl⟩)), fun z hz => by
        rw [map_mul, map_mul, e, MvPolynomial.eval₂Hom_X', ← gs_id, hr t z hz]; rfl⟩
end GlobalTheory.AmpleLocal
