-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.IrreducibleComponentPreimages.exists_den
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T17:08:59.384791+00:00
-- url     : https://prove2.me/submissions/dfeec7db-26f3-4c79-b964-ef0b9c882201

import Definitions.hex_78.hex_46.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ClosureFromSpecMemCompsH
import Definitions.hex_6e.hex_2a.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_StalkLoc
import Definitions.hex_a0.hex_49.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IsOpenAlt
import Definitions.hex_18.hex_cd.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsMulMemOfAlgebraMapLocRingEqZero
import Theorems.hex_dd.hex_82.Thm_ReciprocityTheory_AnForm_R_IrreducibleComponentPreimages_isUnit_algebraMap_locRing_iff
import Theorems.hex_1b.hex_5d.Thm_ReciprocityTheory_AnForm_R_IrreducibleComponentPreimages_exists_mul_mem_of_algebraMap_locRing_eq_zero
import Theorems.hex_41.hex_8f.Thm_ReciprocityTheory_AnForm_R_IrreducibleComponentPreimages_exists_unit_mul_mem_of_germ_mem
import Theorems.hex_5c.hex_bf.Thm_ReciprocityTheory_AnForm_R_IrreducibleComponentPreimages_secHom_surjective
import Theorems.hex_7a.hex_da.Thm_ReciprocityTheory_AnForm_R_IrreducibleComponentPreimages_germ_unit_iff
import Theorems.hex_c1.hex_47.Thm_ReciprocityTheory_AnForm_R_AffPres_stalkEquiv_germ
import Theorems.hex_9f.hex_78.Thm_ReciprocityTheory_AnForm_R_exists_mk_locRing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R ReciprocityTheory.AnForm.R.IrreducibleComponentPreimages
open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace
noncomputable section
variable {W : Scheme.{0}}
variable {s : W ⟶ Spec (.of ℂ)}
namespace ReciprocityTheory.AnForm.R.IrreducibleComponentPreimages
theorem _root_.solution (P : AffPres s) (x : W) (hx : x ∈ P.V) (hcl : IsClosed ({x} : Set W))
    (hV : IsAffineOpen P.V) (I : Ideal Γ(W, P.V)) {ι : Type*} (J : Finset ι)
    (a b : ι → MvPolynomial (Fin P.n) ℂ) (hb : ∀ l, eval (P.coord x hx) (b l) ≠ 0)
    (t : W.presheaf.stalk x) (hst : I.map (W.presheaf.germ P.V x hx).hom = Ideal.span {t})
    (ht : W.presheaf.germ P.V x hx (P.secHom (∏ l ∈ J, a l)) =
      t * ∏ l ∈ J, W.presheaf.germ P.V x hx (P.secHom (b l)))
    (hprod : P.stalkEquiv x hx hcl t * algebraMap _ (locRing P.K (P.coord x hx)) (∏ l ∈ J, b l) =
      algebraMap _ (locRing P.K (P.coord x hx)) (∏ l ∈ J, a l)) :
    ∃ h, eval (P.coord x hx) h ≠ 0 ∧ h * ∏ l ∈ J, a l ∈ I.comap P.secHom ∧
      ∀ g ∈ I.comap P.secHom, h * g ∈ Ideal.span {∏ l ∈ J, a l} ⊔ P.K := by
  classical
  have hpK : ∀ h ∈ P.K, eval (P.coord x hx) h = 0 := P.eval_coord_eq_zero x hx hcl
  have h1mem : W.presheaf.germ P.V x hx (P.secHom (∏ l ∈ J, a l)) ∈
      I.map (W.presheaf.germ P.V x hx).hom := by
    rw [hst]
    exact Ideal.mem_span_singleton.mpr ⟨_, ht⟩
  obtain ⟨d₁, hd₁u, hd₁⟩ := exists_unit_mul_mem_of_germ_mem hV x hx I h1mem
  obtain ⟨h₁, rfl⟩ := secHom_surjective P d₁
  have hh₁ : eval (P.coord x hx) h₁ ≠ 0 := (germ_unit_iff P x hx hcl h₁).mp hd₁u
  have hmemb : h₁ * ∏ l ∈ J, a l ∈ I.comap P.secHom := by
    rw [Ideal.mem_comap, map_mul]
    exact hd₁
  have hper : ∀ g ∈ I.comap P.secHom, ∃ hg, eval (P.coord x hx) hg ≠ 0 ∧
      hg * g ∈ Ideal.span {∏ l ∈ J, a l} ⊔ P.K := by
    intro g hg
    have hg2 : W.presheaf.germ P.V x hx (P.secHom g) ∈ Ideal.span {t} := by
      rw [← hst]
      exact Ideal.mem_map_of_mem _ hg
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hg2
    have hψg : algebraMap _ (locRing P.K (P.coord x hx)) g =
        P.stalkEquiv x hx hcl t * P.stalkEquiv x hx hcl w := by
      rw [← P.stalkEquiv_germ, hw, map_mul]
    have hbu' : IsUnit (algebraMap _ (locRing P.K (P.coord x hx)) (∏ l ∈ J, b l)) :=
      (isUnit_algebraMap_locRing_iff _ _ hpK _).mpr (by
        rw [map_prod]
        exact Finset.prod_ne_zero_iff.mpr fun l _ => hb l)
    obtain ⟨v, hv⟩ := hbu'.exists_right_inv
    have hgd : algebraMap _ (locRing P.K (P.coord x hx)) g =
        algebraMap _ (locRing P.K (P.coord x hx)) (∏ l ∈ J, a l) *
          (v * P.stalkEquiv x hx hcl w) := by
      rw [hψg, ← hprod]
      linear_combination (-(P.stalkEquiv x hx hcl t * P.stalkEquiv x hx hcl w)) * hv
    obtain ⟨c', d', hd', hcd⟩ :=
      exists_mk_locRing P.K (P.coord x hx) (v * P.stalkEquiv x hx hcl w)
    have hz : algebraMap _ (locRing P.K (P.coord x hx)) (g * d' - (∏ l ∈ J, a l) * c') = 0 := by
      rw [map_sub, map_mul, map_mul, hgd, ← hcd]
      ring
    obtain ⟨s', hs', hs'K⟩ := exists_mul_mem_of_algebraMap_locRing_eq_zero P.K (P.coord x hx) hz
    refine ⟨s' * d', by rw [map_mul]; exact mul_ne_zero hs' hd', ?_⟩
    have : s' * d' * g = s' * (g * d' - (∏ l ∈ J, a l) * c') + (s' * c') * (∏ l ∈ J, a l) := by
      ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mem_sup_right hs'K)
      (Ideal.mem_sup_left (Ideal.mem_span_singleton.mpr (dvd_mul_left _ _)))
  choose! hgf hgf1 hgf2 using hper
  obtain ⟨gens, hgens⟩ := (IsNoetherian.noetherian (I.comap P.secHom) : (I.comap P.secHom).FG)
  have hgmem : ∀ g ∈ gens, g ∈ I.comap P.secHom := fun g hg => hgens ▸ Submodule.subset_span hg
  refine ⟨h₁ * ∏ g ∈ gens, hgf g, ?_, ?_, ?_⟩
  · rw [map_mul, map_prod]
    exact mul_ne_zero hh₁ (Finset.prod_ne_zero_iff.mpr fun g hg => hgf1 g (hgmem g hg))
  · have : (h₁ * ∏ g ∈ gens, hgf g) * ∏ l ∈ J, a l = (∏ g ∈ gens, hgf g) * (h₁ * ∏ l ∈ J, a l) := by
      ring
    rw [this]
    exact Ideal.mul_mem_left _ _ hmemb
  · intro g hg
    rw [← hgens] at hg
    refine Submodule.span_induction
      (p := fun g _ => (h₁ * ∏ g ∈ gens, hgf g) * g ∈ Ideal.span {∏ l ∈ J, a l} ⊔ P.K)
      ?_ ?_ ?_ ?_ hg
    · intro g hgs
      have hsplit : (h₁ * ∏ g ∈ gens, hgf g) * g =
          (h₁ * ∏ g' ∈ gens.erase g, hgf g') * (hgf g * g) := by
        rw [← Finset.mul_prod_erase gens hgf hgs]
        ring
      rw [hsplit]
      exact Ideal.mul_mem_left _ _ (hgf2 g (hgmem g hgs))
    · simp
    · intro u v _ _ hu hv
      rw [mul_add]
      exact Ideal.add_mem _ hu hv
    · intro r u _ hu
      rw [smul_eq_mul, mul_left_comm]
      exact Ideal.mul_mem_left _ _ hu
end ReciprocityTheory.AnForm.R.IrreducibleComponentPreimages
