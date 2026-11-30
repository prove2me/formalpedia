-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.exists_sncData
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T17:20:42.804835+00:00
-- url     : https://prove2.me/submissions/4cbeb07c-213b-4d66-96b2-a33014ef9063

import Definitions.hex_6e.hex_2a.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_StalkLoc
import Definitions.hex_a0.hex_49.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IsOpenAlt
import Definitions.hex_18.hex_cd.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsMulMemOfAlgebraMapLocRingEqZero
import Definitions.hex_e5.hex_6c.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsBasicOpenCover
import Theorems.hex_53.hex_9f.Thm_ReciprocityTheory_AnForm_R_existsUnique_branch
import Theorems.hex_f2.hex_f3.Thm_ReciprocityTheory_AnForm_R_branch_ne
import Theorems.hex_86.hex_16.Thm_ReciprocityTheory_AnForm_R_exists_open_comps
import Theorems.hex_72.hex_30.Thm_ReciprocityTheory_AnForm_R_AffPres_rsp_iff
import Theorems.hex_c1.hex_47.Thm_ReciprocityTheory_AnForm_R_AffPres_stalkEquiv_germ
import Theorems.hex_8a.hex_3d.Thm_ReciprocityTheory_AnForm_R_IrreducibleComponentPreimages_exists_den
import Theorems.hex_bd.hex_50.Thm_ReciprocityTheory_AnForm_R_IrreducibleComponentPreimages_exists_nbhd_zeroLocus
import Theorems.hex_7a.hex_da.Thm_ReciprocityTheory_AnForm_R_IrreducibleComponentPreimages_germ_unit_iff
import Theorems.hex_db.hex_49.Thm_ReciprocityTheory_AnForm_R_IrreducibleComponentPreimages_isBranch_of_germ
import Theorems.hex_dd.hex_82.Thm_ReciprocityTheory_AnForm_R_IrreducibleComponentPreimages_isUnit_algebraMap_locRing_iff
import Theorems.hex_bd.hex_20.Thm_ReciprocityTheory_AnForm_R_IrreducibleComponentPreimages_mem_zeroLocus_secHom_iff
import Theorems.hex_9d.hex_fb.Thm_ReciprocityTheory_AnForm_R_IrreducibleComponentPreimages_span_range_eq_of_mul_unit
import Theorems.hex_e7.hex_e7.Thm_ReciprocityTheory_AnForm_R_IrreducibleComponentPreimages_stalkIdeal_eq
import Theorems.hex_9f.hex_78.Thm_ReciprocityTheory_AnForm_R_exists_mk_locRing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace IrreducibleComponentPreimages
noncomputable section
variable {W : Scheme.{0}}
variable {s : W ⟶ Spec (.of ℂ)}
namespace ReciprocityTheory.AnForm.R
theorem _root_.solution [IsNoetherian W] [LocallyOfFiniteType s] {Z : W.IdealSheafData}
    (hZ : FinalTheorems.Snc Z) (P : AffPres s) {rc : ℕ} (c : Fin rc ≃ comps (Z.support : Set W)) (e : ℕ)
    (x : W) (hx : x ∈ P.V) (hcl : IsClosed ({x} : Set W))
    (hdim : ringKrullDim (W.presheaf.stalk x) = e) :
    ∃ S : SncData P.K (P.bdIdeal Z) (P.coord x hx) e rc,
      (∀ l ∈ S.J, ∃ k, S.σ l = some k ∧ IsBranch (Z.support : Set W) (P.secHom (S.r l)) x (c k)) ∧
      ∃ O : W.Opens, x ∈ O ∧ O ≤ P.V ∧
      ∀ k (y : W) (hy : y ∈ P.V), y ∈ O → IsClosed ({y} : Set W) →
        (y ∈ (c k : Set W) ↔ ∃ l, S.σ l = some k ∧ eval (P.coord y hy) (S.r l) = 0) := by
  classical
  obtain ⟨hreg, U, hxU, n', f, J, hrsp, hZU⟩ := hZ x
  have hn : n' = e := by
    have h1 := hrsp.2
    rw [hdim] at h1
    exact_mod_cast h1
  subst hn
  have hV : IsAffineOpen P.V := P.isAffineOpen
  have hpK : ∀ h ∈ P.K, eval (P.coord x hx) h = 0 := P.eval_coord_eq_zero x hx hcl
  have hfrac := fun l => exists_mk_locRing P.K (P.coord x hx)
    (P.stalkEquiv x hx hcl (W.presheaf.germ U.1 x hxU (f l)))
  choose a b hb hab using hfrac
  have hgerm : ∀ l, W.presheaf.germ P.V x hx (P.secHom (a l)) =
      W.presheaf.germ U.1 x hxU (f l) * W.presheaf.germ P.V x hx (P.secHom (b l)) := by
    intro l
    apply (P.stalkEquiv x hx hcl).injective
    rw [map_mul, P.stalkEquiv_germ, P.stalkEquiv_germ]
    exact (hab l).symm
  have hbu : ∀ l, IsUnit (W.presheaf.germ P.V x hx (P.secHom (b l))) :=
    fun l => (germ_unit_iff P x hx hcl (b l)).mpr (hb l)
  have hbr := fun l (hl : l ∈ J) => existsUnique_branch x U hxU f J hrsp hZU l hl
  let B := fun l => if hl : l ∈ J then Classical.choose (hbr l hl).exists else (∅ : Set W)
  have hB : ∀ l (hl : l ∈ J), IsBranch (Z.support : Set W) (f l) x (B l) := by
    intro l hl
    simp only [B, dif_pos hl]
    exact Classical.choose_spec (hbr l hl).exists
  have hBu : ∀ l (hl : l ∈ J) C, IsBranch (Z.support : Set W) (f l) x C → C = B l :=
    fun l hl C hC => (hbr l hl).unique hC (hB l hl)
  let σ := fun l => if hl : l ∈ J then some (c.symm ⟨B l, (hB l hl).1⟩) else none
  have hσ : ∀ l k, σ l = some k ↔ l ∈ J ∧ IsBranch (Z.support : Set W) (f l) x (c k) := by
    intro l k
    by_cases hl : l ∈ J
    · simp only [σ, dif_pos hl, Option.some.injEq]
      constructor
      · intro h
        refine ⟨hl, ?_⟩
        have : c k = ⟨B l, (hB l hl).1⟩ := by rw [← h]; simp
        rw [this]
        exact hB l hl
      · rintro ⟨-, hbk⟩
        have : (⟨B l, (hB l hl).1⟩ : comps (Z.support : Set W)) = c k :=
          Subtype.ext (hBu l hl _ hbk).symm
        rw [this]
        simp
    · simp only [σ, dif_neg hl]
      simp [hl]
  have hinj : Set.InjOn σ J := by
    intro l hl l' hl' h
    have hl₁ : l ∈ J := hl
    have hl₁' : l' ∈ J := hl'
    by_contra hne
    obtain ⟨k, hk⟩ : ∃ k, σ l = some k := ⟨c.symm ⟨B l, (hB l hl₁).1⟩, by simp only [σ, dif_pos hl₁]⟩
    have h1 := ((hσ l k).mp hk).2
    have h2 := ((hσ l' k).mp (h.symm.trans hk)).2
    exact branch_ne x U hxU f J hrsp hZU hl₁ hl₁' hne h1 h2 rfl
  have hnone : ∀ l, σ l = none ↔ l ∉ J := by
    intro l
    by_cases hl : l ∈ J <;> simp [σ, hl]
  have hspan : Ideal.span (Set.range fun l => algebraMap _ (locRing P.K (P.coord x hx)) (a l)) =
      Ideal.map (algebraMap _ (locRing P.K (P.coord x hx))) (ptIdeal (P.coord x hx)) := by
    have hr := ((P.rsp_iff x hx hcl (fun l => W.presheaf.germ U.1 x hxU (f l))).mp hrsp).1
    rw [← hr]
    exact span_range_eq_of_mul_unit _ _ (fun l => algebraMap _ _ (b l))
      (fun l => (isUnit_algebraMap_locRing_iff _ _ hpK _).mpr (hb l)) hab

  have hst : (Z.ideal P.affOpen).map (W.presheaf.germ P.V x hx).hom =
      Ideal.span {W.presheaf.germ U.1 x hxU (∏ i ∈ J, f i)} := by
    have h := stalkIdeal_eq Z U P.affOpen x hxU hx
    rw [hZU, Ideal.map_span, Set.image_singleton] at h
    exact h
  have e1 : W.presheaf.germ P.V x hx (P.secHom (∏ l ∈ J, a l)) =
      W.presheaf.germ U.1 x hxU (∏ i ∈ J, f i) *
        ∏ l ∈ J, W.presheaf.germ P.V x hx (P.secHom (b l)) := by
    simp only [map_prod, hgerm, Finset.prod_mul_distrib]
  have hprod : P.stalkEquiv x hx hcl (W.presheaf.germ U.1 x hxU (∏ i ∈ J, f i)) *
      algebraMap _ (locRing P.K (P.coord x hx)) (∏ l ∈ J, b l) =
        algebraMap _ (locRing P.K (P.coord x hx)) (∏ l ∈ J, a l) := by
    simp only [map_prod, ← Finset.prod_mul_distrib, hab]
  obtain ⟨hh, heval, hmbd, hlesp⟩ :=
    exists_den P x hx hcl hV (Z.ideal P.affOpen) J a b hb _ hst e1 hprod

  obtain ⟨O₁, hxO₁, -, hO₁⟩ := exists_open_comps x U hxU f J hrsp hZU
  have hnb := fun l => exists_nbhd_zeroLocus hxU hx (f l) (P.secHom (a l)) _ (hbu l) (hgerm l)
  choose O' hxO' hO' using hnb
  let Oset : Set W := (O₁ : Set W) ∩ P.V ∩ ⋂ l, (O' l : Set W)
  have hOo : IsOpen Oset :=
    (O₁.isOpen.inter P.V.isOpen).inter (isOpen_iInter_of_finite fun l => (O' l).isOpen)
  refine ⟨⟨a, J, hh, σ, hinj, hnone, hspan, heval, hmbd, hlesp⟩, ?_,
    ⟨Oset, hOo⟩, ⟨⟨hxO₁, hx⟩, Set.mem_iInter.mpr hxO'⟩, fun z hz => hz.1.2, ?_⟩
  · intro l hl
    have hl' : l ∈ J := hl
    refine ⟨c.symm ⟨B l, (hB l hl').1⟩, by show σ l = _; simp only [σ, dif_pos hl'], ?_⟩
    rw [Equiv.apply_symm_apply]
    exact isBranch_of_germ Z.support.isClosed hxU hx (hB l hl') _ (hgerm l)
  · intro k y hy hyO hcy
    have hyO' : y ∈ Oset := hyO
    have e2 : ∀ l, eval (P.coord y hy) (a l) = 0 ↔ y ∈ W.zeroLocus {f l} := by
      intro l
      rw [← mem_zeroLocus_secHom_iff P y hy hcy, hO' l y (Set.mem_iInter.mp hyO'.2 l)]
    have e1 : y ∈ (c k : Set W) ↔ y ∈ (c k : Set W) ∩ (O₁ : Set W) :=
      ⟨fun h => ⟨h, hyO'.1.1⟩, fun h => h.1⟩
    rw [e1, hO₁ (c k) (c k).2]
    show (y ∈ (O₁ : Set W) ∧ ∃ i ∈ J, IsBranch (Z.support : Set W) (f i) x (c k) ∧
      y ∈ W.zeroLocus {f i}) ↔ ∃ l, σ l = some k ∧ eval (P.coord y hy) (a l) = 0
    constructor
    · rintro ⟨-, i, hi, hbi, hyi⟩
      exact ⟨i, (hσ i k).mpr ⟨hi, hbi⟩, (e2 i).mpr hyi⟩
    · rintro ⟨l, hl, hev⟩
      obtain ⟨hlJ, hbl⟩ := (hσ l k).mp hl
      exact ⟨hyO'.1.1, l, hlJ, hbl, (e2 l).mp hev⟩
end ReciprocityTheory.AnForm.R
