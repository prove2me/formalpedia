-- Prove2me | solution 1 for CrystallineSemistableComparison.B.zariski_cocycle_refinement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T12:41:32.49517+00:00
-- url     : https://prove2.me/submissions/e5b93e29-e958-453d-9102-e77711d75ec0

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_19.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FCechLoc
import Definitions.hex_5e.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FibInit
import Definitions.hex_93.hex_0a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FRiCalc
import Definitions.hex_9e.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_ZariskiCocycleRefinement
import Theorems.hex_37.hex_5b.Thm_CrystallineSemistableComparison_B_zar_d_aug
import Theorems.hex_1d.hex_f9.Thm_CrystallineSemistableComparison_Auxff_assoc
import Theorems.hex_20.hex_ae.Thm_CrystallineSemistableComparison_B_ClD_e1
import Theorems.hex_72.hex_a8.Thm_CrystallineSemistableComparison_B_P_cech_loc
import Theorems.hex_17.hex_16.Thm_CrystallineSemistableComparison_P_adj
import Theorems.hex_41.hex_ee.Thm_CrystallineSemistableComparison_P_res_transfer
import Theorems.hex_35.hex_09.Thm_CrystallineSemistableComparison_P_upTo_alg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
universe w w' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.B
namespace CrystallineSemistableComparison.B
theorem _root_.solution {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (F : C ⥤ ModuleCat.{w} R)
    {E : Type*} [Category E] (τ : E ⥤ C) [τ.Faithful] {T T' : C} (φ : T ⟶ T')
    (ψ : ∀ e, T' ⟶ τ.obj e) (hψ : ∀ {e e' : E} (f : e ⟶ e'), ψ e ≫ τ.map f = ψ e')
    {m : ℕ} (V : Fin m → ∀ ⦃T'' : C⦄, (T ⟶ T'') → Prop)
    (hV : ∀ k ⦃T₁ T₂ : C⦄ (ψ : T ⟶ T₁) (χ : T₁ ⟶ T₂), V k ψ → V k (ψ ≫ χ))
    (hE : ∀ e, ∃ k, V k (φ ≫ ψ e))
    (Lc : Finset (Fin m) → C) (lam : ∀ S, T' ⟶ Lc S)
    (h1 : ∀ S, ∀ k ∈ S, V k (φ ≫ lam S))
    (h2 : ∀ S (T'' : C) (ψ : T' ⟶ T''), (∀ k ∈ S, V k (φ ≫ ψ)) → ∃! χ : Lc S ⟶ T'', lam S ≫ χ = ψ)
    (hL : LocMod F T' Lc lam)
    (hfull : ∀ (e e' : E) (χ : τ.obj e ⟶ τ.obj e'), ψ e ≫ χ = ψ e' → ∃ f : e ⟶ e', τ.map f = χ)
    (obj : {S : Finset (Fin m) // S.Nonempty} → E) (eo : ∀ S, τ.obj (obj S) = Lc S.1)
    (hobj : ∀ S, ψ (obj S) = lam S.1 ≫ eqToHom (eo S).symm) :
    (cx (τ ⋙ F)).ResUpTo 1 (aug (τ ⋙ F) fun e => (F.map (ψ e)).hom) := by
  classical

  have hVe : ∀ S (e : E) (f : obj S ⟶ e), ∀ k ∈ S.1, V k (φ ≫ ψ e) := by
    intro S e f k hk
    have := hV k _ (eqToHom (eo S).symm ≫ τ.map f) (h1 S.1 k hk)
    rwa [Category.assoc, ← Category.assoc (lam S.1), ← hobj, hψ] at this
  have hsub : ∀ S (e : E), Subsingleton (obj S ⟶ e) := by
    intro S e
    refine ⟨fun f g => τ.map_injective ?_⟩
    have hf : lam S.1 ≫ (eqToHom (eo S).symm ≫ τ.map f) = ψ e := by
      rw [← Category.assoc, ← hobj, hψ]
    have hg : lam S.1 ≫ (eqToHom (eo S).symm ≫ τ.map g) = ψ e := by
      rw [← Category.assoc, ← hobj, hψ]
    have := (h2 S.1 _ (ψ e) (hVe S e f)).unique hf hg
    exact (cancel_epi _).1 this
  have hex : ∀ S (e : E), (∀ k ∈ S.1, V k (φ ≫ ψ e)) → Nonempty (obj S ⟶ e) := by
    intro S e h
    obtain ⟨χ, hχ, -⟩ := h2 S.1 _ (ψ e) h
    obtain ⟨f, -⟩ := hfull (obj S) e (eqToHom (eo S) ≫ χ) (by rw [hobj]; simpa using hχ)
    exact ⟨f⟩
  let U : E ⥤ {S : Finset (Fin m) // S.Nonempty} :=
    { obj := fun e => ⟨Finset.univ.filter (fun k => V k (φ ≫ ψ e)), by
          obtain ⟨k, hk⟩ := hE e
          exact ⟨k, by simpa using hk⟩⟩
      map := fun {e e'} f => homOfLE (by
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          have := hV k _ (τ.map f) hk
          rwa [Category.assoc, hψ] at this) }
  have hU : ∀ (S : {S : Finset (Fin m) // S.Nonempty}) (e : E), S.1 ⊆ (U.obj e).1 ↔ ∀ k ∈ S.1, V k (φ ≫ ψ e) := by
    intro S e
    constructor
    · intro h k hk
      have := h hk
      simpa [U] using this
    · intro h k hk
      simpa [U] using h k hk
  let Λ : {S : Finset (Fin m) // S.Nonempty} ⥤ E :=
    { obj := obj
      map := fun {S S'} h => Classical.choice (hex S (obj S') (fun k hk =>
          hVe S' (obj S') (𝟙 _) k (leOfHom h hk)))
      map_id := fun S => (hsub S (obj S)).elim _ _
      map_comp := fun {S _ _} _ _ => (hsub S _).elim _ _ }
  let adjn : Λ ⊣ U := Adjunction.mkOfHomEquiv
    { homEquiv := fun S e =>
        { toFun := fun f => homOfLE ((hU S e).2 (hVe S e f))
          invFun := fun h => Classical.choice (hex S e ((hU S e).1 (leOfHom h)))
          left_inv := fun f => (hsub S e).elim _ _
          right_inv := fun h => Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm := fun {S _ _} _ _ => (hsub S _).elim _ _
      homEquiv_naturality_right := fun _ _ => Subsingleton.elim _ _ }
  have hA := CrystallineSemistableComparison.P.adj (τ ⋙ F) Λ U adjn
  have hB := CrystallineSemistableComparison.B.P.cech_loc F T' Lc lam (Λ ⋙ τ) eo (fun S S' h => by
    rw [← Category.assoc, ← hobj, ← hobj]
    exact hψ (Λ.map h)) hL
  have hup : ∀ n, UpTo (1 : R) ((Mor.restrict (τ ⋙ F) Λ).hom.mapH n) := fun n =>
    ((CrystallineSemistableComparison.P.upTo_alg ((Mor.restrict (τ ⋙ F) Λ).hom.mapH n)
      LinearMap.id 1 1).2.2.2.2).2 (hA n)
  have hd : ∀ x, (cx (τ ⋙ F)).d 0 (aug (τ ⋙ F) (fun e => (F.map (ψ e)).hom) x) = 0 :=
    zar_d_aug (τ ⋙ F) _ (fun {e e'} f x => by
      change (F.map (τ.map f)).hom ((F.map (ψ e)).hom x) = (F.map (ψ e')).hom x
      rw [← hψ f, F.map_comp]
      rfl)
  have e1 : (Mor.restrict (τ ⋙ F) Λ).hom.f 0 ∘ₗ aug (τ ⋙ F) (fun e => (F.map (ψ e)).hom) =
      aug ((Λ ⋙ τ) ⋙ F) fun S => (F.map (lam S.1 ≫ eqToHom (eo S).symm)).hom := by
    apply LinearMap.ext
    intro x
    funext s
    change (F.map (ψ (obj (s.obj (Fin.last 0))))).hom x = _
    rw [hobj]
    rfl
  have := ((CrystallineSemistableComparison.P.res_transfer (Mor.restrict (τ ⋙ F) Λ).hom
    (aug (τ ⋙ F) fun e => (F.map (ψ e)).hom) 1 1 hup).2 hd (by rw [e1]; exact hB))
  rwa [mul_one] at this
end CrystallineSemistableComparison.B
