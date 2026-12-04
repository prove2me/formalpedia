-- Prove2me | solution 1 for CrystallineSemistableComparison.B.P.cech_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:47:43.034701+00:00
-- url     : https://prove2.me/submissions/23f351eb-29fd-4b88-b008-d7d33fa84a8b

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_19.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FCechLoc
import Theorems.hex_20.hex_ae.Thm_CrystallineSemistableComparison_B_ClD_e1
import Theorems.hex_93.hex_e6.Thm_CrystallineSemistableComparison_B_ClD_res
import Theorems.hex_97.hex_11.Thm_CrystallineSemistableComparison_B_conjR_apply
import Theorems.hex_95.hex_fa.Thm_CrystallineSemistableComparison_B_conjR_bij
import Theorems.hex_7f.hex_f7.Thm_CrystallineSemistableComparison_B_cl_mmF
import Theorems.hex_1d.hex_f9.Thm_CrystallineSemistableComparison_Auxff_assoc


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
namespace CrystallineSemistableComparison.B.P
theorem _root_.solution : ∀ {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (F : C ⥤ ModuleCat.{w} R) {m : ℕ} (T' : C) (Lc : Finset (Fin m) → C) (lam : ∀ S, T' ⟶ Lc S) (Λ : {S : Finset (Fin m) // S.Nonempty} ⥤ C) (e : ∀ S, Λ.obj S = Lc S.1), (∀ S S' (h : S ⟶ S'), lam S.1 ≫ eqToHom (e S).symm ≫ Λ.map h = lam S'.1 ≫ eqToHom (e S').symm) → LocMod F T' Lc lam → (cx (Λ ⋙ F)).ResUpTo 1 (aug (Λ ⋙ F) fun S => (F.map (lam S.1 ≫ eqToHom (e S).symm)).hom) := by
  intro R _ C _ F m T' Lc lam Λ e hc L
  obtain ⟨B, f, hspan, ρ₀, ρ, lam_ρ, tr_ρ, unit, surj, ker⟩ := L
  let D : ClD (Λ ⋙ F) (F.obj T') B :=
    { ε := fun S => (F.map (lam S.1 ≫ eqToHom (e S).symm)).hom
      hε := fun S S' h x => by
        show (F.map (Λ.map h)).hom ((F.map (lam S.1 ≫ eqToHom (e S).symm)).hom x) = _
        rw [cl_mmF, Category.assoc, hc]
        rfl
      f := f
      span := hspan
      ρ₀ := ρ₀
      ρ := fun S => conjR F (e S) (ρ S.1)
      hρ := fun {S S'} h a x => by
        show (F.map (Λ.map h)).hom (conjR F (e S) (ρ S.1) a x) = conjR F (e S') (ρ S'.1) a ((F.map (Λ.map h)).hom x)
        rw [conjR_apply, conjR_apply]
        let t : Lc S.1 ⟶ Lc S'.1 := eqToHom (e S).symm ≫ Λ.map h ≫ eqToHom (e S')
        have ht : lam S.1 ≫ t = lam S'.1 := by
          rw [show lam S.1 ≫ t = (lam S.1 ≫ eqToHom (e S).symm ≫ Λ.map h) ≫ eqToHom (e S') by
            simp [t, Category.assoc], hc]
          simp
        have key := tr_ρ S.1 S'.1 t ht a ((F.map (eqToHom (e S))).hom x)
        have e1 : (F.map (eqToHom (e S'))).hom ((F.map (Λ.map h)).hom x) =
            (F.map t).hom ((F.map (eqToHom (e S))).hom x) := by
          rw [cl_mmF, cl_mmF]
          exact congrArg (fun φ => (F.map φ).hom x) (by simp [t])
        rw [e1, ← key, cl_mmF, cl_mmF]
        exact congrArg (fun φ => (F.map φ).hom _) (by simp [t])
      ερ := fun S a x => by
        show (F.map (lam S.1 ≫ eqToHom (e S).symm)).hom (ρ₀ a x) =
          conjR F (e S) (ρ S.1) a ((F.map (lam S.1 ≫ eqToHom (e S).symm)).hom x)
        rw [conjR_apply, cl_mmF, show (lam S.1 ≫ eqToHom (e S).symm) ≫ eqToHom (e S) = lam S.1 by simp,
          ← lam_ρ, cl_mmF]
      unit := fun S k hk => conjR_bij F (e S) (ρ S.1) (f k) (unit S.1 k hk)
      surj := fun S y => by
        obtain ⟨n, x, hx⟩ := surj S.1 ((F.map (eqToHom (e S))).hom y)
        refine ⟨n, x, ?_⟩
        show conjR F (e S) (ρ S.1) _ y = (F.map (lam S.1 ≫ eqToHom (e S).symm)).hom x
        rw [conjR_apply, hx, cl_mmF]
      ker := fun S x hx => by
        apply ker S.1 x
        have hx' : (F.map (lam S.1 ≫ eqToHom (e S).symm)).hom x = 0 := hx
        rw [show lam S.1 = (lam S.1 ≫ eqToHom (e S).symm) ≫ eqToHom (e S) by simp, ← cl_mmF, hx', map_zero] }
  exact D.res
end CrystallineSemistableComparison.B.P
