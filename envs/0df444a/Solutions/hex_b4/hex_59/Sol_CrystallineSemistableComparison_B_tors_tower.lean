-- Prove2me | solution 1 for CrystallineSemistableComparison.B.tors_tower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T19:05:02.908072+00:00
-- url     : https://prove2.me/submissions/5d658c4c-0ffd-4534-985e-a8c3f1f292d0

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_7f.hex_e8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_GamDat
import Definitions.hex_70.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FKstep
import Definitions.hex_71.hex_df.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FTors
import Theorems.hex_c9.hex_cf.Thm_CrystallineSemistableComparison_B_torsRLe_transfer
import Theorems.hex_31.hex_08.Thm_CrystallineSemistableComparison_B_torsStep_apply
import Theorems.hex_06.hex_30.Thm_P2M_CrystallineSemistableComparison_B_tors_pow___1cc606e8a87e
import Theorems.hex_94.hex_1b.Thm_CrystallineSemistableComparison_B_tors_istep
import Theorems.hex_da.hex_95.Thm_CrystallineSemistableComparison_B_torsStep_gen
import Theorems.hex_1d.hex_f9.Thm_CrystallineSemistableComparison_Auxff_assoc
import Theorems.hex_a8.hex_91.Thm_CrystallineSemistableComparison_B_P_kstep
import Theorems.hex_d7.hex_57.Thm_CrystallineSemistableComparison_P_initial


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
theorem _root_.solution {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
    (F : C ⥤ ModuleCat.{w} R) (j : C' ⥤ C) (U : UF C) (L : Line j U) (s : R) (n : ℕ)
    (hA : ∀ T, Acyc1 s (F.map (L.i.app T)).hom (F.map (L.γ.app T)).hom) (T : C) :
    ∀ e : ℕ, ∃ (S : C) (ir : T ⟶ S) (η : Fin e → U.U S) (g : Gam e →* End S),
      (∀ a, ir ≫ (g a : S ⟶ S) = ir) ∧
      (∀ a k, U.map (g a : S ⟶ S) (η k) = U.q S ^ (Multiplicative.toAdd a k) * η k) ∧
      (∀ (t' : C') (φ : T ⟶ j.obj t') (b : Fin e → U.U (j.obj t')),
        ∃! ψ : S ⟶ j.obj t', ir ≫ ψ = φ ∧ ∀ k, U.map ψ (η k) = b k) ∧
      torsRLe (cx (SingleObj.functor g ⋙ F)) (s ^ (e * (2 * n + 5))) n
        (aug (SingleObj.functor g ⋙ F) fun _ => (F.map ir).hom) := by
  intro e
  induction e with
  | zero =>
    have : ∀ Y : SingleObj (Gam 0), Unique (SingleObj.star (Gam 0) ⟶ Y) := fun Y =>
      ⟨⟨(1 : Gam 0)⟩, fun a => show (a : Fin 0 → ℕ) = (1 : Gam 0) from funext fun k => k.elim0⟩
    have hI : Limits.IsInitial (SingleObj.star (Gam 0)) := Limits.IsInitial.ofUnique _
    refine ⟨T, 𝟙 T, fun k => k.elim0, 1, fun a => Category.comp_id _, fun a k => k.elim0,
      fun t' φ b => ⟨φ, ⟨Category.id_comp _, fun k => k.elim0⟩, fun ψ h => by rw [← h.1, Category.id_comp]⟩, ?_⟩
    have h := CrystallineSemistableComparison.P.initial (SingleObj.functor (1 : Gam 0 →* End T) ⋙ F) _ hI
    rw [zero_mul, pow_zero]
    exact ⟨h.1, h.2.1, h.2.2.1, fun i _ => h.2.2.2 i⟩
  | succ e ih =>
    obtain ⟨S, ir, η, g, h1, h2, h3, h4⟩ := ih
    refine ⟨L.Ξ.obj S, ir ≫ L.i.app S, Fin.lastCases (L.η S) (fun k => U.map (L.i.app S) (η k)), torsStep L g,
      fun a => ?_, fun a k => ?_, fun t' φ b => ?_, ?_⟩
    · rw [Category.assoc, tors_istep, ← Category.assoc, h1]
    · refine Fin.lastCases ?_ (fun k => ?_) k
      · simp only [Fin.lastCases_last]
        rw [torsStep_apply, U.map_comp, tors_pow_η, map_mul, map_pow, U.map_q, L.map_η]
      · simp only [Fin.lastCases_castSucc]
        rw [← U.map_comp, tors_istep, U.map_comp]
        erw [h2 (torsPi e a) k]
        rw [map_mul, map_pow, U.map_q]
        rfl
    · obtain ⟨χ, ⟨hχ1, hχ2⟩, hχu⟩ := h3 t' φ (fun k => b k.castSucc)
      obtain ⟨ψ, ⟨hψ1, hψ2⟩, hψu⟩ := L.univ S t' χ (b (Fin.last e))
      refine ⟨ψ, ⟨by rw [Category.assoc, hψ1, hχ1], fun k => ?_⟩, fun ψ' h' => ?_⟩
      · refine Fin.lastCases ?_ (fun k => ?_) k
        · simp only [Fin.lastCases_last]; exact hψ2
        · simp only [Fin.lastCases_castSucc]; rw [← U.map_comp, hψ1]; exact hχ2 k
      · refine hψu ψ' ⟨hχu _ ⟨by rw [← Category.assoc]; exact h'.1, fun k => ?_⟩, ?_⟩
        · have := h'.2 k.castSucc
          simp only [Fin.lastCases_castSucc] at this
          rw [← U.map_comp] at this
          exact this
        · have := h'.2 (Fin.last e)
          simp only [Fin.lastCases_last] at this
          exact this
    · have hk := CrystallineSemistableComparison.B.P.kstep (SingleObj.functor g ⋙ F) (SingleObj.functor (torsStep L g) ⋙ F) (torsPi e)
        (fun a k => rfl) (F.map (L.i.app S)).hom (fun a x => by
          have h := congrArg (fun f => (F.map f).hom x) (tors_istep L g a)
          simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at h
          exact h.symm) s
        (by
          change Acyc1 s (F.map (L.i.app S)).hom (F.map (torsStep L g (gen (Fin.last e)))).hom
          rw [torsStep_gen]
          exact hA S) (n + 1)
      have ht := torsRLe.transfer _ (hk 0 (Nat.zero_le _)).1 (fun k hk' => (hk k hk').2) h4
      rw [← pow_add] at ht
      rw [show (e + 1) * (2 * n + 5) = e * (2 * n + 5) + (2 * (n + 1) + 3) by ring]
      convert ht using 1
      refine LinearMap.ext fun x => funext fun c => ?_
      change (F.map (ir ≫ L.i.app S)).hom x = (F.map (L.i.app S)).hom ((F.map ir).hom x)
      rw [F.map_comp]
      rfl
end CrystallineSemistableComparison.B
