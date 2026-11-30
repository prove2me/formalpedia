-- Prove2me | solution 1 for GlobalTheory.CxCoh.TowerOne.tower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:25:29.351618+00:00
-- url     : https://prove2.me/submissions/c35bd84e-6d59-4261-8bd1-e5c3c5be6c27

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_1b.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TowerComplexLiftAndExtensionLemmasStatement
import Definitions.hex_e9.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_H1BijectiveOfExhaustingFiltration
import Theorems.hex_15.hex_ad.Thm_GlobalTheory_CxCoh_TowerOne_exists_cocycle_of_h0_surjective
import Theorems.hex_97.hex_cc.Thm_GlobalTheory_CxCoh_TowerOne_exists_primitive_of_h1_injective
import Theorems.hex_40.hex_e2.Thm_GlobalTheory_CxCoh_TowerOne_exists_cocycle_of_h1_surjective
import Theorems.hex_ae.hex_38.Thm_GlobalTheory_CxCoh_TowerOne_cx_D1_D0_eq_zero
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_3a.hex_53.Thm_GlobalTheory_CechDR_Hyp1_mk_surjective
import Theorems.hex_80.hex_54.Thm_GlobalTheory_CechDR_Hyp2_mk_surjective
import Theorems.hex_67.hex_1f.Thm_GlobalTheory_CechDR_IsPull1_zero
import Theorems.hex_1a.hex_79.Thm_GlobalTheory_CechDR_IsPull2_zero
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_63.hex_33.Thm_GlobalTheory_T_tower_complex_lift_and_extension_lemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory GlobalTheory.CxCoh
open GlobalTheory GlobalTheory.CxCoh GlobalTheory.CxCoh.TowerOne
open ObjectProperty
variable {C : Type 1} [Category.{0} C]
namespace GlobalTheory.CxCoh.TowerOne
theorem _root_.solution (K : Cx C) (Q : ℕ → ObjectProperty C) (hQ : ∀ n, Q n ≤ Q (n + 1))
    (hex : ∀ T, ∃ n, Q n T)
    (h0s : ∀ n, Function.Surjective ((K.res (Q (n + 1)).ι).resMap (ιOfLE (hQ n))).h0)
    (h1b : ∀ n, Function.Bijective ((K.res (Q (n + 1)).ι).resMap (ιOfLE (hQ n))).h1) :
    Function.Bijective (K.resMap (Q 0).ι).h1 := by
  have ml := GlobalTheory.T.tower_complex_lift_and_extension_lemmas
  have hle : ∀ n k T, Q n T → Q (n + k) T := by
    intro n k T h
    induction k with
    | zero => exact h
    | succ k ih => exact hQ (n + k) T ih
  have hle' : ∀ n m, n ≤ m → ∀ T, Q n T → Q m T := by
    intro n m hnm T h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    exact hle n k T h
  have hex2 : ∀ T T', ∃ n, Q n T ∧ Q n T' := by
    intro T T'
    obtain ⟨n, h⟩ := hex T
    obtain ⟨n', h'⟩ := hex T'
    exact ⟨max n n', hle' _ _ (le_max_left _ _) _ h, hle' _ _ (le_max_right _ _) _ h'⟩
  have hex3 : ∀ T T' T'', ∃ n, Q n T ∧ Q n T' ∧ Q n T'' := by
    intro T T' T''
    obtain ⟨n, h, h'⟩ := hex2 T T'
    obtain ⟨n', h''⟩ := hex T''
    exact ⟨max n n', hle' _ _ (le_max_left _ _) _ h, hle' _ _ (le_max_left _ _) _ h',
      hle' _ _ (le_max_right _ _) _ h''⟩
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨z, hz⟩, rfl⟩ := QuotientAddGroup.mk_surjective x
    have hx' : (K.resMap (Q 0).ι).p1 z ∈ (K.res (Q 0).ι).D0.range := by
      change (QuotientAddGroup.mk ((K.resMap (Q 0).ι).z1 ⟨z, hz⟩) : (K.res (Q 0).ι).H1) = 0 at hx
      rw [QuotientAddGroup.eq_zero_iff] at hx
      exact hx
    have hb : ∀ n, ∃ a, (K.res (Q n).ι).D0 a = (K.resMap (Q n).ι).p1 z := by
      intro n
      induction n with
      | zero => exact hx'
      | succ n ih =>
        obtain ⟨g, hg⟩ := ih
        exact exists_primitive_of_h1_injective _ (h1b n).1 ((K.resMap (Q (n + 1)).ι).p1 z)
          ((K.resMap (Q (n + 1)).ι).z1 ⟨z, hz⟩).2 g hg.symm
    obtain ⟨a, has, had⟩ := ml.1 (fun _ ↦ PUnit) (fun n ↦ (K.res (Q n).ι).M0.c0)
      (fun n ↦ (K.res (Q n).ι).T1) (fun _ ↦ 0) (fun n ↦ (K.res (Q n).ι).D0) (fun _ ↦ 0)
      (fun n ↦ ((K.res (Q (n + 1)).ι).resMap (ιOfLE (hQ n))).p0)
      (fun n ↦ ((K.res (Q (n + 1)).ι).resMap (ιOfLE (hQ n))).p1)
      (fun n x ↦ by simp) (fun n x ↦ by simp)
      (fun n x ↦ ((K.res (Q (n + 1)).ι).resMap (ιOfLE (hQ n))).pullback_firstDifferential x)
      (fun n x ↦ ⟨PUnit.unit, Subsingleton.elim _ _⟩)
      (fun n a ha ↦ by
        obtain ⟨g, hg0, hg⟩ := exists_cocycle_of_h0_surjective _ (h0s n) a ha
        exact ⟨g, 0, hg0, by simpa using hg.symm⟩)
      (fun n ↦ (K.resMap (Q n).ι).p1 z) (fun n ↦ rfl) hb
    have hs : ∀ j (X : (Q j).FullSubcategory), a (j + 1) ⟨X.obj, hQ j _ X.property⟩ = a j X :=
      fun j X ↦ congrFun (has j) X
    have ha_le : ∀ n k T (h : Q n T) (h' : Q (n + k) T), a (n + k) ⟨T, h'⟩ = a n ⟨T, h⟩ := by
      intro n k T h h'
      induction k with
      | zero => rfl
      | succ k ih => exact (hs (n + k) ⟨T, hle n k T h⟩).trans (ih _)
    have ha_any : ∀ n m T (h : Q n T) (h' : Q m T), a n ⟨T, h⟩ = a m ⟨T, h'⟩ := by
      intro n m T h h'
      rcases le_total n m with hnm | hmn
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
        exact (ha_le n k T h h').symm
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
        exact ha_le m k T h' h
    let g : K.M0.c0 := fun T ↦ a (Classical.choose (hex T)) ⟨T, Classical.choose_spec (hex T)⟩
    have hg : ∀ n T (h : Q n T), g T = a n ⟨T, h⟩ := fun n T h ↦ ha_any _ _ _ _ _
    have hgz : K.D0 g = z := by
      refine Prod.ext ?_ ?_
      · funext T T' φ
        obtain ⟨n, h, h'⟩ := hex2 T T'
        have e := congrArg (fun w ↦ w.1 ⟨T, h⟩ ⟨T', h'⟩ (homMk φ)) (had n)
        show g T' - K.M0.map φ (g T) = z.1 T T' φ
        rw [hg n T h, hg n T' h']
        exact e
      · funext T
        obtain ⟨n, h⟩ := hex T
        have e := congrArg (fun w ↦ w.2 ⟨T, h⟩) (had n)
        show K.d0 T (g T) = z.2 T
        rw [hg n T h]
        exact e
    change (QuotientAddGroup.mk ⟨z, hz⟩ : K.H1) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    exact ⟨g, hgz⟩
  · intro y
    obtain ⟨⟨z0, hz0⟩, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨b, hb0, hbZ, hbt⟩ := ml.2 (fun n ↦ (K.res (Q n).ι).M0.c0) (fun n ↦ (K.res (Q n).ι).T1)
      (fun n ↦ (K.res (Q n).ι).Z1) (fun n ↦ (K.res (Q n).ι).D0)
      (fun n ↦ ((K.res (Q (n + 1)).ι).resMap (ιOfLE (hQ n))).p0)
      (fun n ↦ ((K.res (Q (n + 1)).ι).resMap (ιOfLE (hQ n))).p1)
      (fun n x ↦ cx_D1_D0_eq_zero _ x)
      (fun n x ↦ ((K.res (Q (n + 1)).ι).resMap (ιOfLE (hQ n))).pullback_firstDifferential x)
      (fun n g ↦ by
        classical
        refine ⟨fun X ↦ if h : Q n X.obj then g ⟨X.obj, h⟩ else 0, ?_⟩
        funext X
        show (if h : Q n X.obj then g ⟨X.obj, h⟩ else 0) = g X
        rw [dif_pos X.property])
      (fun n x hx ↦ (((K.res (Q (n + 1)).ι).resMap (ιOfLE (hQ n))).z1 ⟨x, hx⟩).2)
      (fun n b hb ↦ by
        obtain ⟨z, hz, g, e⟩ := exists_cocycle_of_h1_surjective _ (h1b n).2 b hb
        exact ⟨z, hz, g, e⟩)
      z0 hz0
    have hb1 : ∀ j (X Y : (Q j).FullSubcategory) (f : X ⟶ Y),
        (b (j + 1)).1 ⟨X.obj, hQ j _ X.property⟩ ⟨Y.obj, hQ j _ Y.property⟩ (homMk f.hom) = (b j).1 X Y f :=
      fun j X Y f ↦ congrArg (fun w ↦ w.1 X Y f) (hbt j)
    have hb2 : ∀ j (X : (Q j).FullSubcategory), (b (j + 1)).2 ⟨X.obj, hQ j _ X.property⟩ = (b j).2 X :=
      fun j X ↦ congrArg (fun w ↦ w.2 X) (hbt j)
    have hb1_le : ∀ n k T T' (h : Q n T) (h' : Q n T') (h2 : Q (n + k) T) (h2' : Q (n + k) T') (φ : T ⟶ T'),
        (b (n + k)).1 ⟨T, h2⟩ ⟨T', h2'⟩ (homMk φ) = (b n).1 ⟨T, h⟩ ⟨T', h'⟩ (homMk φ) := by
      intro n k T T' h h' h2 h2' φ
      induction k with
      | zero => rfl
      | succ k ih => exact (hb1 (n + k) ⟨T, hle n k T h⟩ ⟨T', hle n k T' h'⟩ (homMk φ)).trans (ih _ _)
    have hb2_le : ∀ n k T (h : Q n T) (h2 : Q (n + k) T), (b (n + k)).2 ⟨T, h2⟩ = (b n).2 ⟨T, h⟩ := by
      intro n k T h h2
      induction k with
      | zero => rfl
      | succ k ih => exact (hb2 (n + k) ⟨T, hle n k T h⟩).trans (ih _)
    have hb1_any : ∀ n m T T' (h : Q n T) (h' : Q n T') (h2 : Q m T) (h2' : Q m T') (φ : T ⟶ T'),
        (b n).1 ⟨T, h⟩ ⟨T', h'⟩ (homMk φ) = (b m).1 ⟨T, h2⟩ ⟨T', h2'⟩ (homMk φ) := by
      intro n m T T' h h' h2 h2' φ
      rcases le_total n m with hnm | hmn
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
        exact (hb1_le n k T T' h h' h2 h2' φ).symm
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
        exact hb1_le m k T T' h2 h2' h h' φ
    have hb2_any : ∀ n m T (h : Q n T) (h2 : Q m T), (b n).2 ⟨T, h⟩ = (b m).2 ⟨T, h2⟩ := by
      intro n m T h h2
      rcases le_total n m with hnm | hmn
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
        exact (hb2_le n k T h h2).symm
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
        exact hb2_le m k T h2 h
    let c : K.T1 := (fun T T' φ ↦ (b (Classical.choose (hex2 T T'))).1
        ⟨T, (Classical.choose_spec (hex2 T T')).1⟩ ⟨T', (Classical.choose_spec (hex2 T T')).2⟩ (homMk φ),
      fun T ↦ (b (Classical.choose (hex T))).2 ⟨T, Classical.choose_spec (hex T)⟩)
    have hc1 : ∀ n T T' (h : Q n T) (h' : Q n T') (φ : T ⟶ T'),
        c.1 T T' φ = (b n).1 ⟨T, h⟩ ⟨T', h'⟩ (homMk φ) := fun n T T' h h' φ ↦ hb1_any _ _ _ _ _ _ _ _ _
    have hc2 : ∀ n T (h : Q n T), c.2 T = (b n).2 ⟨T, h⟩ := fun n T h ↦ hb2_any _ _ _ _ _
    have hc : c ∈ K.Z1 := by
      show K.D1 c = 0
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · funext T T' T'' φ ψ
        obtain ⟨n, h, h', h''⟩ := hex3 T T' T''
        have e := congrArg (fun w ↦ w.1 ⟨T, h⟩ ⟨T', h'⟩ ⟨T'', h''⟩ (homMk φ) (homMk ψ))
          (hbZ n : (K.res (Q n).ι).D1 (b n) = 0)
        show K.M0.map ψ (c.1 T T' φ) - c.1 T T'' (φ ≫ ψ) + c.1 T' T'' ψ = 0
        rw [hc1 n T T' h h', hc1 n T T'' h h'', hc1 n T' T'' h' h'']
        exact e
      · funext T T' φ
        obtain ⟨n, h, h'⟩ := hex2 T T'
        have e := congrArg (fun w ↦ w.2.1 ⟨T, h⟩ ⟨T', h'⟩ (homMk φ))
          (hbZ n : (K.res (Q n).ι).D1 (b n) = 0)
        show c.2 T' - K.M1.map φ (c.2 T) - K.d0 T' (c.1 T T' φ) = 0
        rw [hc1 n T T' h h', hc2 n T h, hc2 n T' h']
        exact e
      · funext T
        obtain ⟨n, h⟩ := hex T
        have e := congrArg (fun w ↦ w.2.2 ⟨T, h⟩) (hbZ n : (K.res (Q n).ι).D1 (b n) = 0)
        show K.d1 T (c.2 T) = 0
        rw [hc2 n T h]
        exact e
    refine ⟨QuotientAddGroup.mk ⟨c, hc⟩, ?_⟩
    change (QuotientAddGroup.mk ((K.resMap (Q 0).ι).z1 ⟨c, hc⟩) : (K.res (Q 0).ι).H1) = _
    congr 1
    apply Subtype.ext
    show (K.resMap (Q 0).ι).p1 c = z0
    rw [← hb0]
    refine Prod.ext ?_ ?_
    · funext X Y f
      exact hc1 0 X.obj Y.obj X.property Y.property f.hom
    · funext X
      exact hc2 0 X.obj X.property
end GlobalTheory.CxCoh.TowerOne
