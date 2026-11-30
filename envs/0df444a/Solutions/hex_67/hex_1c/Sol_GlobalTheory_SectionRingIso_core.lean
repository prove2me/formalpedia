-- Prove2me | solution 1 for GlobalTheory.SectionRingIso.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:57:51.528305+00:00
-- url     : https://prove2.me/submissions/4362990c-f7d5-4c81-b06f-55b9c897ef79

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_1c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRing
import Theorems.hex_95.hex_33.Thm_GlobalTheory_SectionRingIso_stalkMap_gs
import Theorems.hex_a8.hex_3d.Thm_GlobalTheory_SectionRingIso_mem_ch
import Theorems.hex_77.hex_72.Thm_GlobalTheory_SectionRingIso_vl_trans
import Theorems.hex_a9.hex_dd.Thm_GlobalTheory_SectionRingIso_exists_mul
import Theorems.hex_e6.hex_aa.Thm_GlobalTheory_SectionRingIso_mem_iff_isUnit
import Theorems.hex_d2.hex_6b.Thm_GlobalTheory_SectionRingIso_alg_iff
import Theorems.hex_27.hex_d3.Thm_GlobalTheory_SectionRingIso_exists_loc
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.SectionRingIso
open ReciprocityTheory.ChartRestriction.G.Geo.Tor TopologicalSpace
variable {X X' Y Z : Scheme.{0}}
private theorem core_lemma {X X' : Scheme.{0}} {L : LB X} {L' : LB X'} (θ : ∀ n : ℕ, 1 ≤ n → H0 L' n → H0 L n)
    (hmul : ∀ (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (a : H0 L' n) (b : H0 L' m) (d : H0 L' (n + m)),
      (∀ j : Fin 1 → L'.ι, (show Γ(X', ch L' j) from d.f j) =
        (show Γ(X', ch L' j) from a.f j) * (show Γ(X', ch L' j) from b.f j)) →
      ∀ j : Fin 1 → L.ι, (show Γ(X, ch L j) from (θ (n + m) (hn.trans (Nat.le_add_right n m)) d).f j) =
        (show Γ(X, ch L j) from (θ n hn a).f j) * (show Γ(X, ch L j) from (θ m hm b).f j))
    (Φ : X' ⟶ X) (hD : ∀ (n : ℕ) (hn : 1 ≤ n) (b : H0 L' n), Φ ⁻¹ᵁ nonzeroLocus (θ n hn b) = nonzeroLocus b)
    (hc : ∀ (n : ℕ) (hn : 1 ≤ n) (a b : H0 L' n) (x : X') (j : Fin 1 → L.ι) (k : Fin 1 → L'.ι),
      x ∈ nonzeroLocus b → Φ x ∈ L.U (j 0) → x ∈ L'.U (k 0) →
      vl (θ n hn a) Φ x j * vl b (𝟙 X') x k = vl (θ n hn b) Φ x j * vl a (𝟙 X') x k) (x : X') (J : Fin 1 → L.ι) (K : Fin 1 → L'.ι)
    (hJ : Φ x ∈ L.U (J 0)) (hK : x ∈ L'.U (K 0)) {n : ℕ} (hn : 1 ≤ n) (a : H0 L' n) (b : H0 L' (n + 1))
    (ha : x ∈ nonzeroLocus a) (hb : x ∈ nonzeroLocus b) (u : X'.presheaf.stalk x) :
    (∀ (k : ℕ) (hk : 1 ≤ k) (s : H0 L' k), vl (θ k hk s) Φ x J = u ^ k * vl s (𝟙 X') x K) ↔
      u * (vl (θ n hn a) Φ x J * vl b (𝟙 X') x K) =
        vl (θ (n + 1) (Nat.le_add_left 1 n) b) Φ x J * vl a (𝟙 X') x K := by
  have hJc : Φ x ∈ ch L J := mem_ch.2 hJ
  have hKc : x ∈ ch L' K := mem_ch.2 hK
  refine alg_iff (fun k hk s => vl (θ k hk s) Φ x J) (fun k hk s => vl s (𝟙 X') x K) ?_ ?_ hn a b ?_ ?_ u
  · intro n m hn hm a b
    obtain ⟨d, hd⟩ := exists_mul a b
    refine ⟨d, ?_, ?_⟩
    · have e := hmul n m hn hm a b d hd J
      dsimp only at e
      simp only [vl]
      erw [e, gs_mul _ x _ hJc]
    · have e := hd K
      dsimp only at e
      simp only [vl]
      erw [e, gs_mul _ x _ hKc]
  · intro n hn a b hu
    exact hc n hn a b x J K ((mem_iff_isUnit b (𝟙 X') x hK).2 hu) hJ hK
  · have h1 : x ∈ Φ ⁻¹ᵁ nonzeroLocus (θ n hn a) := by rw [hD]; exact ha
    exact (mem_iff_isUnit (θ n hn a) Φ x hJ).1 h1
  · exact (mem_iff_isUnit b (𝟙 X') x hK).1 hb
end GlobalTheory.SectionRingIso
end
end

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.SectionRingIso
open ReciprocityTheory.ChartRestriction.G.Geo.Tor TopologicalSpace
variable {X X' Y Z : Scheme.{0}}
namespace GlobalTheory.SectionRingIso
theorem _root_.solution {L : LB X} {L' : LB X'} (θ : ∀ n : ℕ, 1 ≤ n → H0 L' n → H0 L n)
    (hmul : ∀ (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (a : H0 L' n) (b : H0 L' m) (d : H0 L' (n + m)),
      (∀ j : Fin 1 → L'.ι, (show Γ(X', ch L' j) from d.f j) =
        (show Γ(X', ch L' j) from a.f j) * (show Γ(X', ch L' j) from b.f j)) →
      ∀ j : Fin 1 → L.ι, (show Γ(X, ch L j) from (θ (n + m) (hn.trans (Nat.le_add_right n m)) d).f j) =
        (show Γ(X, ch L j) from (θ n hn a).f j) * (show Γ(X, ch L j) from (θ m hm b).f j))
    (Φ : X' ⟶ X) (hD : ∀ (n : ℕ) (hn : 1 ≤ n) (b : H0 L' n), Φ ⁻¹ᵁ nonzeroLocus (θ n hn b) = nonzeroLocus b)
    (hc : ∀ (n : ℕ) (hn : 1 ≤ n) (a b : H0 L' n) (x : X') (j : Fin 1 → L.ι) (k : Fin 1 → L'.ι),
      x ∈ nonzeroLocus b → Φ x ∈ L.U (j 0) → x ∈ L'.U (k 0) →
      vl (θ n hn a) Φ x j * vl b (𝟙 X') x k = vl (θ n hn b) Φ x j * vl a (𝟙 X') x k)
    (hcov : ∀ x : X', ∃ (n : ℕ) (_ : 1 ≤ n) (a : H0 L' n) (b : H0 L' (n + 1)),
      x ∈ nonzeroLocus a ∧ x ∈ nonzeroLocus b) :
    ∃ w : LB.Iso L' (L.pull Φ), w.IsGen ∧ ∀ (Z : Scheme.{0}) (r : Z ⟶ X') (z : Z) (j : L.ι) (k : L'.ι),
      Φ (r z) ∈ L.U j → r z ∈ L'.U k → ∀ (n : ℕ) (hn : 1 ≤ n) (a : H0 L' n),
      vl (θ n hn a) (r ≫ Φ) z (fun _ => j) = (gw w r z j k).val ^ n * vl a r z (fun _ => k) := by
  classical

  let J : ((L.pull Φ).div L').ι → Fin 1 → L.ι := fun p _ => p.1 PUnit.unit
  let K : ((L.pull Φ).div L').ι → Fin 1 → L'.ι := fun p _ => p.2
  have hJ : ∀ p, ∀ x ∈ ((L.pull Φ).div L').U p, Φ x ∈ L.U (J p 0) := by
    intro p x hx
    have h1 : x ∈ L.wchart (fun _ : PUnit => Φ) p.1 := hx.1
    unfold LB.wchart at h1
    simp only [TopologicalSpace.Opens.mem_mk, Set.mem_iInter, Set.mem_preimage] at h1
    exact h1 PUnit.unit
  have hK : ∀ p, ∀ x ∈ ((L.pull Φ).div L').U p, x ∈ L'.U (K p 0) := fun p x hx => hx.2
  have unitT : ∀ p {m : ℕ} (hm : 1 ≤ m) (s : H0 L' m) (y : X'), y ∈ ((L.pull Φ).div L').U p →
      y ∈ nonzeroLocus s → IsUnit (vl (θ m hm s) Φ y (J p)) := by
    intro p m hm s y hy hs
    have h1 : y ∈ Φ ⁻¹ᵁ nonzeroLocus (θ m hm s) := by rw [hD]; exact hs
    exact (mem_iff_isUnit (θ m hm s) Φ y (hJ p y hy)).1 h1
  have unitS : ∀ p {m : ℕ} (s : H0 L' m) (y : X'), y ∈ ((L.pull Φ).div L').U p →
      y ∈ nonzeroLocus s → IsUnit (vl s (𝟙 X') y (K p)) :=
    fun p m s y hy hs => (mem_iff_isUnit s (𝟙 X') y (hK p y hy)).1 hs

  have uniq : ∀ p y (hy : y ∈ ((L.pull Φ).div L').U p) (u u' : X'.presheaf.stalk y),
      (∀ (k : ℕ) (hk : 1 ≤ k) (s : H0 L' k), vl (θ k hk s) Φ y (J p) = u ^ k * vl s (𝟙 X') y (K p)) →
      (∀ (k : ℕ) (hk : 1 ≤ k) (s : H0 L' k), vl (θ k hk s) Φ y (J p) = u' ^ k * vl s (𝟙 X') y (K p)) →
      u = u' := by
    intro p y hy u u' h h'
    obtain ⟨n, hn, a, b, ha, hb⟩ := hcov y
    have c := (core_lemma θ hmul Φ hD hc y (J p) (K p) (hJ p y hy) (hK p y hy) hn a b ha hb u).1 h
    have c' := (core_lemma θ hmul Φ hD hc y (J p) (K p) (hJ p y hy) (hK p y hy) hn a b ha hb u').1 h'
    exact ((unitT p hn a y hy ha).mul (unitS p b y hy hb)).mul_right_cancel (c.trans c'.symm)
  have hsec : ∀ p : ((L.pull Φ).div L').ι, ∃ f : (Γ(X', ((L.pull Φ).div L').U p))ˣ,
      ∀ x (hx : x ∈ ((L.pull Φ).div L').U p) (k : ℕ) (hk : 1 ≤ k) (s : H0 L' k),
        vl (θ k hk s) Φ x (J p) = (gs (𝟙 X') x _ f.val) ^ k * vl s (𝟙 X') x (K p) := by
    intro p
    choose N hN A B hA hB using hcov
    let V : X'.Opens := ((L.pull Φ).div L').U p
    let Uo : V → X'.Opens := fun x => V ⊓ nonzeroLocus (A x) ⊓ nonzeroLocus (B x)
    have hUo : ∀ x : V, (x : X') ∈ Uo x := fun x => ⟨⟨x.2, hA x⟩, hB x⟩
    have eloc : ∀ x : V, ∃ e : (Γ(X', Uo x))ˣ, ∀ y (hy : y ∈ Uo x),
        (gm (𝟙 X') y (Uo x) e).val * (vl (θ _ (hN x) (A x)) Φ y (J p) * vl (B x) (𝟙 X') y (K p)) =
          vl (θ _ (Nat.le_add_left 1 (N x)) (B x)) Φ y (J p) * vl (A x) (𝟙 X') y (K p) := by
      intro x
      have l1 : Uo x ≤ Φ ⁻¹ᵁ ch L (J p) := fun y hy => mem_ch.2 (hJ p y hy.1.1)
      have l2 : Uo x ≤ ch L' (K p) := fun y hy => mem_ch.2 (hK p y hy.1.1)
      obtain ⟨f1, hf1⟩ := exists_loc Φ (θ _ (hN x) (A x)) (B x) (J p) (K p) (Uo x) l1 l2 (fun y hy => by
        rw [Category.id_comp]
        exact (unitT p (hN x) (A x) y hy.1.1 hy.1.2).mul (unitS p (B x) y hy.1.1 hy.2))
      obtain ⟨f2, hf2⟩ := exists_loc Φ (θ _ (Nat.le_add_left 1 (N x)) (B x)) (A x) (J p) (K p) (Uo x) l1 l2
        (fun y hy => by
          rw [Category.id_comp]
          exact (unitT p _ (B x) y hy.1.1 hy.2).mul (unitS p (A x) y hy.1.1 hy.1.2))
      refine ⟨f2 * f1⁻¹, fun y hy => ?_⟩
      have g1 := hf1 X' (𝟙 X') y hy
      have g2 := hf2 X' (𝟙 X') y hy
      rw [Category.id_comp] at g1 g2
      rw [map_mul, map_inv, Units.val_mul, ← g1, ← g2, _root_.mul_assoc, Units.inv_mul, _root_.mul_one]
    choose e he using eloc
    have uprop : ∀ (x : V) y (hy : y ∈ Uo x) (k : ℕ) (hk : 1 ≤ k) (s : H0 L' k),
        vl (θ k hk s) Φ y (J p) = (gm (𝟙 X') y (Uo x) (e x)).val ^ k * vl s (𝟙 X') y (K p) :=
      fun x y hy => (core_lemma θ hmul Φ hD hc y (J p) (K p) (hJ p y hy.1.1) (hK p y hy.1.1) (hN x) (A x) (B x)
        hy.1.2 hy.2 _).2 (he x y hy)
    have compat : TopCat.Presheaf.IsCompatible X'.sheaf.1 Uo (fun x => (e x).val) := by
      intro x x'
      apply fn_ext
      intro y hy
      erw [gs_res (𝟙 X') y inf_le_left hy, gs_res (𝟙 X') y inf_le_right hy, gs_unit _ y _ hy.1, gs_unit _ y _ hy.2]
      exact uniq p y hy.1.1.1 _ _ (uprop x y hy.1) (uprop x' y hy.2)
    obtain ⟨G, hG, -⟩ := X'.sheaf.existsUnique_gluing' Uo V (fun x => homOfLE (fun y hy => hy.1.1))
      (fun y hy => (Opens.mem_iSup).2 ⟨⟨y, hy⟩, hUo ⟨y, hy⟩⟩) (fun x => (e x).val) compat
    have gG : ∀ y (hy : y ∈ V), gs (𝟙 X') y V G = (gm (𝟙 X') y (Uo ⟨y, hy⟩) (e ⟨y, hy⟩)).val := by
      intro y hy
      refine (gs_res (𝟙 X') y (show Uo ⟨y, hy⟩ ≤ V from fun z hz => hz.1.1) (hUo ⟨y, hy⟩) G).symm.trans ?_
      erw [hG ⟨y, hy⟩]
      exact gs_unit _ _ _ (hUo _) _
    have hGu : IsUnit G := by
      refine RingedSpace.isUnit_of_isUnit_germ X'.toRingedSpace V G fun y hy => ?_
      have h0 : IsUnit (gs (𝟙 X') y V G) := by rw [gG y hy]; exact Units.isUnit _
      erw [gs_eq (𝟙 X') y V hy] at h0
      exact h0
    refine ⟨hGu.unit, fun y hy k hk s => ?_⟩
    rw [IsUnit.unit_spec, gG y hy]
    exact uprop ⟨y, hy⟩ y (hUo _) k hk s
  choose f hf using hsec
  refine ⟨⟨f⟩, ?_, ?_⟩
  · intro p q
    clear hmul hD hc hcov unitT unitS
    apply Units.ext
    apply fn_ext
    intro y hy
    have hp : y ∈ ((L.pull Φ).div L').U p := hy.1
    have hq : y ∈ ((L.pull Φ).div L').U q := hy.2
    have hpJ := hJ p y hp
    have hqJ := hJ q y hq
    have hpK := hK p y hp
    have hqK := hK q y hq
    rw [Units.val_mul, gs_mul _ y _ hy]
    erw [gs_res (𝟙 X') y inf_le_left hy, gs_res (𝟙 X') y inf_le_right hy]
    have hW : gs (𝟙 X') y _ (((L.pull Φ).div L').g p q).val =
        (gm Φ y _ (L.g (J p 0) (J q 0))).val * ((gm (𝟙 X') y _ (L'.g (K p 0) (K q 0)))⁻¹).val := by
      unfold LB.div
      dsimp only
      rw [Units.val_mul, gs_mul _ y _ hy, ← map_inv]
      erw [gs_res (𝟙 X') y _ hy, gs_res (𝟙 X') y _ hy, gs_unit _ y _ (⟨hp.1, hq.1⟩ : y ∈ (L.pull Φ).U p.1 ⊓ (L.pull Φ).U q.1),
        gs_unit _ y _ (⟨hp.2, hq.2⟩ : y ∈ L'.U p.2 ⊓ L'.U q.2),
        gm_linComb L (fun _ : PUnit => Φ) (fun _ => 1) (𝟙 X') y p.1 q.1 hp.1 hq.1, map_inv]
      simp only [Finset.univ_unique, Finset.prod_singleton, zpow_one, Category.id_comp]
      rfl
    rw [hW]
    apply uniq p y hp _ _ (hf p y hp)
    intro m hm s
    have t1 := vl_trans (θ m hm s) Φ y (j := J p) (j' := J q) hpJ hqJ
    have t2 := vl_trans s (𝟙 X') y (j := K p) (j' := K q) hpK hqK
    rw [t1, hf q y hq m hm s, t2]
    have hH : ((gm (𝟙 X') y _ (L'.g (K p 0) (K q 0)))⁻¹).val ^ m * (gm (𝟙 X') y _ (L'.g (K p 0) (K q 0))).val ^ m = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← mul_pow, inv_mul_cancel,
        one_pow, Units.val_one]
    linear_combination (-((gm Φ y _ (L.g (J p 0) (J q 0))).val ^ m * (gs (𝟙 X') y _ (f q).val) ^ m *
      vl s (𝟙 X') y (K q))) * hH
  · intro Z r z j k hj hk n hn a
    have hx : r z ∈ ((L.pull Φ).div L').U ((fun _ => j), k) := by
      refine ⟨?_, hk⟩
      show r z ∈ L.wchart (fun _ : PUnit => Φ) (fun _ => j)
      unfold LB.wchart
      simpa using hj
    have e := congrArg (r.stalkMap z).hom (hf ((fun _ => j), k) (r z) hx n hn a)
    rw [map_mul, map_pow] at e
    have e1 := stalkMap_gs r Φ z (ch L (fun _ => j)) (mem_ch.2 hj) ((θ n hn a).f (fun _ => j))
    have e2 := stalkMap_gs r (𝟙 X') z _ hx (f ((fun _ => j), k)).val
    have e3 := stalkMap_gs r (𝟙 X') z (ch L' (fun _ => k)) (mem_ch.2 hk) (a.f (fun _ => k))
    rw [Category.comp_id] at e2 e3
    erw [e1, e2, e3] at e
    rw [gs_unit r z _ hx] at e
    exact e
end GlobalTheory.SectionRingIso
