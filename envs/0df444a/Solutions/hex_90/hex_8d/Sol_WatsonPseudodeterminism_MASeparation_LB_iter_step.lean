-- Prove2me | solution 1 for WatsonPseudodeterminism.MASeparation.LB.iter_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:58:29.612202+00:00
-- url     : https://prove2.me/submissions/8ac44932-d126-4c8d-b5bc-3866354932ee

import Theorems.hex_ca.hex_0a.Thm_WatsonPseudodeterminism_MASeparation_LB_boost
import Theorems.hex_3b.hex_8e.Thm_WatsonPseudodeterminism_MASeparation_LB_decompose
import Theorems.hex_eb.hex_c6.Thm_WatsonPseudodeterminism_MASeparation_LB_card_slice_struct_pos
import Theorems.hex_37.hex_28.Thm_WatsonPseudodeterminism_MASeparation_ambient_balanced
namespace STEPAux
open WatsonPseudodeterminism.MASeparation WatsonPseudodeterminism.MASeparation.LB
section
variable {h m : ℕ}
theorem card_mem_powersetCard {α : Type} [DecidableEq α] (U : Finset α) (r : ℕ) (hr : 1 ≤ r)
    (i : α) (hi : i ∈ U) :
    ((U.powersetCard r).filter (fun I => i ∈ I)).card = (U.card - 1).choose (r - 1) := by
  rw [← Finset.card_erase_of_mem hi, ← Finset.card_powersetCard]
  apply Finset.card_nbij' (fun I => I.erase i) (fun J => insert i J)
  · intro I hI
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hI
    simp only [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨Finset.erase_subset_erase _ hI.1.1, ?_⟩
    rw [Finset.card_erase_of_mem hI.2, hI.1.2]
  · intro J hJ
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hJ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard]
    have hiJ : i ∉ J := fun h => by simpa using hJ.1 h
    refine ⟨⟨Finset.insert_subset hi (hJ.1.trans (Finset.erase_subset _ _)), ?_⟩, Finset.mem_insert_self _ _⟩
    rw [Finset.card_insert_of_notMem hiJ, hJ.2]; omega
  · intro I hI
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hI
    exact Finset.insert_erase hI.2
  · intro J hJ
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hJ
    have hiJ : i ∉ J := fun h => by simpa using hJ.1 h
    exact Finset.erase_insert hiJ
theorem card_hit_le {α : Type} [DecidableEq α] (U B : Finset α) (r : ℕ) (hr : 1 ≤ r) :
    ((U.powersetCard r).filter (fun I => ¬ Disjoint I B)).card * U.card ≤
      (B ∩ U).card * r * (U.powersetCard r).card := by
  set 𝓘 := U.powersetCard r
  have h1 : ((𝓘.filter (fun I => ¬ Disjoint I B)).card) ≤ ∑ I ∈ 𝓘, (I ∩ B).card := by
    rw [Finset.card_eq_sum_ones]
    calc ∑ I ∈ 𝓘.filter (fun I => ¬ Disjoint I B), 1
        ≤ ∑ I ∈ 𝓘.filter (fun I => ¬ Disjoint I B), (I ∩ B).card := by
          apply Finset.sum_le_sum
          intro I hI
          simp only [Finset.mem_filter] at hI
          rw [Finset.not_disjoint_iff_nonempty_inter] at hI
          exact Finset.card_pos.mpr hI.2
      _ ≤ ∑ I ∈ 𝓘, (I ∩ B).card := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have h2 : ∑ I ∈ 𝓘, (I ∩ B).card = ∑ i ∈ B ∩ U, (𝓘.filter (fun I => i ∈ I)).card := by
    have : ∀ I ∈ 𝓘, (I ∩ B).card = ∑ i ∈ B ∩ U, if i ∈ I then 1 else 0 := by
      intro I hI
      have hIU : I ⊆ U := (Finset.mem_powersetCard.mp hI).1
      rw [Finset.sum_ite_mem, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1
      ext x; simp only [Finset.mem_inter]; constructor
      · rintro ⟨hx, hb⟩; exact ⟨⟨hb, hIU hx⟩, hx⟩
      · rintro ⟨⟨hb, _⟩, hx⟩; exact ⟨hx, hb⟩
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.card_filter]
  have h3 : ∀ i ∈ B ∩ U, (𝓘.filter (fun I => i ∈ I)).card = (U.card - 1).choose (r - 1) :=
    fun i hi => card_mem_powersetCard U r hr i (Finset.mem_inter.mp hi).2
  rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul] at h2
  have h4 : U.card * (U.card - 1).choose (r - 1) ≤ r * 𝓘.card := by
    rw [Finset.card_powersetCard]
    rcases Nat.eq_zero_or_pos U.card with h0 | hpos
    · rw [h0]; simp
    · obtain ⟨u, hu⟩ : ∃ u, U.card = u + 1 := ⟨U.card - 1, by omega⟩
      obtain ⟨q, hq⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
      rw [hu, hq]; simp only [Nat.add_sub_cancel]
      rw [Nat.add_one_mul_choose_eq, mul_comm]
  calc _ ≤ (∑ I ∈ 𝓘, (I ∩ B).card) * U.card := Nat.mul_le_mul_right _ h1
    _ = (B ∩ U).card * ((U.card - 1).choose (r - 1) * U.card) := by rw [h2]; ring
    _ ≤ (B ∩ U).card * (r * 𝓘.card) := by
        apply Nat.mul_le_mul_left; rw [mul_comm]; exact h4
    _ = _ := by ring
theorem exists_ratio_le {ι : Type} (S : Finset ι) (a b : ι → ℝ) (c : ℝ)
    (ha : ∀ i ∈ S, 0 ≤ a i) (hb : ∀ i ∈ S, 0 ≤ b i) (hc : 0 ≤ c) (hpos : 0 < ∑ i ∈ S, b i)
    (h : ∑ i ∈ S, a i ≤ c * ∑ i ∈ S, b i) : ∃ i ∈ S, 0 < b i ∧ a i ≤ c * b i := by
  have hb' := hb
  by_contra hcon
  push Not at hcon
  have : ∑ i ∈ S, c * b i < ∑ i ∈ S, a i := by
    have hne : ∃ i ∈ S, 0 < b i := by
      by_contra hn; push Not at hn
      have : ∑ i ∈ S, b i ≤ 0 := Finset.sum_nonpos hn
      linarith
    obtain ⟨i0, hi0, hb0⟩ := hne
    apply Finset.sum_lt_sum
    · intro i hi
      by_cases hb : 0 < b i
      · exact le_of_lt (hcon i hi hb)
      · have : b i = 0 := le_antisymm (not_lt.mp hb) (hb' i hi)
        rw [this, mul_zero]; exact ha i hi
    · exact ⟨i0, hi0, hcon i0 hi0 hb0⟩
  rw [← Finset.mul_sum] at this; linarith
theorem mem_rectPoints {X Y : Type} (R : Rectangle X Y) (p : X × Y) :
    p ∈ rectPoints R ↔ p.1 ∈ R.1 ∧ p.2 ∈ R.2 := by
  unfold rectPoints; simp [Finset.mem_product]
theorem mem_slice (R : GadgetRectangle h m) (z : Fin m → Bool) (p : BlockInput h m × BlockInput h m) :
    p ∈ slice R z ↔ p ∈ rectPoints R ∧ gadgetPower p.1 p.2 = z := by
  unfold slice; simp only [Finset.mem_filter]
theorem mem_multiSlice (R : GadgetRectangle h m) (Z : Finset (Fin m → Bool))
    (p : BlockInput h m × BlockInput h m) :
    p ∈ multiSlice R Z ↔ p ∈ rectPoints R ∧ gadgetPower p.1 p.2 ∈ Z := by
  unfold multiSlice; simp only [Finset.mem_filter]
theorem card_multiSlice_image_filter {ι : Type} [DecidableEq ι] (R : GadgetRectangle h m) (A : Finset ι)
    (f : ι → Fin m → Bool) (hf : Set.InjOn f A) (q : BlockInput h m × BlockInput h m → Prop)
    [DecidablePred q] :
    ((multiSlice R (A.image f)).filter q).card = ∑ a ∈ A, ((slice R (f a)).filter q).card := by
  classical
  rw [← Finset.card_biUnion]
  · congr 1; ext p
    simp only [Finset.mem_filter, mem_multiSlice, Finset.mem_biUnion, mem_slice, Finset.mem_image]
    constructor
    · rintro ⟨⟨hp, a, ha, hfa⟩, hq⟩; exact ⟨a, ha, ⟨hp, hfa.symm⟩, hq⟩
    · rintro ⟨a, ha, ⟨hp, hfa⟩, hq⟩; exact ⟨⟨hp, a, ha, hfa.symm⟩, hq⟩
  · intro a ha b hb hab
    rw [Function.onFun, Finset.disjoint_left]
    intro p hpa hpb
    simp only [Finset.mem_filter, mem_slice] at hpa hpb
    exact hab (hf ha hb (hpa.1.2.symm.trans hpb.1.2))
theorem card_multiSlice_image {ι : Type} [DecidableEq ι] (R : GadgetRectangle h m) (A : Finset ι)
    (f : ι → Fin m → Bool) (hf : Set.InjOn f A) :
    (multiSlice R (A.image f)).card = ∑ a ∈ A, (slice R (f a)).card := by
  have := card_multiSlice_image_filter R A f hf (fun _ => True)
  simpa using this
theorem agrees_of_mem_rect (s : GadgetStructure h m) (p : BlockInput h m × BlockInput h m)
    (hp : p ∈ rectPoints s.rectangle) : s.Agrees (gadgetPower p.1 p.2) := by
  intro i b hb
  rw [mem_rectPoints] at hp
  unfold GadgetStructure.rectangle at hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  rcases s.consistent i with ⟨_, _, hc⟩ | ⟨x, y, hx, hy, hc⟩
  · rw [hc] at hb; cases hb
  · rw [hc] at hb
    have h1 := hp.1 i x hx
    have h2 := hp.2 i y hy
    simp only [Option.some.injEq] at hb
    simp [gadgetPower, h1, h2, hb]
theorem slice_eq_empty_of_not_agrees (s : GadgetStructure h m) (Q : GadgetRectangle h m)
    (hQ : Subrectangle Q s.rectangle) (z : Fin m → Bool) (hz : ¬ s.Agrees z) : slice Q z = ∅ := by
  ext p; simp only [Finset.notMem_empty, iff_false]
  intro hp; rw [mem_slice] at hp
  exact hz (hp.2 ▸ agrees_of_mem_rect s p (hQ hp.1))
theorem balance_cmp (R : GadgetRectangle h m) (s : GadgetStructure h m) (hR : StructureBalanced R s)
    (z1 z2 : Fin m → Bool) (h1 : s.Agrees z1) (h2 : s.Agrees z2) :
    ((slice R z1).card : ℝ) ≤ 1.0201 * (slice R z2).card := by
  obtain ⟨-, hb⟩ := hR
  obtain ⟨_, hu⟩ := hb z1 h1
  obtain ⟨hl, _⟩ := hb z2 h2
  set M := ((rectPoints R).card : ℝ) / (2:ℝ) ^ (m - s.width)
  have : M ≤ 1.01 * (slice R z2).card := by
    have := hl; rw [div_le_iff₀ (by norm_num)] at this; linarith
  nlinarith
theorem width_eq (s s' : GadgetStructure h m) (hext : Extends s s') :
    s'.width = s.width + (Finset.univ.filter (fun i => s.c i = none ∧ s'.c i ≠ none)).card := by
  classical
  unfold GadgetStructure.width
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro hi; by_cases hs : s.c i = none
      · exact Or.inr ⟨hs, hi⟩
      · exact Or.inl hs
    · rintro (hs | ⟨_, hi⟩)
      · rw [(hext i hs).2.2]; exact hs
      · exact hi
  · rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h1 h2.1
theorem sum_disjoint_le (R : GadgetRectangle h m) (qs S : Finset (GadgetRectangle h m)) (hS : S ⊆ qs)
    (hsub : ∀ Q ∈ qs, Subrectangle Q R)
    (hdisj : ∀ Q ∈ qs, ∀ Q' ∈ qs, Q ≠ Q' → DisjointRectangles Q Q')
    (T : BlockInput h m × BlockInput h m → Prop) [DecidablePred T] :
    ∑ Q ∈ S, ((rectPoints Q).filter T).card ≤ ((rectPoints R).filter T).card := by
  classical
  rw [← Finset.card_biUnion]
  · apply Finset.card_le_card
    intro p hp
    simp only [Finset.mem_biUnion, Finset.mem_filter] at hp ⊢
    obtain ⟨Q, hQ, hp, hT⟩ := hp
    exact ⟨hsub Q (hS hQ) hp, hT⟩
  · intro Q hQ Q' hQ' hne
    rw [Function.onFun]
    exact Finset.disjoint_filter_filter (hdisj Q (hS hQ) Q' (hS hQ') hne)
theorem flipSet_agrees (s : GadgetStructure h m) (z : Fin m → Bool) (hz : s.Agrees z)
    (I : Finset (Fin m)) (hI : ∀ i ∈ I, s.c i = none) : s.Agrees (flipSet z I) := by
  intro i b hb
  unfold flipSet
  by_cases hi : i ∈ I
  · rw [hI i hi] at hb; cases hb
  · simp only [hi, if_false]; exact hz i b hb
theorem flipJ_eq (s s' : GadgetStructure h m) (hext : Extends s s') (Q : GadgetRectangle h m)
    (hQ : Subrectangle Q s'.rectangle) (z' : Fin m → Bool) (hz' : s'.Agrees z') :
    multiSlice Q (flipJ z' s') = multiSlice Q ((rightFree s).image (fun j => flipSet z' {j})) := by
  classical
  ext p
  simp only [mem_multiSlice]
  constructor
  · rintro ⟨hp, hz⟩
    refine ⟨hp, ?_⟩
    unfold flipJ at hz
    simp only [Finset.mem_image] at hz ⊢
    obtain ⟨j, hj, hjz⟩ := hz
    refine ⟨j, ?_, hjz⟩
    unfold rightFree at hj ⊢
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    refine ⟨hj.1, ?_⟩
    by_contra hc
    have := (hext j hc).2.2
    rw [hj.2] at this; exact hc this.symm
  · rintro ⟨hp, hz⟩
    refine ⟨hp, ?_⟩
    unfold flipJ
    simp only [Finset.mem_image] at hz ⊢
    obtain ⟨j, hj, hjz⟩ := hz
    refine ⟨j, ?_, hjz⟩
    unfold rightFree at hj ⊢
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    refine ⟨hj.1, ?_⟩
    by_contra hc
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hc
    have ha := agrees_of_mem_rect s' p (hQ hp)
    have e1 := ha j b hb
    have e2 := hz' j b hb
    rw [← hjz] at e1
    unfold flipSet at e1
    simp at e1
    rw [e2] at e1; cases b <;> simp at e1
theorem mem_rectPoints' {X Y : Type} (R : Rectangle X Y) (p : X × Y) :
    p ∈ rectPoints R ↔ p.1 ∈ R.1 ∧ p.2 ∈ R.2 := by
  unfold rectPoints; simp [Finset.mem_product]
theorem mem_slice' (R : GadgetRectangle h m) (z : Fin m → Bool) (p : BlockInput h m × BlockInput h m) :
    p ∈ slice R z ↔ p ∈ rectPoints R ∧ gadgetPower p.1 p.2 = z := by
  unfold slice; simp only [Finset.mem_filter]
def G (h : ℕ) (c : Bool) : Finset (Block h × Block h) :=
  Finset.univ.filter (fun uv => gadget uv.1 uv.2 = c)
theorem mem_structRect (s : GadgetStructure h m) (x y : BlockInput h m) :
    (x, y) ∈ rectPoints s.rectangle ↔
      (∀ i u, s.a i = some u → x i = u) ∧ (∀ i v, s.b i = some v → y i = v) := by
  rw [mem_rectPoints']; unfold GadgetStructure.rectangle
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
theorem a_none (s : GadgetStructure h m) (i : Fin m) (hi : s.c i = none) : s.a i = none ∧ s.b i = none := by
  rcases s.consistent i with ⟨ha, hb, _⟩ | ⟨x, y, _, _, hc⟩
  · exact ⟨ha, hb⟩
  · rw [hc] at hi; cases hi
theorem flip1 (s : GadgetStructure h m) (i : Fin m) (hi : s.c i = none) (z : Fin m → Bool) (b : Bool) :
    (slice s.rectangle (Function.update z i b)).card * (G h (z i)).card =
      (slice s.rectangle z).card * (G h b).card := by
  classical
  obtain ⟨ha, hb⟩ := a_none s i hi
  rw [← Finset.card_product, ← Finset.card_product]
  have key : ∀ (x y : BlockInput h m) (u v : Block h),
      (x, y) ∈ rectPoints s.rectangle →
      (Function.update x i u, Function.update y i v) ∈ rectPoints s.rectangle := by
    intro x y u v hxy
    rw [mem_structRect] at hxy ⊢
    refine ⟨fun j w hw => ?_, fun j w hw => ?_⟩
    · by_cases hj : j = i
      · subst hj; rw [ha] at hw; cases hw
      · rw [Function.update_of_ne hj]; exact hxy.1 j w hw
    · by_cases hj : j = i
      · subst hj; rw [hb] at hw; cases hw
      · rw [Function.update_of_ne hj]; exact hxy.2 j w hw
  apply Finset.card_nbij'
    (fun q => ((Function.update q.1.1 i q.2.1, Function.update q.1.2 i q.2.2), (q.1.1 i, q.1.2 i)))
    (fun q => ((Function.update q.1.1 i q.2.1, Function.update q.1.2 i q.2.2), (q.1.1 i, q.1.2 i)))
  · rintro ⟨⟨x, y⟩, ⟨u, v⟩⟩ hq
    simp only [Finset.mem_coe, Finset.mem_product, mem_slice', G, Finset.mem_filter,
      Finset.mem_univ, true_and] at hq ⊢
    refine ⟨⟨key x y u v hq.1.1, ?_⟩, ?_⟩
    · funext j
      by_cases hj : j = i
      · subst hj; simp [gadgetPower, hq.2]
      · have := congrFun hq.1.2 j
        simp only [gadgetPower] at this ⊢
        rw [Function.update_of_ne hj, Function.update_of_ne hj, this, Function.update_of_ne hj]
    · have := congrFun hq.1.2 i
      simpa [gadgetPower] using this
  · rintro ⟨⟨x, y⟩, ⟨u, v⟩⟩ hq
    simp only [Finset.mem_coe, Finset.mem_product, mem_slice', G, Finset.mem_filter,
      Finset.mem_univ, true_and] at hq ⊢
    refine ⟨⟨key x y u v hq.1.1, ?_⟩, ?_⟩
    · funext j
      by_cases hj : j = i
      · subst hj; simp [gadgetPower, hq.2]
      · have := congrFun hq.1.2 j
        simp only [gadgetPower] at this ⊢
        rw [Function.update_of_ne hj, Function.update_of_ne hj, this, Function.update_of_ne hj]
    · have := congrFun hq.1.2 i
      simpa [gadgetPower] using this
  · rintro ⟨⟨x, y⟩, ⟨u, v⟩⟩ _
    simp
  · rintro ⟨⟨x, y⟩, ⟨u, v⟩⟩ _
    simp
theorem flipSet_insert (z : Fin m → Bool) (I : Finset (Fin m)) (i : Fin m) (hiI : i ∉ I) :
    flipSet z (insert i I) = Function.update (flipSet z I) i (!z i) := by
  funext j
  unfold flipSet
  by_cases hj : j = i
  · subst hj; simp
  · rw [Function.update_of_ne hj]; simp [Finset.mem_insert, hj]
theorem flip_many (s : GadgetStructure h m) (z : Fin m → Bool) (I : Finset (Fin m))
    (hI : ∀ i ∈ I, s.c i = none) (hz : ∀ i ∈ I, z i = true) :
    (slice s.rectangle (flipSet z I)).card * (G h true).card ^ I.card =
      (slice s.rectangle z).card * (G h false).card ^ I.card := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    have : flipSet z ∅ = z := by funext j; simp [flipSet]
    rw [this]; simp
  | insert i I hiI ih =>
    have ih' := ih (fun j hj => hI j (Finset.mem_insert_of_mem hj))
      (fun j hj => hz j (Finset.mem_insert_of_mem hj))
    rw [flipSet_insert z I i hiI, Finset.card_insert_of_notMem hiI]
    have hzi : z i = true := hz i (Finset.mem_insert_self _ _)
    have hfi : flipSet z I i = true := by unfold flipSet; simp [hiI, hzi]
    have h1 := flip1 s i (hI i (Finset.mem_insert_self _ _)) (flipSet z I) false
    rw [hfi] at h1
    simp only [hzi, Bool.not_true]
    calc (slice s.rectangle (Function.update (flipSet z I) i false)).card * (G h true).card ^ (I.card + 1)
        = ((slice s.rectangle (Function.update (flipSet z I) i false)).card * (G h true).card)
            * (G h true).card ^ I.card := by ring
      _ = (slice s.rectangle (flipSet z I)).card * (G h true).card ^ I.card * (G h false).card := by
            rw [h1]; ring
      _ = _ := by rw [ih']; ring
theorem emptyStructure_rect (h m : ℕ) : (emptyStructure h m).rectangle = fullRectangle h m := by
  unfold GadgetStructure.rectangle fullRectangle emptyStructure
  ext x <;> simp
theorem ratio_G (n m : ℕ) (hn : 2 ≤ n) (hm : m ≤ n) (hm1 : 1 ≤ m) :
    ((G (gadgetLength n) false).card : ℝ) ^ m ≤ 1.0201 * ((G (gadgetLength n) true).card : ℝ) ^ m ∧
    0 < (G (gadgetLength n) true).card := by
  classical
  have hb := ambient_balanced n m hn hm
  have fm := flip_many (emptyStructure (gadgetLength n) m) (fun _ => true) Finset.univ
    (fun _ _ => rfl) (fun _ _ => rfl)
  rw [emptyStructure_rect, Finset.card_univ, Fintype.card_fin] at fm
  have hf : flipSet (fun _ : Fin m => true) Finset.univ = fun _ => false := by
    funext j; simp [flipSet]
  rw [hf] at fm
  set M := ((rectPoints (fullRectangle (gadgetLength n) m)).card : ℝ) / (2:ℝ) ^ m
  have hM : 0 < M := by
    apply div_pos _ (by positivity)
    rw [Nat.cast_pos, Finset.card_pos]
    exact ⟨(fun _ _ => false, fun _ _ => false), by rw [mem_rectPoints']; simp [fullRectangle]⟩
  obtain ⟨_, h0⟩ := hb (fun _ => false)
  obtain ⟨h1, _⟩ := hb (fun _ => true)
  have fmR := congrArg (Nat.cast : ℕ → ℝ) fm
  simp only [Nat.cast_mul, Nat.cast_pow] at fmR
  set A := ((slice (fullRectangle (gadgetLength n) m) (fun _ => false)).card : ℝ)
  set B := ((slice (fullRectangle (gadgetLength n) m) (fun _ => true)).card : ℝ)
  have hB : 0 < B := lt_of_lt_of_le (by positivity) h1
  have hAB : A ≤ 1.0201 * B := by
    have : M ≤ 1.01 * B := by rw [div_le_iff₀ (by norm_num)] at h1; linarith
    nlinarith
  have g0 : (0:ℝ) ≤ ((G (gadgetLength n) true).card : ℝ) ^ m := by positivity
  constructor
  · have : B * ((G (gadgetLength n) false).card : ℝ) ^ m ≤ B * (1.0201 * ((G (gadgetLength n) true).card : ℝ) ^ m) := by
      rw [← fmR]; nlinarith
    exact le_of_mul_le_mul_left this hB
  · 
    by_contra hc
    push Not at hc
    have h0' : (G (gadgetLength n) true).card = 0 := by omega
    have hG0 : 0 < (G (gadgetLength n) false).card := by
      rw [Finset.card_pos]
      exact ⟨(fun _ => false, fun _ => false), by simp [G, gadget]⟩
    rw [h0', Nat.cast_zero, zero_pow (by omega), mul_zero] at fmR
    have : 0 < B * ((G (gadgetLength n) false).card : ℝ) ^ m := by
      apply mul_pos hB; apply pow_pos; exact_mod_cast hG0
    linarith
theorem flipSet_inj {m : ℕ} (z : Fin m → Bool) (A B : Finset (Fin m)) (h : flipSet z A = flipSet z B) :
    A = B := by
  ext i
  have := congrFun h i
  unfold flipSet at this
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp_all
theorem flipSet_flipSet {m : ℕ} (z : Fin m → Bool) (I : Finset (Fin m)) (j : Fin m) (hj : j ∉ I) :
    flipSet (flipSet z I) {j} = flipSet z (I ∪ {j}) := by
  funext i; unfold flipSet
  by_cases hi : i = j
  · subst hi; simp [hj]
  · simp [hi]
theorem card_right (n : ℕ) : (Finset.univ.filter (fun j : Fin n => n / 2 ≤ j.val)).card = n - n / 2 := by
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun j : Fin n => j.val < n / 2)
  have h2 : (Finset.univ.filter (fun j : Fin n => j.val < n / 2)).card = n / 2 := by
    have := Fin.card_filter_val_lt (n := n) (m := n / 2)
    rw [this]; omega
  simp only [Finset.card_univ, Fintype.card_fin, not_lt] at h1
  omega
theorem card_rightFree {h n : ℕ} (s : GadgetStructure h n) :
    n - n / 2 ≤ (rightFree s).card + s.width := by
  classical
  rw [← card_right n]
  unfold rightFree GadgetStructure.width
  calc (Finset.univ.filter (fun j : Fin n => n / 2 ≤ j.val)).card
      ≤ ((Finset.univ.filter (fun j : Fin n => n / 2 ≤ j.val ∧ s.c j = none)) ∪
          (Finset.univ.filter (fun i => s.c i ≠ none))).card := by
        apply Finset.card_le_card
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hj ⊢
        by_cases hc : s.c j = none
        · exact Or.inl ⟨hj, hc⟩
        · exact Or.inr hc
    _ ≤ _ := Finset.card_union_le _ _
theorem leftWeight_flip {n : ℕ} (z : Fin n → Bool) (I : Finset (Fin n))
    (hI : ∀ i ∈ I, i.val < n / 2 ∧ z i = true) : leftWeight (flipSet z I) + I.card = leftWeight z := by
  classical
  unfold leftWeight
  have : Finset.univ.filter (fun i : Fin n => i.val < n / 2 ∧ flipSet z I i = true) =
      Finset.univ.filter (fun i : Fin n => i.val < n / 2 ∧ z i = true) \ I := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    unfold flipSet
    by_cases hi : i ∈ I
    · simp [hi, (hI i hi).2]
    · simp [hi]
  rw [this, Finset.card_sdiff_of_subset]
  · have : I.card ≤ (Finset.univ.filter (fun i : Fin n => i.val < n / 2 ∧ z i = true)).card := by
      apply Finset.card_le_card; intro i hi; simp [hI i hi]
    omega
  · intro i hi; simp [hI i hi]
theorem rightWeight_flip {n : ℕ} (z : Fin n → Bool) (I : Finset (Fin n))
    (hI : ∀ i ∈ I, i.val < n / 2) : rightWeight (flipSet z I) = rightWeight z := by
  classical
  unfold rightWeight
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  unfold flipSet
  constructor
  · rintro ⟨h1, h2⟩
    have : i ∉ I := fun hi => by have := hI i hi; omega
    simp [this] at h2; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have : i ∉ I := fun hi => by have := hI i hi; omega
    simp [this]; exact ⟨h1, h2⟩
theorem rightWeight_flip_pos {n : ℕ} (z : Fin n → Bool) (hz : rightWeight z = 0) (j : Fin n)
    (hj : n / 2 ≤ j.val) : 0 < rightWeight (flipSet z {j}) := by
  classical
  have hzj : z j = false := by
    by_contra hc
    have : j ∈ Finset.univ.filter (fun i : Fin n => n / 2 ≤ i.val ∧ z i = true) := by
      simp [hj]; simpa using hc
    unfold rightWeight at hz
    rw [Finset.card_eq_zero] at hz; rw [hz] at this; simp at this
  unfold rightWeight
  rw [Finset.card_pos]
  exact ⟨j, by simp [hj, flipSet, hzj]⟩
theorem mem_valid {n : ℕ} (x y : BlockInput (gadgetLength n) n) (h : 0 < rightWeight (gadgetPower x y)) :
    (x, y) ∈ ValidSet n := by
  unfold ValidSet liftedFn outerFn
  simp only [Set.mem_setOf_eq]
  rw [if_pos (Or.inr h)]; simp
end
end STEPAux
namespace STEPAux
open WatsonPseudodeterminism.MASeparation WatsonPseudodeterminism.MASeparation.LB
theorem gadgetLength_pos (n : ℕ) (hn : 2 ≤ n) : 1 ≤ gadgetLength n := by
  unfold gadgetLength
  have := Nat.clog_pos (b := 2) (n := n) (by norm_num) (by omega)
  omega
theorem slice_card_le {h m : ℕ} (R R' : GadgetRectangle h m) (hR : Subrectangle R R') (z : Fin m → Bool) :
    (slice R z).card ≤ (slice R' z).card := by
  apply Finset.card_le_card; intro p hp
  rw [mem_slice] at hp ⊢; exact ⟨hR hp.1, hp.2⟩
theorem K_bound (r d t : ℕ) (hr : 10 ^ 4 ≤ r) (hd2 : (d : ℝ) ≤ r / 100) (ht : (t : ℝ) ≤ r / 2) :
    2 * (d : ℝ) ^ 2 + d + 12 + t * ((d : ℝ) + 13) ≤ 0.006 * ((r : ℝ) * r) := by
  have hr' : (10000 : ℝ) ≤ r := by exact_mod_cast hr
  have hd0 : (0 : ℝ) ≤ d := by positivity
  have ht0 : (0 : ℝ) ≤ t := by positivity
  have h1 : (d : ℝ) ^ 2 ≤ (r / 100) ^ 2 := by gcongr
  have h2 : (t : ℝ) * ((d : ℝ) + 13) ≤ (r / 2) * (r / 100 + 13) := by
    apply mul_le_mul ht (by linarith) (by positivity) (by positivity)
  nlinarith
theorem inv_bounds (r d : ℕ) (hr : 10 ^ 4 ≤ r) (hd2 : (d : ℝ) ≤ r / 100)
    (F' : BlockInput (gadgetLength (r * r)) (r * r) → BlockInput (gadgetLength (r * r)) (r * r) → Bool)
    (t : ℕ) (z : Fin (r * r) → Bool) (s : GadgetStructure (gadgetLength (r * r)) (r * r))
    (R : GadgetRectangle (gadgetLength (r * r)) (r * r)) (k : ℝ)
    (hinv : IterInv r d F' t z s R k) :
    0 ≤ k ∧ (s.width : ℝ) ≤ 0.012 * ((r : ℝ) * r) ∧ k ≤ 0.006 * ((r : ℝ) * r) ∧
      (t : ℝ) ≤ r / 2 ∧ 0 < (slice R z).card := by
  obtain ⟨_, hlw, hagz, hbal, hdens, _, hpot⟩ := hinv
  have hr0 : 0 < r := by omega
  have ht : (t : ℝ) ≤ r / 2 := by
    have h1 : r * t ≤ r * r / 2 := by omega
    have h2 : r * t * 2 ≤ r * r := by
      have := Nat.div_mul_le_self (r * r) 2; nlinarith
    have h3 : t * 2 ≤ r := by
      by_contra hc; push Not at hc
      have : r * (r + 1) ≤ r * (t * 2) := Nat.mul_le_mul_left r hc
      nlinarith
    have : ((t * 2 : ℕ) : ℝ) ≤ r := by exact_mod_cast h3
    push_cast at this; linarith
  have hh := gadgetLength_pos (r * r) (by nlinarith)
  have hS := card_slice_struct_pos (gadgetLength (r * r)) (r * r) hh s z hagz
  have hRS := slice_card_le R s.rectangle hbal.1 z
  have hSpos : (0 : ℝ) < (slice s.rectangle z).card := by exact_mod_cast hS
  have hRS' : ((slice R z).card : ℝ) ≤ (slice s.rectangle z).card := by exact_mod_cast hRS
  have hpowpos : (0 : ℝ) < (2 : ℝ) ^ (-k) := by positivity
  have hRpos : 0 < (slice R z).card := by
    have : (0 : ℝ) < (slice R z).card := lt_of_lt_of_le (mul_pos hpowpos hSpos) hdens
    exact_mod_cast this
  have hk0 : 0 ≤ k := by
    have h1 : (2 : ℝ) ^ (-k) ≤ 1 := by
      by_contra hc; push Not at hc
      have : (slice s.rectangle z).card < (2 : ℝ) ^ (-k) * (slice s.rectangle z).card := by
        nlinarith
      linarith
    have h2 : (2 : ℝ) ^ (-k) ≤ (2 : ℝ) ^ (0 : ℝ) := by rwa [Real.rpow_zero]
    rw [Real.rpow_le_rpow_left_iff (by norm_num)] at h2
    linarith
  have hK := K_bound r d t hr hd2 ht
  have hw0 : (0 : ℝ) ≤ s.width := by positivity
  refine ⟨hk0, by linarith, by linarith, ht, hRpos⟩
noncomputable def newly {h m : ℕ} (s s' : GadgetStructure h m) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun i => s.c i = none ∧ s'.c i ≠ none)
theorem mem_newly {h m : ℕ} (s s' : GadgetStructure h m) (i : Fin m) :
    i ∈ newly s s' ↔ s.c i = none ∧ s'.c i ≠ none := by
  unfold newly; simp
theorem width_eq' {h m : ℕ} (s s' : GadgetStructure h m) (hext : Extends s s') :
    s'.width = s.width + (newly s s').card := by
  classical
  rw [width_eq s s' hext]; congr 1
theorem flipJ_eq_image {h m : ℕ} (z : Fin m → Bool) (s : GadgetStructure h m) :
    ∀ p, p ∈ flipJ z s ↔ p ∈ (rightFree s).image (fun j => flipSet z {j}) := by
  intro p; unfold flipJ; simp only [Finset.mem_image]
theorem multiSlice_congr {h m : ℕ} (Q : GadgetRectangle h m) (Z Z' : Finset (Fin m → Bool))
    (hZ : ∀ p, p ∈ Z ↔ p ∈ Z') : multiSlice Q Z = multiSlice Q Z' := by
  ext p; simp only [mem_multiSlice, hZ]
theorem singleton_inj {m : ℕ} (z : Fin m → Bool) (J : Finset (Fin m)) :
    Set.InjOn (fun j => flipSet z {j}) J := by
  intro j _ j' _ hjj
  have := flipSet_inj z {j} {j'} hjj
  simpa using this
theorem card_flipJ_filter {h m : ℕ} (Q : GadgetRectangle h m) (z : Fin m → Bool) (s : GadgetStructure h m)
    (q : BlockInput h m × BlockInput h m → Prop) [DecidablePred q] :
    ((multiSlice Q (flipJ z s)).filter q).card =
      ∑ j ∈ rightFree s, ((slice Q (flipSet z {j})).filter q).card := by
  classical
  rw [multiSlice_congr Q _ _ (flipJ_eq_image z s)]
  exact card_multiSlice_image_filter Q (rightFree s) _ (singleton_inj z _) q
theorem card_flipJ {h m : ℕ} (Q : GadgetRectangle h m) (z : Fin m → Bool) (s : GadgetStructure h m) :
    (multiSlice Q (flipJ z s)).card = ∑ j ∈ rightFree s, (slice Q (flipSet z {j})).card := by
  classical
  rw [multiSlice_congr Q _ _ (flipJ_eq_image z s)]
  exact card_multiSlice_image Q (rightFree s) _ (singleton_inj z _)
theorem rightFree_free {h m : ℕ} (s : GadgetStructure h m) (j : Fin m) (hj : j ∈ rightFree s) :
    s.c j = none ∧ m / 2 ≤ j.val := by
  unfold rightFree at hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact ⟨hj.2, hj.1⟩
theorem dagger {h m : ℕ} (Q : GadgetRectangle h m) (s s' : GadgetStructure h m) (hQ : StructureBalanced Q s')
    (z : Fin m → Bool) (hz' : s'.Agrees z) (D0 : ℝ) (hΔ : ((newly s s').card : ℝ) ≤ D0) :
    (((rightFree s).card : ℝ) - D0) * (slice Q z).card ≤
      1.0201 * (multiSlice Q (flipJ z s)).card := by
  classical
  rw [card_flipJ]; push_cast
  set J := rightFree s
  set J' := J.filter (fun j => s'.c j = none)
  have hcount : (J.card : ℝ) ≤ J'.card + (newly s s').card := by
    have h1 : J'.card + (J.filter (fun j => ¬ s'.c j = none)).card = J.card :=
      Finset.card_filter_add_card_filter_not _
    have h2 : (J.filter (fun j => ¬ s'.c j = none)).card ≤ (newly s s').card := by
      apply Finset.card_le_card; intro j hj
      simp only [Finset.mem_filter] at hj
      rw [mem_newly]; exact ⟨(rightFree_free s j hj.1).1, hj.2⟩
    have : J.card ≤ J'.card + (newly s s').card := by omega
    exact_mod_cast this
  have hper : ∀ j ∈ J', ((slice Q z).card : ℝ) ≤ 1.0201 * (slice Q (flipSet z {j})).card := by
    intro j hj
    simp only [J', Finset.mem_filter] at hj
    apply balance_cmp Q s' hQ z _ hz'
    apply flipSet_agrees s' z hz'; intro i hi; simp at hi; rw [hi]; exact hj.2
  have hsum : (J'.card : ℝ) * (slice Q z).card ≤ 1.0201 * ∑ j ∈ J, ((slice Q (flipSet z {j})).card : ℝ) := by
    calc (J'.card : ℝ) * (slice Q z).card = ∑ j ∈ J', ((slice Q z).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ J', 1.0201 * ((slice Q (flipSet z {j})).card : ℝ) := Finset.sum_le_sum hper
      _ = 1.0201 * ∑ j ∈ J', ((slice Q (flipSet z {j})).card : ℝ) := by rw [Finset.mul_sum]
      _ ≤ 1.0201 * ∑ j ∈ J, ((slice Q (flipSet z {j})).card : ℝ) := by
          gcongr
          · exact Finset.filter_subset _ _
  have hQz : (0 : ℝ) ≤ (slice Q z).card := by positivity
  nlinarith
theorem RJ_upper {h m : ℕ} (R : GadgetRectangle h m) (s : GadgetStructure h m) (hR : StructureBalanced R s)
    (z : Fin m → Bool) (hz : s.Agrees z) :
    ((multiSlice R (flipJ z s)).card : ℝ) ≤ 1.0201 * (rightFree s).card * (slice R z).card := by
  classical
  rw [card_flipJ]; push_cast
  calc ∑ j ∈ rightFree s, ((slice R (flipSet z {j})).card : ℝ)
      ≤ ∑ j ∈ rightFree s, 1.0201 * ((slice R z).card : ℝ) := by
        apply Finset.sum_le_sum; intro j hj
        apply balance_cmp R s hR _ z _ hz
        apply flipSet_agrees s z hz; intro i hi; simp at hi; rw [hi]; exact (rightFree_free s j hj).1
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
theorem err_sum {h m : ℕ} (R : GadgetRectangle h m) (qs S : Finset (GadgetRectangle h m)) (hS : S ⊆ qs)
    (hsub : ∀ Q ∈ qs, Subrectangle Q R)
    (hdisj : ∀ Q ∈ qs, ∀ Q' ∈ qs, Q ≠ Q' → DisjointRectangles Q Q')
    (P : Protocol (BlockInput h m) (BlockInput h m)) (F' : BlockInput h m → BlockInput h m → Bool)
    (hPb : ∀ Q ∈ qs, ∀ p ∈ rectPoints Q, P.eval p.1 p.2 = true) (Z : Finset (Fin m → Bool)) :
    ∑ Q ∈ S, ((multiSlice Q Z).filter (fun p => F' p.1 p.2 = false)).card ≤
      errCount P F' (multiSlice R Z) := by
  classical
  have h1 : ∀ Q ∈ S, ((multiSlice Q Z).filter (fun p => F' p.1 p.2 = false)).card =
      ((rectPoints Q).filter (fun p => gadgetPower p.1 p.2 ∈ Z ∧ F' p.1 p.2 = false ∧
        P.eval p.1 p.2 = true)).card := by
    intro Q hQ; congr 1; ext p
    simp only [Finset.mem_filter, mem_multiSlice]
    constructor
    · rintro ⟨⟨hp, hz⟩, hf⟩; exact ⟨hp, hz, hf, hPb Q (hS hQ) p hp⟩
    · rintro ⟨hp, hz, hf, _⟩; exact ⟨⟨hp, hz⟩, hf⟩
  rw [Finset.sum_congr rfl h1]
  refine le_trans (sum_disjoint_le R qs S hS hsub hdisj _) ?_
  unfold errCount
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, mem_multiSlice] at hp ⊢
  refine ⟨⟨hp.1, hp.2.1⟩, ?_⟩
  rw [hp.2.2.1, hp.2.2.2]; simp
theorem card_true_false {α : Type} (T : Finset α) (f : α → Bool) :
    (T.filter (fun p => f p = true)).card + (T.filter (fun p => f p = false)).card = T.card := by
  classical
  have := Finset.card_filter_add_card_filter_not (s := T) (fun p => f p = true)
  rw [← this]; congr 2; ext p; simp
theorem agrees_of_flip {h m : ℕ} (s' : GadgetStructure h m) (z : Fin m → Bool) (hz : s'.Agrees z)
    (I : Finset (Fin m)) (j : Fin m) (hj : j ∉ I) (hzz : s'.Agrees (flipSet (flipSet z I) {j})) :
    s'.Agrees (flipSet z I) := by
  intro i b hb
  by_cases hij : i = j
  · subst hij; unfold flipSet; simp only [hj, if_false]; exact hz i b hb
  · have := hzz i b hb; unfold flipSet at this ⊢; simpa [hij] using this
theorem J_lower (r : ℕ) (s : GadgetStructure (gadgetLength (r * r)) (r * r)) :
    ((r : ℝ) * r) / 2 - s.width ≤ (rightFree s).card := by
  have h1 := card_rightFree s
  have h2 : ((r * r / 2 : ℕ) : ℝ) ≤ ((r : ℝ) * r) / 2 := by
    rw [le_div_iff₀ (by norm_num)]
    have := Nat.div_mul_le_self (r * r) 2
    exact_mod_cast this
  have h3 : ((r * r - r * r / 2 : ℕ) : ℝ) ≤ (rightFree s).card + s.width := by exact_mod_cast h1
  have h4 : ((r * r - r * r / 2 : ℕ) : ℝ) = (r : ℝ) * r - ((r * r / 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (Nat.div_le_self _ _)]; push_cast; ring
  linarith
theorem unsafe_num (Jc D0 Rz SQ Sb Sa T1 : ℝ) (hJ : 0 < Jc) (hD0 : D0 ≤ 0.013 * Jc) (hRz : 0 < Rz)
    (hSQ : 0.28 * Rz ≤ SQ) (hb : (Jc - D0) * SQ ≤ 1.0201 * Sb) (ha : Sa ≤ 0.02 * T1)
    (hT1 : T1 ≤ 1.0201 * Jc * Rz) : 0 < Sb ∧ Sa ≤ 0.08 * Sb := by
  have h1 : 0.987 * Jc * (0.28 * Rz) ≤ (Jc - D0) * SQ :=
    mul_le_mul (by linarith) hSQ (by positivity) (by linarith)
  have h2 : 0 < Jc * Rz := mul_pos hJ hRz
  constructor <;> nlinarith
theorem D0_num (r d k w Jc : ℝ) (hr : 10000 ≤ r) (hd : d ≤ r / 100) (hk : k ≤ 0.006 * (r * r))
    (hw : w ≤ 0.012 * (r * r)) (hJ : r * r / 2 - w ≤ Jc) (hd0 : 0 ≤ d) :
    k + d + 12 ≤ 0.013 * Jc ∧ 0 < Jc ∧ 3 * d ≤ 0.0001 * Jc := by
  have : d + 12 ≤ 0.00001 * (r * r) := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
theorem unsafe_case (r d : ℕ) (hr : 10 ^ 4 ≤ r) (hd1 : 24 ≤ d) (hd2 : (d : ℝ) ≤ r / 100)
    (F' : BlockInput (gadgetLength (r * r)) (r * r) → BlockInput (gadgetLength (r * r)) (r * r) → Bool)
    (t : ℕ) (z : Fin (r * r) → Bool) (s : GadgetStructure (gadgetLength (r * r)) (r * r))
    (R : GadgetRectangle (gadgetLength (r * r)) (r * r)) (k : ℝ)
    (hinv : IterInv r d F' t z s R k)
    (P : Protocol (BlockInput (gadgetLength (r * r)) (r * r)) (BlockInput (gadgetLength (r * r)) (r * r)))
    (he1 : (errCount P F' (multiSlice R (flipJ z s)) : ℝ) ≤ 0.02 * (multiSlice R (flipJ z s)).card)
    (qs : Finset (GadgetRectangle (gadgetLength (r * r)) (r * r)))
    (sf : GadgetRectangle (gadgetLength (r * r)) (r * r) → GadgetStructure (gadgetLength (r * r)) (r * r))
    (hsub : ∀ Q ∈ qs, Subrectangle Q R)
    (hPb : ∀ Q ∈ qs, ∀ p ∈ rectPoints Q, P.eval p.1 p.2 = true)
    (hdisj : ∀ Q ∈ qs, ∀ Q' ∈ qs, Q ≠ Q' → DisjointRectangles Q Q')
    (hsf : ∀ Q ∈ qs, Extends s (sf Q) ∧ (sf Q).Agrees z ∧ StructureBalanced Q (sf Q) ∧
      ((sf Q).width : ℝ) - s.width ≤ k + d + 12 ∧
      (2 : ℝ) ^ (-(k + d + 12 - (((sf Q).width : ℝ) - s.width))) *
        ((slice (sf Q).rectangle z).card : ℝ) ≤ ((slice Q z).card : ℝ))
    (S : Finset (GadgetRectangle (gadgetLength (r * r)) (r * r))) (hS : S ⊆ qs)
    (hbad : ∀ Q ∈ S, (3 * (d : ℝ) + 1) ≤ ((sf Q).width : ℝ) - s.width)
    (hbadsum : 0.28 * ((slice R z).card : ℝ) ≤ ∑ Q ∈ S, ((slice Q z).card : ℝ)) :
    ∃ (z' : Fin (r * r) → Bool) (s' : GadgetStructure (gadgetLength (r * r)) (r * r))
      (R' : GadgetRectangle (gadgetLength (r * r)) (r * r)) (k' : ℝ),
      IterInv r d F' t z' s' R' k' ∧ s.width < s'.width := by
  classical
  obtain ⟨hk0, hw, hkb, ht, hRz⟩ := inv_bounds r d hr hd2 F' t z s R k hinv
  obtain ⟨hrw, hlw, hagz, hbal, hdens, hF, hpot⟩ := hinv
  have hr' : (10000 : ℝ) ≤ r := by exact_mod_cast hr
  have hJ := J_lower r s
  have hRzpos : (0 : ℝ) < (slice R z).card := by exact_mod_cast hRz
  have hT1 := RJ_upper R s hbal z hagz
  obtain ⟨hD0, hJpos, -⟩ := D0_num r d k s.width (rightFree s).card hr' hd2 hkb hw hJ (by positivity)
  have hdag : ∀ Q ∈ S, (((rightFree s).card : ℝ) - (k + d + 12)) * (slice Q z).card ≤
      1.0201 * (multiSlice Q (flipJ z s)).card := by
    intro Q hQ
    obtain ⟨hext, hagQ, hbalQ, hwQ, _⟩ := hsf Q (hS hQ)
    apply dagger Q s (sf Q) hbalQ z hagQ
    have hwe : ((sf Q).width : ℝ) = s.width + (newly s (sf Q)).card := by
      exact_mod_cast width_eq' s (sf Q) hext
    linarith
  have hb_sum : (((rightFree s).card : ℝ) - (k + d + 12)) * ∑ Q ∈ S, ((slice Q z).card : ℝ) ≤
      1.0201 * ∑ Q ∈ S, ((multiSlice Q (flipJ z s)).card : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_le_sum hdag
  have ha_sum : (∑ Q ∈ S, (((multiSlice Q (flipJ z s)).filter (fun p => F' p.1 p.2 = false)).card : ℝ)) ≤
      0.02 * ((multiSlice R (flipJ z s)).card : ℝ) := by
    have h1 := err_sum R qs S hS hsub hdisj P F' hPb (flipJ z s)
    have h2 : (∑ Q ∈ S, (((multiSlice Q (flipJ z s)).filter (fun p => F' p.1 p.2 = false)).card : ℝ)) ≤
        (errCount P F' (multiSlice R (flipJ z s)) : ℝ) := by exact_mod_cast h1
    linarith
  obtain ⟨hbpos, havg⟩ := unsafe_num _ _ _ _ _ _ _ hJpos hD0 hRzpos hbadsum hb_sum ha_sum hT1
  have key := exists_ratio_le S
    (fun Q => (((multiSlice Q (flipJ z s)).filter (fun p => F' p.1 p.2 = false)).card : ℝ))
    (fun Q => ((multiSlice Q (flipJ z s)).card : ℝ)) 0.08 (fun _ _ => Nat.cast_nonneg _)
    (fun _ _ => Nat.cast_nonneg _) (by norm_num) ?_ ?_
  rotate_left
  · exact hbpos
  · exact havg
  obtain ⟨Q, hQS, hbQ, haQ⟩ := key
  obtain ⟨hext, hagQ, hbalQ, hwQ, hdQ⟩ := hsf Q (hS hQS)
  have hΔ := hbad Q hQS
  have hd24 : (24 : ℝ) ≤ d := by exact_mod_cast hd1
  refine ⟨z, sf Q, Q, k + d + 12 - (((sf Q).width : ℝ) - s.width),
    ⟨hrw, hlw, hagQ, hbalQ, hdQ, ?_, ?_⟩, ?_⟩
  · have heq : multiSlice Q (flipJ z (sf Q)) = multiSlice Q (flipJ z s) := by
      rw [flipJ_eq s (sf Q) hext Q hbalQ.1 z hagQ]
      exact (multiSlice_congr Q _ _ (flipJ_eq_image z s)).symm
    rw [heq]
    have hct := card_true_false (multiSlice Q (flipJ z s)) (fun p => F' p.1 p.2)
    have hct' : ((((multiSlice Q (flipJ z s)).filter (fun p => F' p.1 p.2 = true)).card : ℕ) : ℝ) +
        (((multiSlice Q (flipJ z s)).filter (fun p => F' p.1 p.2 = false)).card : ℝ) =
        ((multiSlice Q (flipJ z s)).card : ℝ) := by exact_mod_cast hct
    beta_reduce at hbQ haQ
    linarith
  · have hw0 : (0 : ℝ) ≤ s.width := Nat.cast_nonneg _
    linarith
  · have : (s.width : ℝ) < (sf Q).width := by linarith
    exact_mod_cast this
end STEPAux
namespace STEPAux
open WatsonPseudodeterminism.MASeparation WatsonPseudodeterminism.MASeparation.LB
noncomputable def Uset {h n : ℕ} (s : GadgetStructure h n) (z : Fin n → Bool) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => i.val < n / 2 ∧ s.c i = none ∧ z i = true)
theorem mem_Uset {h n : ℕ} (s : GadgetStructure h n) (z : Fin n → Bool) (i : Fin n) :
    i ∈ Uset s z ↔ i.val < n / 2 ∧ s.c i = none ∧ z i = true := by
  classical
  unfold Uset; simp
theorem U_lower {h n : ℕ} (s : GadgetStructure h n) (z : Fin n → Bool) :
    leftWeight z ≤ (Uset s z).card + s.width := by
  classical
  unfold leftWeight GadgetStructure.width
  calc (Finset.univ.filter (fun i : Fin n => i.val < n / 2 ∧ z i = true)).card
      ≤ (Uset s z ∪ Finset.univ.filter (fun i => s.c i ≠ none)).card := by
        apply Finset.card_le_card; intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [Finset.mem_union, mem_Uset]
        by_cases hc : s.c i = none
        · left; exact ⟨hi.1, hc, hi.2⟩
        · right; simp [hc]
    _ ≤ _ := Finset.card_union_le _ _
noncomputable def ZI {h n : ℕ} (z : Fin n → Bool) (s : GadgetStructure h n) (I : Finset (Fin n)) :
    Finset (Fin n → Bool) := by
  classical
  exact (rightFree s).image (fun j => flipSet (flipSet z I) {j})
noncomputable def ZIJ {h n : ℕ} (r : ℕ) (z : Fin n → Bool) (s : GadgetStructure h n) :
    Finset (Fin n → Bool) := by
  classical
  exact ((Uset s z).powersetCard r).biUnion (ZI z s)
theorem mem_ZI {h n : ℕ} (z : Fin n → Bool) (s : GadgetStructure h n) (I : Finset (Fin n)) (w : Fin n → Bool) :
    w ∈ ZI z s I ↔ ∃ j ∈ rightFree s, flipSet (flipSet z I) {j} = w := by
  classical
  unfold ZI; simp
theorem mem_ZIJ {h n : ℕ} (r : ℕ) (z : Fin n → Bool) (s : GadgetStructure h n) (w : Fin n → Bool) :
    w ∈ ZIJ r z s ↔ ∃ I ∈ (Uset s z).powersetCard r, w ∈ ZI z s I := by
  classical
  unfold ZIJ; simp
theorem card_ZIJ {h n : ℕ} (r : ℕ) (z : Fin n → Bool) (s : GadgetStructure h n) :
    (ZIJ r z s).card ≤ ((Uset s z).powersetCard r).card * (rightFree s).card := by
  classical
  unfold ZIJ
  calc _ ≤ ∑ I ∈ (Uset s z).powersetCard r, (ZI z s I).card := Finset.card_biUnion_le
    _ ≤ ∑ I ∈ (Uset s z).powersetCard r, (rightFree s).card := by
        apply Finset.sum_le_sum; intro I _; unfold ZI; exact Finset.card_image_le
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]
theorem right_not_left {n : ℕ} (j : Fin n) (hj : n / 2 ≤ j.val) (I : Finset (Fin n))
    (hI : ∀ i ∈ I, i.val < n / 2) : j ∉ I := fun h => by have := hI j h; omega
theorem ZI_point {h n : ℕ} (z : Fin n → Bool) (s : GadgetStructure h n) (I : Finset (Fin n))
    (hI : I ⊆ Uset s z) (j : Fin n) (hj : j ∈ rightFree s) :
    flipSet (flipSet z I) {j} = flipSet z (I ∪ {j}) ∧ j ∉ I := by
  have hjr := rightFree_free s j hj
  have hj' : j ∉ I := by
    intro hm; have := (mem_Uset s z j).1 (hI hm)
    have h2 : n / 2 ≤ j.val := by
      classical
      unfold rightFree at hj; simp at hj; exact hj.1
    omega
  exact ⟨flipSet_flipSet z I j hj', hj'⟩
theorem ZI_disj {h n : ℕ} (z : Fin n → Bool) (s : GadgetStructure h n) (I I' : Finset (Fin n))
    (hI : I ⊆ Uset s z) (hI' : I' ⊆ Uset s z) (hne : I ≠ I') : Disjoint (ZI z s I) (ZI z s I') := by
  classical
  rw [Finset.disjoint_left]
  intro w hw hw'
  rw [mem_ZI] at hw hw'
  obtain ⟨j, hj, rfl⟩ := hw
  obtain ⟨j', hj', he⟩ := hw'
  obtain ⟨e1, -⟩ := ZI_point z s I hI j hj
  obtain ⟨e2, -⟩ := ZI_point z s I' hI' j' hj'
  rw [e1, e2] at he
  have hU := flipSet_inj z _ _ he
  apply hne
  have hleft : ∀ (A : Finset (Fin n)), A ⊆ Uset s z → ∀ x : Fin n, x ∈ rightFree s →
      (A ∪ {x}).filter (fun i => i.val < n / 2) = A := by
    intro A hA x hx
    have hx2 : n / 2 ≤ x.val := by unfold rightFree at hx; simp at hx; exact hx.1
    ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact h1
      · subst h1; omega
    · intro hi; exact ⟨Or.inl hi, ((mem_Uset s z i).1 (hA hi)).1⟩
  rw [← hleft I hI j hj, ← hleft I' hI' j' hj', hU]
theorem ZIJ_agrees {h n : ℕ} (z : Fin n → Bool) (s : GadgetStructure h n) (hz : s.Agrees z) (r : ℕ)
    (w : Fin n → Bool) (hw : w ∈ ZIJ r z s) : s.Agrees w := by
  classical
  rw [mem_ZIJ] at hw
  obtain ⟨I, hI, hw⟩ := hw
  rw [Finset.mem_powersetCard] at hI
  rw [mem_ZI] at hw
  obtain ⟨j, hj, rfl⟩ := hw
  apply flipSet_agrees s _ (flipSet_agrees s z hz I (fun i hi => ((mem_Uset s z i).1 (hI.1 hi)).2.1))
  intro i hi; simp at hi; rw [hi]; exact (rightFree_free s j hj).1
theorem ZIJ_rw {h n : ℕ} (z : Fin n → Bool) (s : GadgetStructure h n) (hz : rightWeight z = 0) (r : ℕ)
    (w : Fin n → Bool) (hw : w ∈ ZIJ r z s) : 0 < rightWeight w := by
  classical
  rw [mem_ZIJ] at hw
  obtain ⟨I, hI, hw⟩ := hw
  rw [Finset.mem_powersetCard] at hI
  rw [mem_ZI] at hw
  obtain ⟨j, hj, rfl⟩ := hw
  apply rightWeight_flip_pos
  · rw [rightWeight_flip z I (fun i hi => ((mem_Uset s z i).1 (hI.1 hi)).1)]; exact hz
  · unfold rightFree at hj; simp at hj; exact hj.1
theorem flipJ_rw {h n : ℕ} (z : Fin n → Bool) (s : GadgetStructure h n) (hz : rightWeight z = 0)
    (w : Fin n → Bool) (hw : w ∈ flipJ z s) : 0 < rightWeight w := by
  classical
  rw [flipJ_eq_image, Finset.mem_image] at hw
  obtain ⟨j, hj, rfl⟩ := hw
  apply rightWeight_flip_pos z hz
  unfold rightFree at hj; simp at hj; exact hj.1
theorem multiSlice_valid {n : ℕ} (R : GadgetRectangle (gadgetLength n) n) (Z : Finset (Fin n → Bool))
    (hZ : ∀ w ∈ Z, 0 < rightWeight w) :
    (↑(multiSlice R Z) : Set (BlockInput (gadgetLength n) n × BlockInput (gadgetLength n) n)) ⊆ ValidSet n := by
  intro p hp
  rw [Finset.mem_coe, mem_multiSlice] at hp
  exact mem_valid p.1 p.2 (hZ _ hp.2)
theorem multi_upper {h m : ℕ} (R : GadgetRectangle h m) (s : GadgetStructure h m) (hR : StructureBalanced R s)
    (z : Fin m → Bool) (hz : s.Agrees z) (Z : Finset (Fin m → Bool)) (hZ : ∀ w ∈ Z, s.Agrees w) :
    ((multiSlice R Z).card : ℝ) ≤ 1.0201 * Z.card * (slice R z).card := by
  classical
  have e : multiSlice R Z = multiSlice R (Z.image id) := by rw [Finset.image_id]
  rw [e, card_multiSlice_image R Z id (Set.injOn_id _)]; push_cast
  calc ∑ w ∈ Z, ((slice R (id w)).card : ℝ)
      ≤ ∑ w ∈ Z, 1.0201 * ((slice R z).card : ℝ) := by
        apply Finset.sum_le_sum; intro w hw
        exact balance_cmp R s hR _ z (hZ w hw) hz
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
theorem a_sum {h n : ℕ} (r : ℕ) (z : Fin n → Bool) (s : GadgetStructure h n) (Q : GadgetRectangle h n)
    (F' : BlockInput h n → BlockInput h n → Bool) :
    ∑ I ∈ (Uset s z).powersetCard r, ((multiSlice Q (ZI z s I)).filter (fun p => F' p.1 p.2 = false)).card =
      ((multiSlice Q (ZIJ r z s)).filter (fun p => F' p.1 p.2 = false)).card := by
  classical
  have e : (multiSlice Q (ZIJ r z s)).filter (fun p => F' p.1 p.2 = false) =
      ((Uset s z).powersetCard r).biUnion
        (fun I => (multiSlice Q (ZI z s I)).filter (fun p => F' p.1 p.2 = false)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_biUnion, mem_multiSlice, mem_ZIJ]
    constructor
    · rintro ⟨⟨h1, I, hI, h2⟩, h3⟩; exact ⟨I, hI, ⟨h1, h2⟩, h3⟩
    · rintro ⟨I, hI, ⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, I, hI, h2⟩, h3⟩
  rw [e, Finset.card_biUnion]
  intro I hI I' hI' hne
  rw [Finset.mem_coe, Finset.mem_powersetCard] at hI hI'
  have hd := ZI_disj z s I I' hI.1 hI'.1 hne
  rw [Finset.disjoint_left] at hd
  show Disjoint _ _
  rw [Finset.disjoint_left]
  intro p hp hp'
  simp only [Finset.mem_filter, mem_multiSlice] at hp hp'
  exact hd hp.1.2 hp'.1.2
theorem b_unhit {h n : ℕ} (z : Fin n → Bool) (s s' : GadgetStructure h n) (Q : GadgetRectangle h n)
    (hagz : s'.Agrees z) (hbalQ : StructureBalanced Q s') (D : ℝ) (hΔ : ((newly s s').card : ℝ) ≤ D)
    (hJD : D ≤ (rightFree s).card) (I : Finset (Fin n)) (hI : I ⊆ Uset s z)
    (hdis : Disjoint I (newly s s')) :
    (((rightFree s).card : ℝ) - D) * (slice Q z).card ≤
      1.0201 * 1.0201 * (multiSlice Q (ZI z s I)).card := by
  classical
  have hagI : s'.Agrees (flipSet z I) := by
    apply flipSet_agrees s' z hagz I
    intro i hi
    by_contra hne
    have : i ∈ newly s s' := (mem_newly s s' i).2 ⟨((mem_Uset s z i).1 (hI hi)).2.1, hne⟩
    exact Finset.disjoint_left.1 hdis hi this
  have h1 := dagger Q s s' hbalQ (flipSet z I) hagI D hΔ
  have e : multiSlice Q (flipJ (flipSet z I) s) = multiSlice Q (ZI z s I) := by
    apply multiSlice_congr; intro w; rw [flipJ_eq_image, mem_ZI, Finset.mem_image]
  rw [e] at h1
  have h2 := balance_cmp Q s' hbalQ z (flipSet z I) hagz hagI
  have h3 : 0 ≤ ((rightFree s).card : ℝ) - D := by linarith
  have h4 := mul_le_mul_of_nonneg_left h2 h3
  nlinarith
theorem b_sum_Q {h n : ℕ} (r : ℕ) (hr1 : 1 ≤ r) (z : Fin n → Bool) (s s' : GadgetStructure h n)
    (Q : GadgetRectangle h n)
    (hagz : s'.Agrees z) (hbalQ : StructureBalanced Q s') (D : ℕ) (hΔ : (newly s s').card ≤ D)
    (hJD : (D : ℝ) ≤ (rightFree s).card) (c : ℝ) (hc : (D : ℝ) * r ≤ c * (Uset s z).card) :
    (1 - c) * ((Uset s z).powersetCard r).card * ((((rightFree s).card : ℝ) - D) * (slice Q z).card) ≤
      1.0201 * 1.0201 * ∑ I ∈ (Uset s z).powersetCard r, ((multiSlice Q (ZI z s I)).card : ℝ) := by
  classical
  set 𝓘 := (Uset s z).powersetCard r with h𝓘
  set Hs := 𝓘.filter (fun I => ¬ Disjoint I (newly s s')) with hHs
  set Us := 𝓘.filter (fun I => Disjoint I (newly s s')) with hUs
  have hsplit : Us.card + Hs.card = 𝓘.card := by
    rw [hUs, hHs]; exact Finset.card_filter_add_card_filter_not _
  have hhit := card_hit_le (Uset s z) (newly s s') r hr1
  have hBU : (newly s s' ∩ Uset s z).card ≤ D := le_trans (Finset.card_le_card Finset.inter_subset_left) hΔ
  have hhit' : (Hs.card : ℝ) * (Uset s z).card ≤ D * r * 𝓘.card := by
    have : Hs.card * (Uset s z).card ≤ D * r * 𝓘.card :=
      le_trans hhit (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hBU))
    exact_mod_cast this
  set M := (((rightFree s).card : ℝ) - D) * (slice Q z).card with hM
  have hM0 : 0 ≤ M := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have hUs_le : (Us.card : ℝ) * M ≤ 1.0201 * 1.0201 * ∑ I ∈ 𝓘, ((multiSlice Q (ZI z s I)).card : ℝ) := by
    calc (Us.card : ℝ) * M = ∑ I ∈ Us, M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ I ∈ Us, 1.0201 * 1.0201 * ((multiSlice Q (ZI z s I)).card : ℝ) := by
          apply Finset.sum_le_sum; intro I hI
          rw [hUs, Finset.mem_filter, h𝓘, Finset.mem_powersetCard] at hI
          exact b_unhit z s s' Q hagz hbalQ D (by exact_mod_cast hΔ) hJD I hI.1.1 hI.2
      _ ≤ ∑ I ∈ 𝓘, 1.0201 * 1.0201 * ((multiSlice Q (ZI z s I)).card : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro _ _ _; positivity
      _ = _ := by rw [Finset.mul_sum]
  have hsplit' : (Us.card : ℝ) + Hs.card = 𝓘.card := by exact_mod_cast hsplit
  have hU : (1 - c) * 𝓘.card ≤ Us.card := by
    by_cases hU0 : (Uset s z).card = 0
    · have : 𝓘.card = 0 ∨ r = 0 := by
        rw [h𝓘, Finset.card_powersetCard, hU0]; left; exact Nat.choose_eq_zero_of_lt (by omega)
      rcases this with h0 | h0
      · rw [h0]; simp
      · omega
    · have hUp : (0 : ℝ) < (Uset s z).card := by exact_mod_cast Nat.pos_of_ne_zero hU0
      have h5 : (Hs.card : ℝ) * (Uset s z).card ≤ c * (Uset s z).card * 𝓘.card := by
        have := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (𝓘.card))
        nlinarith
      have h6 : (Hs.card : ℝ) ≤ c * 𝓘.card := by
        by_contra hh; push Not at hh
        have := mul_lt_mul_of_pos_right hh hUp
        nlinarith
      linarith
  calc (1 - c) * 𝓘.card * M ≤ Us.card * M := mul_le_mul_of_nonneg_right hU hM0
    _ ≤ _ := hUs_le
theorem safe_num (Ic Jc Rz d3 SQ Sb Sa T2 Zc : ℝ) (hI : 0 < Ic) (hJ : 0 < Jc) (hRz : 0 < Rz)
    (hd3 : d3 ≤ 0.0001 * Jc) (hSQ : 0.2 * Rz ≤ SQ)
    (hb : (1 - 0.2) * Ic * ((Jc - d3) * SQ) ≤ 1.0201 * 1.0201 * Sb) (ha : Sa ≤ 0.02 * T2)
    (hT2 : T2 ≤ 1.0201 * Zc * Rz) (hZ : Zc ≤ Ic * Jc) : 0 < Sb ∧ Sa ≤ 0.14 * Sb := by
  have h1 : 0.9999 * Jc * (0.2 * Rz) ≤ (Jc - d3) * SQ :=
    mul_le_mul (by linarith) hSQ (by positivity) (by linarith)
  have h2 : 0 < Jc * Rz := mul_pos hJ hRz
  have h3 : 0 < Ic * (Jc * Rz) := mul_pos hI h2
  have h4 : (1 - 0.2) * Ic * (0.9999 * Jc * (0.2 * Rz)) ≤ (1 - 0.2) * Ic * ((Jc - d3) * SQ) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h5 : Zc * Rz ≤ Ic * Jc * Rz := mul_le_mul_of_nonneg_right hZ hRz.le
  constructor <;> nlinarith
theorem U_num (r d w lw Uc : ℝ) (hr : 10000 ≤ r) (hd : d ≤ r / 100) (hd0 : 0 ≤ d)
    (hw : w ≤ 0.012 * (r * r)) (hlw : r * r / 6 < lw) (hU : lw ≤ Uc + w) :
    3 * d * r ≤ 0.2 * Uc ∧ r ≤ Uc := by
  have : d * r ≤ r / 100 * r := mul_le_mul_of_nonneg_right hd (by linarith)
  constructor <;> nlinarith
theorem free_of_two {h m : ℕ} (s' : GadgetStructure h m) (z : Fin m → Bool) (I : Finset (Fin m))
    (h1 : s'.Agrees z) (h2 : s'.Agrees (flipSet z I)) (i : Fin m) (hi : i ∈ I) : s'.c i = none := by
  rcases hc : s'.c i with _ | b
  · rfl
  · have e1 := h1 i b hc
    have e2 := h2 i b hc
    unfold flipSet at e2; rw [if_pos hi] at e2
    rw [e1] at e2; cases b <;> simp at e2
theorem dens_step (k X Sz' Sz Qz Qz' : ℝ) (hX : 0 < X) (hX' : X = (2 : ℝ) ^ (-k))
    (h1 : Sz' ≤ 1.0201 * Sz) (h2 : X * Sz ≤ Qz) (h3 : Qz ≤ 1.0201 * Qz') (hQ : 0 ≤ Qz') :
    (2 : ℝ) ^ (-(k + 1)) * Sz' ≤ Qz' := by
  have e : (2 : ℝ) ^ (-(k + 1)) = X * (1 / 2) := by
    rw [hX', neg_add, Real.rpow_add (by norm_num), Real.rpow_neg_one]; ring
  rw [e]
  have h4 : X * Sz' ≤ X * (1.0201 * Sz) := mul_le_mul_of_nonneg_left h1 hX.le
  nlinarith
theorem ratio_num (a b Gf Gt : ℝ) (hGt : 0 < Gt) (hfm : a * Gt = b * Gf) (hG : Gf ≤ 1.0201 * Gt)
    (hb : 0 ≤ b) : a ≤ 1.0201 * b := by
  have h1 : b * Gf ≤ b * (1.0201 * Gt) := mul_le_mul_of_nonneg_left hG hb
  have h2 : a * Gt ≤ (1.0201 * b) * Gt := by rw [hfm]; linarith
  exact le_of_mul_le_mul_right h2 hGt
theorem dens_new (r : ℕ) (hr1 : 1 ≤ r) (hr2' : 2 ≤ r) (Q : GadgetRectangle (gadgetLength (r * r)) (r * r))
    (s' : GadgetStructure (gadgetLength (r * r)) (r * r)) (z : Fin (r * r) → Bool) (I : Finset (Fin (r * r)))
    (hIc : I.card = r) (hfree : ∀ i ∈ I, s'.c i = none) (hzI : ∀ i ∈ I, z i = true)
    (hbalQ : StructureBalanced Q s') (hagQ : s'.Agrees z) (hag' : s'.Agrees (flipSet z I)) (K : ℝ)
    (hdQ : (2 : ℝ) ^ (-K) * ((slice s'.rectangle z).card : ℝ) ≤ ((slice Q z).card : ℝ)) :
    (2 : ℝ) ^ (-(K + 1)) * ((slice s'.rectangle (flipSet z I)).card : ℝ) ≤
      ((slice Q (flipSet z I)).card : ℝ) := by
  have hfm := flip_many s' z I hfree hzI
  rw [hIc] at hfm
  have hr2 : 2 ≤ r * r := le_trans hr2' (Nat.le_mul_of_pos_left r (by omega))
  have hrr : r ≤ r * r := Nat.le_mul_of_pos_left r (by omega)
  obtain ⟨hG, hGt⟩ := ratio_G (r * r) r hr2 hrr hr1
  have hfm' : ((slice s'.rectangle (flipSet z I)).card : ℝ) * ((G (gadgetLength (r * r)) true).card : ℝ) ^ r =
      ((slice s'.rectangle z).card : ℝ) * ((G (gadgetLength (r * r)) false).card : ℝ) ^ r := by
    exact_mod_cast hfm
  have hGt' : (0 : ℝ) < ((G (gadgetLength (r * r)) true).card : ℝ) ^ r := by
    have : (0 : ℝ) < (G (gadgetLength (r * r)) true).card := by exact_mod_cast hGt
    positivity
  have h1 := ratio_num _ _ _ _ hGt' hfm' hG (Nat.cast_nonneg _)
  have h3 := balance_cmp Q s' hbalQ z (flipSet z I) hagQ hag'
  have hX : (0 : ℝ) < (2 : ℝ) ^ (-K) := by positivity
  exact dens_step K ((2 : ℝ) ^ (-K)) _ _ _ _ hX rfl h1 hdQ h3 (Nat.cast_nonneg _)
theorem safe_case (r d : ℕ) (hr : 10 ^ 4 ≤ r) (hd1 : 24 ≤ d) (hd2 : (d : ℝ) ≤ r / 100)
    (F' : BlockInput (gadgetLength (r * r)) (r * r) → BlockInput (gadgetLength (r * r)) (r * r) → Bool)
    (t : ℕ) (z : Fin (r * r) → Bool) (s : GadgetStructure (gadgetLength (r * r)) (r * r))
    (R : GadgetRectangle (gadgetLength (r * r)) (r * r)) (k : ℝ)
    (hinv : IterInv r d F' t z s R k)
    (hleft : ((r * r : ℕ) : ℝ) / 6 < (leftWeight z : ℝ))
    (P : Protocol (BlockInput (gadgetLength (r * r)) (r * r)) (BlockInput (gadgetLength (r * r)) (r * r)))
    (he2 : (errCount P F' (multiSlice R (ZIJ r z s)) : ℝ) ≤ 0.02 * (multiSlice R (ZIJ r z s)).card)
    (qs : Finset (GadgetRectangle (gadgetLength (r * r)) (r * r)))
    (sf : GadgetRectangle (gadgetLength (r * r)) (r * r) → GadgetStructure (gadgetLength (r * r)) (r * r))
    (hsub : ∀ Q ∈ qs, Subrectangle Q R)
    (hPb : ∀ Q ∈ qs, ∀ p ∈ rectPoints Q, P.eval p.1 p.2 = true)
    (hdisj : ∀ Q ∈ qs, ∀ Q' ∈ qs, Q ≠ Q' → DisjointRectangles Q Q')
    (hsf : ∀ Q ∈ qs, Extends s (sf Q) ∧ (sf Q).Agrees z ∧ StructureBalanced Q (sf Q) ∧
      ((sf Q).width : ℝ) - s.width ≤ k + d + 12 ∧
      (2 : ℝ) ^ (-(k + d + 12 - (((sf Q).width : ℝ) - s.width))) *
        ((slice (sf Q).rectangle z).card : ℝ) ≤ ((slice Q z).card : ℝ))
    (S : Finset (GadgetRectangle (gadgetLength (r * r)) (r * r))) (hS : S ⊆ qs)
    (hgood : ∀ Q ∈ S, (newly s (sf Q)).card ≤ 3 * d)
    (hgoodsum : 0.2 * ((slice R z).card : ℝ) ≤ ∑ Q ∈ S, ((slice Q z).card : ℝ)) :
    ∃ (z' : Fin (r * r) → Bool) (s' : GadgetStructure (gadgetLength (r * r)) (r * r))
      (R' : GadgetRectangle (gadgetLength (r * r)) (r * r)) (k' : ℝ),
      IterInv r d F' (t + 1) z' s' R' k' := by
  classical
  obtain ⟨hk0, hw, hkb, ht, hRz⟩ := inv_bounds r d hr hd2 F' t z s R k hinv
  obtain ⟨hrw, hlw, hagz, hbal, hdens, hF, hpot⟩ := hinv
  have hr' : (10000 : ℝ) ≤ r := by exact_mod_cast hr
  have hr1 : 1 ≤ r := by omega
  have hJ := J_lower r s
  have hRzpos : (0 : ℝ) < (slice R z).card := by exact_mod_cast hRz
  obtain ⟨-, hJpos, hd3⟩ := D0_num r d k s.width (rightFree s).card hr' hd2 hkb hw hJ (by positivity)
  have hUl : (leftWeight z : ℝ) ≤ (Uset s z).card + s.width := by exact_mod_cast U_lower s z
  have hleft' : (r : ℝ) * r / 6 < leftWeight z := by push_cast at hleft; exact hleft
  obtain ⟨hc, hUr⟩ := U_num r d s.width (leftWeight z) (Uset s z).card hr' hd2 (by positivity) hw hleft' hUl
  have hUr' : r ≤ (Uset s z).card := by exact_mod_cast hUr
  have hIpos : (0 : ℝ) < ((Uset s z).powersetCard r).card := by
    rw [Finset.card_powersetCard]; exact_mod_cast Nat.choose_pos hUr'
  have hc' : (((3 * d : ℕ) : ℝ)) * r ≤ 0.2 * (Uset s z).card := by push_cast; linarith
  have hJD : (((3 * d : ℕ) : ℝ)) ≤ (rightFree s).card := by push_cast; linarith
  set 𝓘 := (Uset s z).powersetCard r with h𝓘
  have hbQ : ∀ Q ∈ S, (1 - 0.2) * (𝓘.card : ℝ) *
      ((((rightFree s).card : ℝ) - ((3 * d : ℕ) : ℝ)) * (slice Q z).card) ≤
      1.0201 * 1.0201 * ∑ I ∈ 𝓘, ((multiSlice Q (ZI z s I)).card : ℝ) := by
    intro Q hQ
    obtain ⟨hext, hagQ, hbalQ, -, -⟩ := hsf Q (hS hQ)
    exact b_sum_Q r hr1 z s (sf Q) Q hagQ hbalQ (3 * d) (hgood Q hQ) hJD 0.2 hc'
  have hb_sum : (1 - 0.2) * (𝓘.card : ℝ) *
      ((((rightFree s).card : ℝ) - ((3 * d : ℕ) : ℝ)) * ∑ Q ∈ S, ((slice Q z).card : ℝ)) ≤
      1.0201 * 1.0201 * ∑ p ∈ S ×ˢ 𝓘, ((multiSlice p.1 (ZI z s p.2)).card : ℝ) := by
    rw [Finset.sum_product, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum hbQ
  have ha_sum : ∑ p ∈ S ×ˢ 𝓘,
      (((multiSlice p.1 (ZI z s p.2)).filter (fun p => F' p.1 p.2 = false)).card : ℝ) ≤
      0.02 * ((multiSlice R (ZIJ r z s)).card : ℝ) := by
    rw [Finset.sum_product]
    have h1 := err_sum R qs S hS hsub hdisj P F' hPb (ZIJ r z s)
    have h2 : ∑ Q ∈ S, ∑ I ∈ 𝓘,
        (((multiSlice Q (ZI z s I)).filter (fun p => F' p.1 p.2 = false)).card : ℝ) ≤
        (errCount P F' (multiSlice R (ZIJ r z s)) : ℝ) := by
      have e : ∀ Q ∈ S, ∑ I ∈ 𝓘,
          (((multiSlice Q (ZI z s I)).filter (fun p => F' p.1 p.2 = false)).card : ℝ) =
          (((multiSlice Q (ZIJ r z s)).filter (fun p => F' p.1 p.2 = false)).card : ℝ) := by
        intro Q _; rw [h𝓘, ← a_sum r z s Q F']; push_cast; rfl
      rw [Finset.sum_congr rfl e]; exact_mod_cast h1
    linarith
  have hT2 := multi_upper R s hbal z hagz (ZIJ r z s) (ZIJ_agrees z s hagz r)
  have hZc : ((ZIJ r z s).card : ℝ) ≤ 𝓘.card * (rightFree s).card := by
    exact_mod_cast card_ZIJ r z s
  have hd3' : (((3 * d : ℕ) : ℝ)) ≤ 0.0001 * (rightFree s).card := by push_cast; linarith
  obtain ⟨hbpos, havg⟩ := safe_num _ _ _ _ _ _ _ _ _ hIpos hJpos hRzpos hd3' hgoodsum hb_sum ha_sum hT2 hZc
  have key := exists_ratio_le (S ×ˢ 𝓘)
    (fun p => (((multiSlice p.1 (ZI z s p.2)).filter (fun p => F' p.1 p.2 = false)).card : ℝ))
    (fun p => ((multiSlice p.1 (ZI z s p.2)).card : ℝ)) 0.14 (fun _ _ => Nat.cast_nonneg _)
    (fun _ _ => Nat.cast_nonneg _) (by norm_num) ?_ ?_
  rotate_left
  · exact hbpos
  · exact havg
  obtain ⟨⟨Q, I⟩, hQI, hbQI, haQI⟩ := key
  beta_reduce at hbQI haQI
  rw [Finset.mem_product] at hQI
  obtain ⟨hQS, hI𝓘⟩ := hQI
  have hI := hI𝓘
  rw [h𝓘, Finset.mem_powersetCard] at hI
  obtain ⟨hext, hagQ, hbalQ, hwQ, hdQ⟩ := hsf Q (hS hQS)
  have hne : (multiSlice Q (ZI z s I)).Nonempty := by
    rw [← Finset.card_pos]; exact_mod_cast hbQI
  obtain ⟨p, hp⟩ := hne
  rw [mem_multiSlice] at hp
  have hpw := hp.2
  rw [mem_ZI] at hpw
  obtain ⟨j, hj, hjw⟩ := hpw
  have hagw : (sf Q).Agrees (flipSet (flipSet z I) {j}) := by
    rw [hjw]; exact agrees_of_mem_rect (sf Q) p (hbalQ.1 hp.1)
  have hjI := (ZI_point z s I hI.1 j hj).2
  have hag' : (sf Q).Agrees (flipSet z I) := agrees_of_flip (sf Q) z hagQ I j hjI hagw
  have hfree : ∀ i ∈ I, (sf Q).c i = none := free_of_two (sf Q) z I hagQ hag'
  have hIU : ∀ i ∈ I, i.val < r * r / 2 ∧ z i = true := fun i hi => by
    have := (mem_Uset s z i).1 (hI.1 hi); exact ⟨this.1, this.2.2⟩
  have hwe : ((sf Q).width : ℝ) = s.width + (newly s (sf Q)).card := by
    exact_mod_cast width_eq' s (sf Q) hext
  refine ⟨flipSet z I, sf Q, Q, k + d + 12 - (((sf Q).width : ℝ) - s.width) + 1,
    ⟨?_, ?_, hag', hbalQ, ?_, ?_, ?_⟩⟩
  · rw [rightWeight_flip z I (fun i hi => (hIU i hi).1)]; exact hrw
  · have := leftWeight_flip z I hIU
    rw [hI.2] at this
    rw [Nat.mul_succ]; omega
  · 
    exact dens_new r hr1 (by omega) Q (sf Q) z I hI.2 hfree (fun i hi => (hIU i hi).2) hbalQ hagQ hag' _ hdQ
  · have heq : multiSlice Q (flipJ (flipSet z I) (sf Q)) = multiSlice Q (ZI z s I) := by
      rw [flipJ_eq s (sf Q) hext Q hbalQ.1 (flipSet z I) hag']
      apply multiSlice_congr; intro w; rw [mem_ZI, Finset.mem_image]
    rw [heq]
    have hct := card_true_false (multiSlice Q (ZI z s I)) (fun p => F' p.1 p.2)
    have hct' : ((((multiSlice Q (ZI z s I)).filter (fun p => F' p.1 p.2 = true)).card : ℕ) : ℝ) +
        (((multiSlice Q (ZI z s I)).filter (fun p => F' p.1 p.2 = false)).card : ℝ) =
        ((multiSlice Q (ZI z s I)).card : ℝ) := by exact_mod_cast hct
    linarith
  · have hn0 : (0 : ℝ) ≤ (newly s (sf Q)).card := Nat.cast_nonneg _
    push_cast
    linarith
end STEPAux
namespace STEPAux
open WatsonPseudodeterminism.MASeparation WatsonPseudodeterminism.MASeparation.LB
theorem rpow_m4 : (2 : ℝ) ^ (-(((0 : ℕ) : ℝ) + 4)) = 1 / 16 := by
  rw [Nat.cast_zero, zero_add, Real.rpow_neg (by norm_num),
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num
theorem cover_num (Rz A SQ : ℝ) (hRz : 0 < Rz) (hA : 0.55 * Rz ≤ A)
    (h : 0.99 * (A - 1 / 16 * Rz) ≤ SQ) : 0.48 * Rz ≤ SQ := by linarith
end STEPAux
open WatsonPseudodeterminism.MASeparation WatsonPseudodeterminism.MASeparation.LB
theorem solution (r d : ℕ) (hr : 10 ^ 4 ≤ r) (hreven : Even r) (hd1 : 24 ≤ d) (hd2 : (d : ℝ) ≤ r / 100)
    (F' : BlockInput (gadgetLength (r * r)) (r * r) → BlockInput (gadgetLength (r * r)) (r * r) → Bool)
    (hA : GoodApprox d F' (ValidSet (r * r)) 0.01)
    (t : ℕ) (z : Fin (r * r) → Bool) (s : GadgetStructure (gadgetLength (r * r)) (r * r))
    (R : GadgetRectangle (gadgetLength (r * r)) (r * r)) (k : ℝ)
    (hinv : IterInv r d F' t z s R k)
    (hleft : ((r * r : ℕ) : ℝ) / 6 < (leftWeight z : ℝ)) :
    ∃ (z' : Fin (r * r) → Bool) (s' : GadgetStructure (gadgetLength (r * r)) (r * r))
      (R' : GadgetRectangle (gadgetLength (r * r)) (r * r)) (k' : ℝ),
      IterInv r d F' (t + 1) z' s' R' k' ∨
        (IterInv r d F' t z' s' R' k' ∧ s.width < s'.width) := by
  classical
  have hinv0 := hinv
  obtain ⟨hk0, hw, hkb, ht, hRz⟩ := STEPAux.inv_bounds r d hr hd2 F' t z s R k hinv
  obtain ⟨hrw, hlw, hagz, hbal, hdens, hF, hpot⟩ := hinv
  obtain ⟨P, hPd, he1, he2⟩ := hA (multiSlice R (flipJ z s)) (multiSlice R (STEPAux.ZIJ r z s))
    (STEPAux.multiSlice_valid R _ (STEPAux.flipJ_rw z s hrw))
    (STEPAux.multiSlice_valid R _ (STEPAux.ZIJ_rw z s hrw r))
  have he1' : (errCount P F' (multiSlice R (flipJ z s)) : ℝ) ≤
      0.02 * ((multiSlice R (flipJ z s)).card : ℝ) := by linarith
  have he2' : (errCount P F' (multiSlice R (STEPAux.ZIJ r z s)) : ℝ) ≤
      0.02 * ((multiSlice R (STEPAux.ZIJ r z s)).card : ℝ) := by linarith
  have hboost := boost r d hr hreven hd1 hd2 F' t z s R k hinv0 P hPd he1'
  have hn : 2 ^ 10 ≤ r * r := by nlinarith
  obtain ⟨qs, hsub, hPb, hdisj, hcov, hstr⟩ :=
    decompose (r * r) hn s R hbal.1 z hagz k hdens P d 0 hPd true
  haveI : Nonempty (GadgetStructure (gadgetLength (r * r)) (r * r)) :=
    ⟨emptyStructure _ _⟩
  choose! sf hsf0 using hstr
  have hsf : ∀ Q ∈ qs, Extends s (sf Q) ∧ (sf Q).Agrees z ∧ StructureBalanced Q (sf Q) ∧
      ((sf Q).width : ℝ) - s.width ≤ k + d + 12 ∧
      (2 : ℝ) ^ (-(k + d + 12 - (((sf Q).width : ℝ) - s.width))) *
        ((slice (sf Q).rectangle z).card : ℝ) ≤ ((slice Q z).card : ℝ) := by
    intro Q hQ
    obtain ⟨h1, h2, h3, h4, h5⟩ := hsf0 Q hQ
    simp only [Nat.cast_zero, add_zero] at h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  rw [STEPAux.rpow_m4] at hcov
  have hRzpos : (0 : ℝ) < (slice R z).card := by exact_mod_cast hRz
  have hcov' := STEPAux.cover_num _ _ _ hRzpos hboost hcov
  set Gd := qs.filter (fun Q => (STEPAux.newly s (sf Q)).card ≤ 3 * d) with hGd
  set Bd := qs.filter (fun Q => ¬ (STEPAux.newly s (sf Q)).card ≤ 3 * d) with hBd
  have hsplit : ∑ Q ∈ Gd, ((slice Q z).card : ℝ) + ∑ Q ∈ Bd, ((slice Q z).card : ℝ) =
      ∑ Q ∈ qs, ((slice Q z).card : ℝ) := Finset.sum_filter_add_sum_filter_not _ _ _
  by_cases hsafe : 0.2 * ((slice R z).card : ℝ) ≤ ∑ Q ∈ Gd, ((slice Q z).card : ℝ)
  · obtain ⟨z', s', R', k', h⟩ := STEPAux.safe_case r d hr hd1 hd2 F' t z s R k hinv0 hleft P he2'
      qs sf hsub hPb hdisj hsf Gd (Finset.filter_subset _ _)
      (fun Q hQ => (Finset.mem_filter.1 hQ).2) hsafe
    exact ⟨z', s', R', k', Or.inl h⟩
  · push Not at hsafe
    have hbadsum : 0.28 * ((slice R z).card : ℝ) ≤ ∑ Q ∈ Bd, ((slice Q z).card : ℝ) := by linarith
    have hbad : ∀ Q ∈ Bd, (3 * (d : ℝ) + 1) ≤ ((sf Q).width : ℝ) - s.width := by
      intro Q hQ
      obtain ⟨hQq, hnot⟩ := Finset.mem_filter.1 hQ
      have hext := (hsf Q hQq).1
      have hwe : ((sf Q).width : ℝ) = s.width + (STEPAux.newly s (sf Q)).card := by
        exact_mod_cast STEPAux.width_eq' s (sf Q) hext
      have h1 : 3 * d + 1 ≤ (STEPAux.newly s (sf Q)).card := by omega
      have h2 : (3 * (d : ℝ) + 1) ≤ (STEPAux.newly s (sf Q)).card := by exact_mod_cast h1
      linarith
    obtain ⟨z', s', R', k', h⟩ := STEPAux.unsafe_case r d hr hd1 hd2 F' t z s R k hinv0 P he1'
      qs sf hsub hPb hdisj hsf Bd (Finset.filter_subset _ _) hbad hbadsum
    exact ⟨z', s', R', k', Or.inr h⟩
