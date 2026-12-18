-- Prove2me | solution 1 for FranklWang2026.daykin_four
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:54:57.013745+00:00
-- url     : https://prove2.me/submissions/b1757640-87f8-485a-a14d-f885118f90ed

import Theorems.hex_81.hex_59.Thm_FranklWang2026_cross_union_bound
import Theorems.hex_67.hex_bf.Thm_FranklWang2026_lemma_3_1
import Theorems.hex_56.hex_12.Thm_FranklWang2026_prop_2_5_le

open Finset FranklWang2026

namespace TripleBound
variable {α : Type*} [DecidableEq α] {X : Finset α} {F : Finset (Finset α)} {p y : α} {t : ℕ}

private def OnGround (X : Finset α) (F : Finset (Finset α)) := ∀ A ∈ F, A ⊆ X
private def Covers (X : Finset α) (F : Finset (Finset α)) := ∀ x ∈ X, ∃ A ∈ F, x ∈ A
private def Triple (X : Finset α) (F : Finset (Finset α)) (t : ℕ) :=
  ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, (A ∪ B ∪ C).card + (t + 1) ≤ X.card

private lemma compress_eq (p y : α) (A : Finset α) : UV.compress {y} {p} A =
    if y ∉ A ∧ p ∈ A then insert y (A.erase p) else A := by
  by_cases hy : y ∉ A ∧ p ∈ A
  · rw [UV.compress_of_disjoint_of_le (disjoint_singleton_left.mpr hy.1)
        (singleton_subset_iff.mpr hy.2), if_pos hy]
    have hne : y ≠ p := by grind
    ext; simp only [sup_eq_union,mem_union,mem_insert,mem_singleton,mem_sdiff,mem_erase]; grind only
  · rw [UV.compress, if_neg (by simpa only [disjoint_singleton_left, le_eq_subset,
      singleton_subset_iff] using hy), if_neg hy]

private lemma lift_member {A : Finset α} (ha : A ∈ UV.compression {y} {p} F) :
    ∃ B ∈ F, (A ∉ F → p ∈ B) ∧ ∀ x ∈ A, Equiv.swap p y x ∈ insert p B := by
  rcases UV.mem_compression.mp ha with ⟨ha,hb⟩|⟨ha,B,hb,he⟩
  · refine ⟨_,hb,by simp [ha],?_⟩
    intro x hx
    rw [compress_eq,Equiv.swap_apply_def]
    split_ifs <;> simp only [mem_insert,mem_erase] <;> grind only
  · rw [compress_eq] at he
    split at he
    · subst A
      refine ⟨B,hb,fun _ => by grind,?_⟩
      intro x hx
      rw [Equiv.swap_apply_def]
      simp only [mem_insert,mem_erase] at hx ⊢
      split_ifs <;> grind only
    · subst A; contradiction

private lemma triple_shift (h : Triple X F t) (p y : α) : Triple X (UV.compression {y} {p} F) t := by
  intro A ha B hb C hc
  by_cases hall : A ∈ F ∧ B ∈ F ∧ C ∈ F
  · exact h A hall.1 B hall.2.1 C hall.2.2
  obtain ⟨U,hu,pu,au⟩ := lift_member ha
  obtain ⟨V,hv,pv,bv⟩ := lift_member hb
  obtain ⟨W,hw,pw,cw⟩ := lift_member hc
  have hp : p ∈ U ∪ V ∪ W := by simp only [mem_union]; tauto
  have hle : (A ∪ B ∪ C).card ≤ (U ∪ V ∪ W).card := by
    apply card_le_card_of_injOn (Equiv.swap p y) _ (Equiv.swap p y).injective.injOn
    intro x hx
    simp only [Set.mem_setOf_eq,mem_coe,mem_union] at hx ⊢
    rcases hx with (hx|hx)|hx
    · have := mem_insert.mp (au x hx); grind
    · have := mem_insert.mp (bv x hx); grind
    · have := mem_insert.mp (cw x hx); grind
  exact (Nat.add_le_add_right hle _).trans (h U hu V hv W hw)

private def base (p : α) (F : Finset (Finset α)) := F.filter (fun A => p ∉ A)

private lemma shifted (hf : OnGround X F) (hc : Covers X F) (ht : Triple X F t) (hp : p ∈ X) :
    ∃ G : Finset (Finset α), F.card ≤ G.card ∧ OnGround X G ∧ Triple X G t ∧
      (∀ x ∈ X, {x} ∈ G) ∧ (∀ A ∈ G, p ∈ A → ∀ y ∈ X, y ∉ A → insert y (A.erase p) ∈ G) := by
  classical
  let allowed (G : Finset (Finset α)) := F.card ≤ G.card ∧ Triple X G t ∧ ∀ x ∈ X, {x} ∈ G
  let pool := X.powerset.powerset.filter allowed
  let D := F.biUnion powerset
  have memD (A : Finset α) : A ∈ D ↔ ∃ B ∈ F, A ⊆ B := by simp [D]
  have hd : D ∈ pool := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,card_le_card ?_,?_,?_⟩
    · intro A ha
      obtain ⟨B,hb,h⟩ := (memD A).mp ha
      exact mem_powerset.mpr (h.trans (hf B hb))
    · exact fun A ha => (memD _).mpr ⟨A,ha,Subset.rfl⟩
    · intro A ha B hb C hc
      obtain ⟨U,hu,h1⟩ := (memD A).mp ha
      obtain ⟨V,hv,h2⟩ := (memD B).mp hb
      obtain ⟨W,hw,h3⟩ := (memD C).mp hc
      exact (Nat.add_le_add_right (card_le_card (union_subset_union (union_subset_union h1 h2) h3)) _).trans
        (ht U hu V hv W hw)
    · intro x hx
      obtain ⟨A,ha,h⟩ := hc x hx
      exact (memD _).mpr ⟨A,ha,singleton_subset_iff.mpr h⟩
  obtain ⟨G,hg,hmax⟩ := exists_max_image pool (fun G => (base p G).card) ⟨D,hd⟩
  obtain ⟨hsub,hcard,htr,hsg⟩ := mem_filter.mp hg
  have gon : OnGround X G := fun _ h => mem_powerset.mp (mem_powerset.mp hsub h)
  refine ⟨G,hcard,gon,htr,hsg,?_⟩
  intro A ha hpa y hy hya
  let K := UV.compression {y} {p} G
  have hk : K ∈ pool := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,by simpa [K] using hcard,triple_shift htr p y,?_⟩
    · intro B hb
      apply mem_powerset.mpr
      rcases UV.mem_compression.mp hb with ⟨hb,_⟩|⟨_,C,hc,rfl⟩
      · exact gon _ hb
      rw [compress_eq]
      split
      · exact insert_subset hy ((erase_subset _ _).trans (gon C hc))
      · exact gon C hc
    · intro x hx
      apply UV.mem_compression.mpr
      refine .inl ⟨hsg x hx,?_⟩
      rw [compress_eq]
      split
      · rename_i h
        have : p = x := mem_singleton.mp h.2
        subst x
        simpa using hsg y hy
      · exact hsg x hx
  have hle : base p G ⊆ base p K := by
    intro B hb
    obtain ⟨hb,hpb⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨UV.mem_compression.mpr (.inl ⟨hb,by simp [compress_eq,hpb,hb]⟩),hpb⟩
  have eq := eq_of_subset_of_card_le hle (hmax K hk)
  have hmove : insert y (A.erase p) ∈ K := by
    simpa only [compress_eq,if_pos (show y ∉ A ∧ p ∈ A from ⟨hya,hpa⟩)] using
      (UV.compress_mem_compression (u := ({y} : Finset α)) (v := {p}) ha)
  have hne : p ≠ y := by grind
  have hmem : insert y (A.erase p) ∈ base p K := mem_filter.mpr ⟨hmove,by simp [hne]⟩
  rw [← eq] at hmem
  exact (mem_filter.mp hmem).1

private lemma more_missed (ht : Triple X F t) (hp : p ∈ X)
    (hs : ∀ A ∈ F, p ∈ A → ∀ y ∈ X, y ∉ A → insert y (A.erase p) ∈ F) :
    Triple (X.erase p) (link F p) (t+2) := by
  intro A ha B hb C hc
  obtain ⟨U,hu,rfl⟩ := mem_image.mp ha
  obtain ⟨V,hv,rfl⟩ := mem_image.mp hb
  obtain ⟨W,hw,rfl⟩ := mem_image.mp hc
  obtain ⟨hu,pu⟩ := mem_filter.mp hu
  obtain ⟨hv,pv⟩ := mem_filter.mp hv
  obtain ⟨hw,pw⟩ := mem_filter.mp hw
  have step (A B : Finset α) (ha : A ∈ F) (hb : B ∈ F) (hpa : p ∈ A) :
      ∃ A' ∈ F, (A ∪ B ∪ W).card < (A' ∪ B ∪ W).card := by
    have hlt : (A ∪ B ∪ W).card < X.card := by have := ht A ha B hb W hw; omega
    obtain ⟨y,hy,hn⟩ := exists_mem_notMem_of_card_lt_card hlt
    have hya : y ∉ A := fun h => hn (mem_union_left W (mem_union_left B h))
    refine ⟨_,hs A ha hpa y hy hya,card_lt_card ?_⟩
    refine ⟨?_,fun h => hn (h (mem_union_left W (mem_union_left B (mem_insert_self _ _))))⟩
    intro x hx
    simp only [mem_union,mem_insert,mem_erase] at hx ⊢
    by_cases e : x = p
    · exact .inr (e.symm ▸ pw)
    · tauto
  obtain ⟨U',hu',h1⟩ := step U V hu hv pu
  obtain ⟨V',hv',h2⟩ := step V U' hv hu' pv
  rw [union_comm V U',union_comm V' U'] at h2
  have eq : U.erase p ∪ V.erase p ∪ W.erase p = (U ∪ V ∪ W).erase p := by
    ext; simp only [mem_union,mem_erase]; tauto
  rw [eq]
  have h3 := ht U' hu' V' hv' W hw
  have h4 := card_erase_add_one (mem_union_right (U ∪ V) pw)
  have h5 := card_erase_add_one hp
  omega

private noncomputable def bound : ℕ → ℝ
  | 0 => 1 / 2
  | 1 => 1 / 4
  | k+2 => 1 / 8 * (5 / 8)^k

private noncomputable def covBound (k : ℕ) : ℝ := 5 / 16 * (5 / 8)^k

private lemma cov_le (k : ℕ) : covBound k ≤ bound k := by
  match k with
  | 0 => norm_num [covBound,bound]
  | 1 => norm_num [covBound,bound]
  | k+2 =>
    simp only [covBound,bound,pow_add]
    nlinarith [show (0:ℝ) < (5/8)^k by positivity]

private lemma twice (k : ℕ) : bound k ≤ 2 * bound (k+1) := by
  match k with
  | 0 => norm_num [bound]
  | 1 => norm_num [bound]
  | k+2 =>
    change (1:ℝ)/8 * (5/8)^k ≤ 2 * (1/8 * (5/8)^(k+1))
    rw [pow_succ]
    nlinarith [show (0:ℝ) < (5/8)^k by positivity]

variable [Fintype α]

private lemma pair (hf : OnGround X F) (h : IsCrossUnionOn X F F) :
    (F.card : ℝ) ≤ (1/2 : ℝ) * 2^X.card := by
  have h' : (F.card : ℝ) + F.card ≤ 2^X.card := by
    exact_mod_cast (cross_union_bound X F F hf hf h).1
  linarith

private lemma density_bound (X : Finset α) (F : Finset (Finset α)) (t : ℕ) (hf : OnGround X F)
    (ht : Triple X F t) : (F.card : ℝ) ≤ bound t * 2^X.card ∧
      (Covers X F → (F.card : ℝ) ≤ covBound t * 2^X.card) := by
  induction X using Finset.strongInductionOn generalizing F t with
  | _ X ih =>
    by_cases ne : F.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero]
      have hpos : 0 < covBound t := by unfold covBound; positivity
      have hpos' := hpos.trans_le (cov_le t)
      exact ⟨by positivity,fun _ => by positivity⟩
    obtain ⟨A,ha⟩ := ne
    have hx : X.Nonempty := card_pos.mp (by have := ht A ha A ha A ha; omega)
    have cover (hc : Covers X F) : (F.card : ℝ) ≤ covBound t * 2^X.card := by
      obtain ⟨p,hp⟩ := hx
      obtain ⟨G,hcard,hg,htr,hsg,hs⟩ := shifted hf hc ht hp
      have link_on : OnGround (X.erase p) (link G p) := by
        intro U hu
        obtain ⟨V,hv,rfl⟩ := mem_image.mp hu
        exact erase_subset_erase _ (hg _ (mem_filter.mp hv).1)
      have hb := (ih (X.erase p) (erase_ssubset hp) (link G p) (t+2) link_on
        (more_missed htr hp hs)).1
      have base_on : OnGround (X.erase p) (base p G) := by
        intro U hu x hxu
        obtain ⟨hu,hn⟩ := mem_filter.mp hu
        exact mem_erase.mpr ⟨fun e => hn (e ▸ hxu),hg U hu hxu⟩
      have ha : ((base p G).card : ℝ) ≤ 1/2 * (5/8)^t * 2^(X.erase p).card := by
        cases t with
        | zero =>
          rw [pow_zero,mul_one]
          apply pair base_on
          intro U hu V hv eq
          have h := htr U (mem_filter.mp hu).1 V (mem_filter.mp hv).1 {p} (hsg p hp)
          rw [eq,show X.erase p ∪ {p} = X by ext; grind] at h
          omega
        | succ k =>
          have hbase : Triple (X.erase p) (base p G) k := by
            intro U hu V hv W hw
            have := htr U (mem_filter.mp hu).1 V (mem_filter.mp hv).1 W (mem_filter.mp hw).1
            have := card_erase_add_one hp
            omega
          have hcov : Covers (X.erase p) (base p G) := by
            intro x hx
            obtain ⟨hne,hx⟩ := mem_erase.mp hx
            exact ⟨{x},mem_filter.mpr ⟨hsg x hx,by simp [Ne.symm hne]⟩,by simp⟩
          have h := (ih (X.erase p) (erase_ssubset hp) _ k base_on hbase).2 hcov
          rw [show (1:ℝ)/2 * (5/8)^(k+1) = covBound k by unfold covBound; ring]
          exact h
      have sum : (link G p).card + (base p G).card = G.card := by
        unfold link base
        rw [card_image_of_injOn,card_filter_add_card_filter_not]
        intro U hu V hv e
        exact (insert_erase (mem_filter.mp hu).2).symm.trans
          ((congrArg (insert p) e).trans (insert_erase (mem_filter.mp hv).2))
      have hfg : (F.card : ℝ) ≤ (link G p).card + ((base p G).card : ℝ) := by
        exact_mod_cast hcard.trans_eq sum.symm
      rw [← card_erase_add_one hp,pow_succ]
      unfold covBound
      rw [bound] at hb
      linarith
    refine ⟨?_,cover⟩
    by_cases hc : Covers X F
    · exact (cover hc).trans (mul_le_mul_of_nonneg_right (cov_le t) (by positivity))
    unfold Covers at hc
    push Not at hc
    obtain ⟨p,hp,hmiss⟩ := hc
    cases t with
    | zero =>
      apply pair hf
      exact fun U hu V hv e => by
        have : p ∈ U ∪ V := by rw [e]; exact hp
        exact (mem_union.mp this).elim (hmiss U hu) (hmiss V hv)
    | succ k =>
      have hon : OnGround (X.erase p) F := by
        intro U hu x hx
        exact mem_erase.mpr ⟨fun e => hmiss U hu (e ▸ hx),hf U hu hx⟩
      have hsm : Triple (X.erase p) F k := by
        intro U hu V hv W hw
        have := ht U hu V hv W hw
        have := card_erase_add_one hp
        omega
      have h := (ih (X.erase p) (erase_ssubset hp) F k hon hsm).1
      rw [← card_erase_add_one hp,pow_succ]
      exact h.trans (by linear_combination (2:ℝ)^(X.erase p).card * twice k)

private lemma fourier (F : Finset (Finset α)) (h4 : IsRUnion 4 F) (hd : IsDownset F)
    (h : (F.card : ℝ) ≤ (1/8 : ℝ) * 2^(Fintype.card α)) :
    (minDeg F : ℝ) ≤ (2:ℝ)^((Fintype.card α : ℤ)-5) := by
  apply (lemma_3_1 F h4 hd).trans
  let m : ℝ := 2 ^ Fintype.card α
  have hm : 0 < m := by unfold m; positivity
  rw [zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0),zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0),zpow_natCast]
  rw [show (2:ℝ)^(5:ℤ) = 32 by norm_num, zpow_one]
  let u : ℝ := Real.sqrt ((F.card : ℝ)/(m/2))
  have hu : u^2 = (F.card : ℝ)/(m/2) := Real.sq_sqrt (by positivity)
  have hsmall : u^2 ≤ 1/4 := by rw [hu, div_le_iff₀ (by positivity)]; change _ ≤ 1/8*m at h; linarith
  have hle : 0 ≤ 1/2-u := by nlinarith
  have he : (F.card : ℝ) = u^2 * (m/2) := ((eq_div_iff (by positivity)).mp hu).symm
  change (F.card : ℝ)/2 * (1-u) ≤ m/32
  rw [he]
  have hn : 0 ≤ 1/4 + u/2 - u^2 := by nlinarith [show 0 ≤ u from Real.sqrt_nonneg _]
  nlinarith only [mul_nonneg (mul_nonneg hle hn) hm.le]

private lemma closure (F : Finset (Finset α)) (h : IsRUnion 4 F) :
    IsRUnion 4 (F.biUnion powerset) := by
  classical
  intro s hs ne hn hall
  have pick : ∀ A : Finset α, ∃ B, A ∈ s → B ∈ F ∧ A ⊆ B := by
    intro A
    by_cases ha : A ∈ s
    · obtain ⟨B,hb,h⟩ := mem_biUnion.mp (hs ha)
      exact ⟨B,fun _ => ⟨hb,mem_powerset.mp h⟩⟩
    · exact ⟨A,by simp [ha]⟩
  choose f hf using pick
  apply h (s.image f) (by intro B hb; obtain ⟨A,ha,rfl⟩ := mem_image.mp hb; exact (hf A ha).1)
    (ne.image _) (card_image_le.trans hn)
  apply le_antisymm (subset_univ _)
  rw [← hall]
  exact Finset.sup_le (fun A ha => (show id A ≤ id (f A) from (hf A ha).2).trans
    (Finset.le_sup (f := id) (mem_image_of_mem f ha)))

private lemma down (F : Finset (Finset α)) (h4 : IsRUnion 4 F) (hd : IsDownset F) :
    (minDeg F : ℝ) ≤ (2:ℝ)^((Fintype.card α : ℤ)-5) := by
  by_contra! hn
  have cov (x : α) : ∃ A ∈ F, x ∈ A := by
    have hpos : 0 < minDeg F := by exact_mod_cast (lt_trans (by positivity) hn : (0:ℝ) < minDeg F)
    obtain ⟨A,hA⟩ := card_pos.mp (hpos.trans_le (ciInf_le' (deg F) x))
    exact ⟨A,mem_filter.mp hA⟩
  have ht : Triple univ F 2 := by
    intro A ha B hb C hc
    have forbid (D : Finset α) (hd : D ∈ F) : A ∪ B ∪ C ∪ D ≠ univ := by
      have hf := h4 {A,B,C,D} (by intro S hs; simp at hs; grind) (by simp) (by
        have := card_insert_le A {B,C,D}
        have := card_insert_le B {C,D}
        have := card_insert_le C {D}
        simp only [card_singleton] at *
        omega)
      simpa only [sup_insert,sup_singleton,id_eq,sup_eq_union,union_assoc] using hf
    have hne : A ∪ B ∪ C ≠ univ := fun e => forbid A ha (by simp [e])
    obtain ⟨x,hx⟩ := nonempty_of_ne_empty (show univ \ (A ∪ B ∪ C) ≠ ∅ by simpa using hne)
    obtain ⟨E,hE,hxE⟩ := cov x
    have hlt := card_lt_card (show A ∪ B ∪ C ⊂ A ∪ B ∪ C ∪ E from
      ⟨subset_union_left,fun h => (mem_sdiff.mp hx).2 (h (mem_union_right _ hxE))⟩)
    have hlu := card_lt_card (show A ∪ B ∪ C ∪ E ⊂ univ from
      Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,forbid E hE⟩)
    have hno : (A ∪ B ∪ C).card + 2 ≠ Fintype.card α :=
      fun e => hn.not_ge (prop_2_5_le F h4 A B C ha hb hc e)
    rw [card_univ] at hlu ⊢
    omega
  have hbound := (density_bound univ F 2 (fun _ _ => subset_univ _) ht).1
  rw [card_univ] at hbound
  exact hn.not_ge (fourier F h4 hd (by simpa [bound] using hbound))

end TripleBound
open TripleBound

theorem solution {α : Type*} [Fintype α] [DecidableEq α] (F : Finset (Finset α)) (h4 : IsRUnion 4 F) :
    (minDeg F : ℝ) ≤ (2 : ℝ) ^ ((Fintype.card α : ℤ) - 5) := by
  let D := F.biUnion powerset
  have hd : IsDownset D := by
    intro A ha B hb
    obtain ⟨U,hu,h⟩ := mem_biUnion.mp ha
    exact mem_biUnion.mpr ⟨U,hu,mem_powerset.mpr (hb.trans (mem_powerset.mp h))⟩
  have hm : minDeg F ≤ minDeg D := by
    apply ciInf_mono (OrderBot.bddBelow _)
    intro x
    apply card_le_card
    intro A ha
    obtain ⟨ha,hx⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨A,ha,mem_powerset_self _⟩,hx⟩
  exact (Nat.cast_le.mpr hm).trans (down D (closure F h4) hd)
