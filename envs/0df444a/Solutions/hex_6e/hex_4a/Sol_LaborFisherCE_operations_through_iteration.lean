-- Prove2me | solution 1 for LaborFisherCE.operations_through_iteration
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:28:13.051564+00:00
-- url     : https://prove2.me/submissions/31fda947-867c-42a3-aef6-74261d211d12

import Theorems.hex_30.hex_52.Thm_LaborFisherCE_reachable_invariant
import Definitions.hex_e7.hex_1d.Def_LaborFisherCE_Algorithm1
open LaborFisherCE Finset Classical

private def best {k} (v : Fin k → ℝ) (l : Fin k) := ∀ t, v t ≤ v l
private def boost {k} (T : Finset (Fin k)) (a : ℝ) (v : Fin k → ℝ) (l : Fin k) :=
  if l ∈ T then a * v l else v l

private lemma boost_cont {k} (T : Finset (Fin k)) (v : Fin k → ℝ) l :
    Continuous (fun a => boost T a v l) := by
  by_cases h : l ∈ T <;> simp [boost,h] <;> fun_prop

private lemma closed_wins {k} (T : Finset (Fin k)) (v : Fin k → ℝ) l :
    IsClosed {a | best (boost T a v) l} := by
  unfold best
  simp_rw [Set.ofPred_forall]
  exact isClosed_iInter fun r => isClosed_le (boost_cont T v r) (boost_cont T v l)

private lemma user_wins {n m k} (M : LinearMarket n m k) (p : Fin k → ℝ) (hp : ∀ l, 0 < p l)
    (S : Finset (Fin k)) (a : ℝ) (ha : 0 < a) i l :
    IsMBB M.v (scaleOn S a p) i l ↔ best (boost Sᶜ a (fun r => M.v i r / p r)) l := by
  have H r : M.v i r / scaleOn S a p r * a = boost Sᶜ a (fun r => M.v i r / p r) r := by
    by_cases hr : r ∈ S
    · simp [scaleOn,hr,boost]; field_simp
    · simp [scaleOn,hr,boost,mul_comm]
  simp only [IsMBB,best,← H,mul_le_mul_iff_left₀ ha]

private lemma worker_wins {n m k} (M : LinearMarket n m k) (p : Fin k → ℝ) (hp : ∀ l, 0 < p l)
    (hc : ∀ j l, 0 < M.c j l) (S : Finset (Fin k)) (a : ℝ) (ha : 0 < a) j l :
    IsMPB M.c (scaleOn S a p) l j ↔ best (boost S a (fun r => p r / M.c j r)) l := by
  have H r : 0 < scaleOn S a p r := by unfold scaleOn; split <;> first | exact mul_pos ha (hp r) | exact hp r
  have W r : scaleOn S a p r / M.c j r = boost S a (fun r => p r / M.c j r) r := by
    by_cases h : r ∈ S <;> simp [scaleOn,boost,h,mul_div_assoc]
  unfold IsMPB best
  simp only [← W,div_le_div_iff₀ (H _) (H _),div_le_div_iff₀ (hc _ _) (hc _ _)]
  simp [mul_comm]

private lemma scale_one {k} (S : Finset (Fin k)) (p : Fin k → ℝ) : scaleOn S 1 p = p := by
  ext l; simp [scaleOn]

private lemma boost_one {k} (T : Finset (Fin k)) (v : Fin k → ℝ) : boost T 1 v = v := by
  ext l; simp [boost]

private def transfer {n k} (z : Fin n → Fin k → ℝ) (i : Fin n) (l r : Fin k) (a : ℝ)
    (j t) := if j=i ∧ t=l then z i l-a else if j=i ∧ t=r then z i r+a else z j t

private lemma tr_repr {n k} (z : Fin n → Fin k → ℝ) (i l r) (d : ℝ) (hne : l ≠ r) (j t) :
    transfer z i l r d j t = z j t + (if j=i ∧ t=r then d else 0) -
      (if j=i ∧ t=l then d else 0) := by
  unfold transfer
  split_ifs <;> grind

private lemma tr_row {n k} (z : Fin n → Fin k → ℝ) (i l r) (d : ℝ) (hne : l ≠ r) j :
    ∑ t, transfer z i l r d j t = ∑ t, z j t := by
  simp_rw [tr_repr z i l r d hne]
  by_cases h : j=i <;> simp [h,sum_add_distrib,sum_sub_distrib]

private lemma tr_col {n k} (z : Fin n → Fin k → ℝ) (i l r) (d : ℝ) (hne : l ≠ r) t :
    ∑ j, transfer z i l r d j t = (∑ j, z j t) + (if t=r then d else 0) -
      (if t=l then d else 0) := by
  simp_rw [tr_repr z i l r d hne]
  by_cases h : t=r <;> by_cases h' : t=l <;> simp [h,h',hne,hne.symm,sum_add_distrib,sum_sub_distrib]

private lemma tr_nn {n k} {z : Fin n → Fin k → ℝ} (hn : ∀ j t, 0 ≤ z j t) (i l r)
    {d : ℝ} (hd : 0 ≤ d) (hub : d ≤ z i l) j t : 0 ≤ transfer z i l r d j t := by
  unfold transfer
  split_ifs <;> first | exact sub_nonneg.mpr hub | exact add_nonneg (hn _ _) hd | exact hn _ _

private lemma tr_edges {n k} {z : Fin n → Fin k → ℝ} {P : Fin n → Fin k → Prop}
    (hedge : ∀ j t, 0 < z j t → P j t) {i l r d} (hd : 0 ≤ d) (h : P i r) j t
    (hpos : 0 < transfer z i l r d j t) : P j t := by
  unfold transfer at hpos
  split_ifs at hpos with h₁ h₂
  · obtain ⟨rfl,rfl⟩ := h₁
    exact hedge _ _ (by linarith)
  · obtain ⟨rfl,rfl⟩ := h₂
    exact h
  · exact hedge _ _ hpos

private def amount {k} (d bar : Fin k → ℝ) (lam : ℝ) (l) (z : ℝ) :=
  min z (d l - lam*bar l)

private def moved {k} (d : Fin k → ℝ) (l r) (a : ℝ) (t : Fin k) :=
  d t + (if t=r then a else 0) - (if t=l then a else 0)

private lemma surplus_spend {n m k} (s : AlgState n m k) (lam i l r) (hne : l ≠ r) :
    let d := surplus s.b s.e
    let a := amount d s.Δbar lam l (s.b i l)
    surplus (spendMove lam s i l r).b (spendMove lam s i l r).e = moved d l r a := by
  intro d a
  funext t
  change (∑ j, transfer s.b i l r a j t) - ∑ j, s.e j t = _
  rw [tr_col _ _ _ _ _ hne]
  unfold moved d surplus; ring

private lemma surplus_earn {n m k} (s : AlgState n m k) (lam j l r) (hne : l ≠ r) :
    let d := surplus s.b s.e
    let a := amount d s.Δbar lam l (s.e j r)
    surplus (earnMove lam s j l r).b (earnMove lam s j l r).e = moved d l r a := by
  intro d a
  funext t
  change (∑ i, s.b i t) - ∑ i, transfer s.e j r l a i t = _
  rw [tr_col _ _ _ _ _ hne.symm]
  unfold moved d surplus; ring

private lemma sum_surplus {n m k} {M : LinearMarket n m k} (hm : M.Standing) {s : AlgState n m k}
    (hb : ∀ i, ∑ l, s.b i l = M.B i) (he : ∀ j, ∑ l, s.e j l = M.E j) :
    ∑ l, surplus s.b s.e l = 0 := by
  simp only [surplus,sum_sub_distrib]
  rw [sum_comm,sum_comm (s := (univ : Finset (Fin k))) (t := (univ : Finset (Fin m)))]
  simp_rw [hb,he]
  exact sub_eq_zero.mpr hm.1.2.2.2.2.2

private lemma large_pos {k} (hk : 0 < k) {d : Fin k → ℝ} (hd : ∑ l, d l = 0)
    (hn : ∃ l, d l ≠ 0) {S : Finset (Fin k)} (hs : IsLargeSurplusSet k d S) :
    S.Nonempty ∧ ∀ l ∈ S, 0 < d l := by
  classical
  have hpos : ∃ t, 0 < d t := by
    by_contra! h
    obtain ⟨l,hl⟩ := hn
    exact hl ((sum_eq_zero_iff_of_nonpos (fun t (_ : t ∈ univ) => h t)).mp hd l (mem_univ _))
  obtain ⟨t,ht⟩ := hpos
  have hk' : 1 < k := by
    by_contra! hh
    have h : k = 1 := by omega
    subst k
    simpa [Subsingleton.elim t 0,show d 0 = 0 by simpa using hd] using ht
  obtain ⟨S₀,H,hg,hstop⟩ := hs
  clear hstop
  obtain ⟨r,_,hr⟩ := exists_max_image univ d ⟨t,mem_univ _⟩
  have hstart : S₀.Nonempty ∧ ∀ l ∈ S₀, 0 < d l :=
    ⟨⟨r,(H r).2 (fun l => hr l (mem_univ _))⟩, fun l hl => ht.trans_le ((H l).1 hl t)⟩
  induction hg with
  | refl => exact hstart
  | tail h step ih =>
    obtain ⟨l,_,_,⟨q,hq,hbound⟩,rfl⟩ := step
    refine ⟨insert_nonempty _ _,?_⟩
    intro r hr
    rcases mem_insert.mp hr with rfl | h
    · have hfac : 0 < 1 - 1/(k:ℝ) := by
        have H : (1:ℝ)<k := by exact_mod_cast hk'
        exact sub_pos.mpr ((div_lt_one (by positivity)).mpr H)
      exact (mul_pos hfac (ih.2 q hq)).trans_le hbound
    · exact ih.2 _ h

private abbrev Edges (n m k : ℕ) := (Fin n ⊕ Fin m) × Fin k

private def favP {n m k} (M : LinearMarket n m k) (S : Finset (Fin k)) (p : Fin k → ℝ) :
    Edges n m k → Prop
  | (.inl i,l) => l ∉ S ∧ IsMBB M.v p i l
  | (.inr j,l) => l ∈ S ∧ IsMPB M.c p l j

private def cleanP {n m k} (S : Finset (Fin k)) (b : Fin n → Fin k → ℝ) (e : Fin m → Fin k → ℝ) :
    Edges n m k → Prop
  | (.inl i,l) => l ∉ S ∨ b i l = 0
  | (.inr j,l) => l ∈ S ∨ e j l = 0

private noncomputable def fav {n m k} (M : LinearMarket n m k) (s : AlgState n m k) :=
  univ.filter (favP M s.S s.p)
private noncomputable def clean {n m k} (s : AlgState n m k) :=
  univ.filter (cleanP s.S s.b s.e)
private noncomputable def rank {n m k} (M : LinearMarket n m k) (s : AlgState n m k) : ℕ :=
  match s.phase with
  | .check => 0
  | .done => 1
  | .spend => 4*((fav M s).card+(clean s).card)+1
  | .earn => 4*((fav M s).card+(clean s).card)+2
  | .price => 4*((fav M s).card+(clean s).card)+3

private def span (n m k : ℕ) := 8*((n+m)*k)+4

private lemma rank_lt {n m k} (M : LinearMarket n m k) (s : AlgState n m k) : rank M s < span n m k := by
  have h₁ : (fav M s).card ≤ (n+m)*k := by simpa [Edges] using card_le_univ (fav M s)
  have h₂ : (clean s).card ≤ (n+m)*k := by simpa [Edges] using card_le_univ (clean s)
  cases hp : s.phase <;> simp [rank,hp,span] <;> omega

private lemma boost_keeps {k} {T : Finset (Fin k)} {v : Fin k → ℝ} (hn : ∀ l, 0≤v l)
    {a : ℝ} (ha : 1<a) {l} (hl : l ∈ T) (h : best v l) : best (boost T a v) l := by
  intro t
  by_cases ht : t ∈ T
  · simpa [boost,ht,hl] using mul_le_mul_of_nonneg_left (h t) (zero_lt_one.trans ha).le
  · simp [boost,ht,hl]
    nlinarith [h t,mul_nonneg (sub_nonneg.mpr ha.le) (hn l)]

private lemma boost_new {k} {T : Finset (Fin k)} {v : Fin k → ℝ} (hn : ∀ l, 0≤v l)
    {a : ℝ} (ha : 1<a) {l} (h : best (boost T a v) l) (h' : ¬best v l) : l ∈ T := by
  by_contra hl
  apply h'
  intro t
  have hh := h t
  by_cases ht : t ∈ T
  · simp [boost,ht,hl] at hh
    nlinarith [mul_nonneg (sub_nonneg.mpr ha.le) (hn t)]
  · simpa [boost,ht,hl] using hh

private lemma price_rank {n m k} (M : LinearMarket n m k) (hm : M.Standing) (ha : M.Assumption1)
    (s : AlgState n m k) (hp : ∀ l, 0<s.p l) {a : ℝ} (ha' : 1<a)
    (hnew : NewEdge M s.p (scaleOn s.S a s.p)) :
    (fav M s).card < (univ.filter (favP M s.S (scaleOn s.S a s.p))).card := by
  have H := zero_lt_one.trans ha'
  have hw j l : IsMPB M.c s.p l j ↔ best (fun r => s.p r/M.c j r) l := by
    simpa [scale_one,boost_one] using worker_wins M s.p hp ha.2.1 s.S 1 one_pos j l
  have hb i r : 0 ≤ M.v i r / s.p r := div_nonneg (hm.2.1 i r) (hp r).le
  have he j r : 0 ≤ s.p r/M.c j r := div_nonneg (hp r).le (ha.2.1 j r).le
  apply card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · rintro ⟨i|j,l⟩ h <;> apply mem_filter.mpr <;> refine ⟨mem_univ _,?_⟩
    · obtain ⟨hl,hh⟩ := (mem_filter.mp h).2
      exact ⟨hl,(user_wins M s.p hp s.S a H i l).2 (boost_keeps (hb i) ha' (mem_compl.mpr hl) hh)⟩
    · obtain ⟨hl,hh⟩ := (mem_filter.mp h).2
      exact ⟨hl,(worker_wins M s.p hp ha.2.1 s.S a H j l).2 (boost_keeps (he j) ha' hl ((hw j l).1 hh))⟩
  · intro eq
    rcases hnew with ⟨i,l,hh,hn⟩|⟨l,j,hh,hn⟩
    · have hl := boost_new (hb i) ha' ((user_wins M _ hp _ _ H _ _).1 hh) hn
      have mem : (Sum.inl i,l) ∈ fav M s := eq ▸ mem_filter.mpr ⟨mem_univ _,mem_compl.mp hl,hh⟩
      exact hn (mem_filter.mp mem).2.2
    · have hl := boost_new (he j) ha' ((worker_wins M _ hp ha.2.1 _ _ H _ _).1 hh) (fun h => hn ((hw j l).2 h))
      have mem : (Sum.inr j,l) ∈ fav M s := eq ▸ mem_filter.mpr ⟨mem_univ _,hl,hh⟩
      exact hn (mem_filter.mp mem).2.2

private lemma clean_spend {n m k} (s : AlgState n m k) {i l r} (hl : l ∈ s.S) (hr : r ∉ s.S)
    (h : 0 < s.b i l) :
    (clean s).card < (univ.filter (cleanP s.S (transfer s.b i l r (s.b i l)) s.e)).card := by
  apply card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · rintro ⟨j|j,t⟩ hc <;> apply mem_filter.mpr <;> refine ⟨mem_univ _,?_⟩
    · change t ∉ s.S ∨ transfer s.b i l r (s.b i l) j t = 0
      obtain ht|ht := (mem_filter.mp hc).2
      · exact Or.inl ht
      · unfold transfer
        split_ifs <;> grind
    · exact (mem_filter.mp hc).2
  · intro he
    have nh : (Sum.inl i,l) ∉ clean s := by simp [clean,cleanP,hl,h.ne']
    exact nh (he ▸ mem_filter.mpr ⟨mem_univ _,Or.inr (by simp [transfer])⟩)

private lemma clean_earn {n m k} (s : AlgState n m k) {j l r} (hl : l ∈ s.S) (hr : r ∉ s.S)
    (h : 0 < s.e j r) :
    (clean s).card < (univ.filter (cleanP s.S s.b (transfer s.e j r l (s.e j r)))).card := by
  apply card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · rintro ⟨i|i,t⟩ hc <;> apply mem_filter.mpr <;> refine ⟨mem_univ _,?_⟩
    · exact (mem_filter.mp hc).2
    · change t ∈ s.S ∨ transfer s.e j r l (s.e j r) i t = 0
      obtain ht|ht := (mem_filter.mp hc).2
      · exact Or.inl ht
      · unfold transfer
        split_ifs <;> grind
  · intro he
    have nh : (Sum.inr j,r) ∉ clean s := by simp [clean,cleanP,hr,h.ne']
    exact nh (he ▸ mem_filter.mpr ⟨mem_univ _,Or.inr (by simp [transfer])⟩)

private lemma move_full {b x y : ℝ} (hn : x - min b (x-y) ≠ y) : min b (x-y) = b := by
  apply min_eq_left
  by_contra! h
  exact hn (by rw [min_eq_right h.le]; ring)

private lemma step_rank {n m k} (M : LinearMarket n m k) (hm : M.Standing) (ha : M.Assumption1)
    {eps lam : ℝ} {s t} (h : AlgorithmInvariant M lam s) (st : Step M eps lam s t) :
    span n m k*s.iter+rank M s < span n m k*t.iter+rank M t := by
  have reset (u : AlgState n m k) (hu : u.iter=s.iter+1) :
      span n m k*s.iter+rank M s < span n m k*u.iter+rank M u := by
    rw [hu,Nat.mul_add,Nat.mul_one]
    have := rank_lt M s
    omega
  cases st with
  | start S ph _ _ => simp [rank,ph]
  | stop ph _ => simp [rank,ph]
  | spendEnd ph _ =>
    simp only [rank,ph]; change _ < _ + (4*((fav M s).card + (clean s).card)+2); omega
  | earnEnd ph _ =>
    simp only [rank,ph]; change _ < _ + (4*((fav M s).card + (clean s).card)+3); omega
  | price a ph h1 new _ =>
    obtain hh := price_rank M hm ha s h.pp h1 new
    simp only [rank,ph]
    change _ < span n m k*s.iter + (4*((univ.filter (favP M s.S (scaleOn s.S a s.p))).card+(clean s).card)+1)
    omega
  | spend i l r ph move =>
    obtain ⟨hl,hr,hp,_⟩ := move
    have hne : l ≠ r := fun he => hr (he ▸ hl)
    let u := spendMove lam s i l r
    let a := amount (surplus s.b s.e) s.Δbar lam l (s.b i l)
    let test := surplus u.b u.e l = lam*s.Δbar l
    have Hp : u.phase = if test then Phase.check else Phase.spend := rfl
    have Hi : u.iter = if test then s.iter+1 else s.iter := rfl
    by_cases H : test
    · exact reset u (Hi.trans (if_pos H))
    · change span n m k*s.iter + rank M s < span n m k*u.iter + rank M u
      have HA : a = s.b i l := by
        apply move_full
        intro eq
        apply H
        have he := congrFun (surplus_spend s lam i l r hne) l
        simpa [moved,hne,amount,eq] using he
      have hn : (clean s).card < (clean u).card := by
        change _ < (univ.filter (cleanP s.S (transfer s.b i l r a) s.e)).card
        rw [HA]; exact clean_spend s hl hr hp
      have hv : fav M u = fav M s := rfl
      simp only [rank,ph,Hp,Hi,if_neg H,hv]
      omega
  | earn j l r ph move =>
    obtain ⟨hl,hr,hp,_⟩ := move
    have hne : l ≠ r := fun he => hr (he ▸ hl)
    let u := earnMove lam s j l r
    let a := amount (surplus s.b s.e) s.Δbar lam l (s.e j r)
    let test := surplus u.b u.e l = lam*s.Δbar l
    have Hp : u.phase = if test then Phase.check else Phase.earn := rfl
    have Hi : u.iter = if test then s.iter+1 else s.iter := rfl
    by_cases H : test
    · exact reset u (Hi.trans (if_pos H))
    · change span n m k*s.iter + rank M s < span n m k*u.iter + rank M u
      have HA : a = s.e j r := by
        apply move_full
        intro eq
        apply H
        have he := congrFun (surplus_earn s lam j l r hne) l
        simpa [moved,hne,amount,eq] using he
      have hn : (clean s).card < (clean u).card := by
        change _ < (univ.filter (cleanP s.S s.b (transfer s.e j r l a))).card
        rw [HA]; exact clean_earn s hl hr hp
      have hv : fav M u = fav M s := rfl
      simp only [rank,ph,Hp,Hi,if_neg H,hv]
      omega

private lemma ops_step {n m k} {M : LinearMarket n m k} {eps lam} {s t} (st : Step M eps lam s t) :
    t.ops = s.ops + opsPerStep n m k := by cases st <;> rfl

theorem solution {n m k} (M : LinearMarket n m k) (hm : M.Standing) (ha : M.Assumption1)
    (eps lam : ℝ) (heps : 0<eps) (hlam : lam<1) (s : AlgState n m k)
    (hs : Reachable M eps lam s) :
    s.ops ≤ opsPerStep n m k * ((8*((n+m)*k)+4)*(s.iter+1)) := by
  have H : s.ops ≤ opsPerStep n m k*(span n m k*s.iter+rank M s) := by
    induction hs with
    | refl =>
      change opsPerStep n m k ≤ opsPerStep n m k*(span n m k*1+0)
      apply Nat.le_mul_of_pos_right
      simp [span]
    | tail hs st ih =>
      have hh := step_rank M hm ha (reachable_invariant M hm ha heps hlam _ hs) st
      rw [ops_step st]
      calc
        _ ≤ _ := Nat.add_le_add_right ih _
        _ = _ := (Nat.mul_succ _ _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ hh
  apply H.trans (Nat.mul_le_mul_left _ ?_)
  change _ ≤ span n m k*(s.iter+1)
  rw [Nat.mul_succ]
  exact Nat.add_le_add_left (rank_lt M s).le _
