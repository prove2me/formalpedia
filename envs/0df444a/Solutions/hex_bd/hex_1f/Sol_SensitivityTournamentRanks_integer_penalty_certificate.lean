-- Prove2me | solution 1 for SensitivityTournamentRanks.integer_penalty_certificate
-- status  : ACCEPTED   (prove)
-- author  : @Igor Valuev
-- created : 2026-11-27T21:42:06.202589+00:00
-- url     : https://prove2.me/submissions/7c37b389-dc70-41f6-9610-248f232b0fc6

import Definitions.hex_6b.hex_45.Def_SensitivityTournamentRankRules
namespace SensitivityTournamentRanks
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
variable {V : Type}
def edge (D : V → V → Prop) (v w : V) : ℕ := if D v w then 1 else 0
def score (D : V → V → Prop) (M : Finset V) (v : V) : ℕ := ∑ w ∈ M, edge D v w

theorem total_score (D : V → V → Prop) (loop : ∀ v, ¬D v v)
    (orient : ∀ v w, v ≠ w → (D v w ↔ ¬D w v)) (A : Finset V) :
    2*(∑ v ∈ A, score D A v) + A.card = A.card*A.card := by
  classical
  have pair (v w : V) : edge D v w + edge D w v + (if w=v then 1 else 0) = 1 := by
    by_cases same : v=w
    · subst w; simp [edge,loop]
    · by_cases yes : D v w
      · simp [edge,yes,(orient v w same).mp yes,Ne.symm same]
      · have yes' : D w v := by by_contra no; exact yes ((orient v w same).mpr no)
        simp [edge,yes,yes',Ne.symm same]
  have row (v : V) (hv : v ∈ A) :
      ((∑ w ∈ A, edge D v w) + ∑ w ∈ A, edge D w v) + 1 = A.card := calc
    _ = ∑ w ∈ A, (edge D v w + edge D w v + (if w=v then 1 else 0)) := by
      simp [Finset.sum_add_distrib,hv]
    _ = _ := by simp [pair]
  have counts := Finset.sum_congr (s₁:=A) rfl row
  have flip : (∑ v ∈ A, ∑ w ∈ A, edge D w v) = ∑ v ∈ A, ∑ w ∈ A, edge D v w := Finset.sum_comm
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one,flip] at counts
  unfold score
  omega

theorem marked_deficit (D : V → V → Prop) (loop : ∀ v, ¬D v v)
    (orient : ∀ v w, v ≠ w → (D v w ↔ ¬D w v)) (M : Finset V) (b : ℕ) :
    2*(∑ v ∈ M, (b-score D M v)) ≤ b*(b+1) := by
  classical
  let A := M.filter (fun v => score D M v < b)
  have sub : A ⊆ M := Finset.filter_subset _ _
  have cut : (∑ v ∈ A, (b-score D M v)) = ∑ v ∈ M, (b-score D M v) := by
    dsimp only [A]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    split_ifs <;> omega
  have count : (∑ v ∈ A, (b-score D M v)) + ∑ v ∈ A, score D M v = A.card*b := calc
    _ = ∑ v ∈ A, (b-score D M v + score D M v) := Finset.sum_add_distrib.symm
    _ = ∑ v ∈ A, b := by
      apply Finset.sum_congr rfl
      intro v hv
      exact Nat.sub_add_cancel (Finset.mem_filter.mp hv).2.le
    _ = _ := by simp
  have stay : (∑ v ∈ A, score D A v) ≤ ∑ v ∈ A, score D M v :=
    Finset.sum_le_sum (fun v _ => Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; omega))
  have pairs := total_score D loop orient A
  rw [cut] at count
  have square : 0 ≤ ((A.card : ℤ)-b)*((A.card : ℤ)-b-1) := by
    by_cases h : (A.card : ℤ) ≤ b
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  zify at stay count pairs ⊢
  nlinarith

theorem score_insert_self (D : V → V → Prop) (loop : ∀ v, ¬D v v) (v : V) (M : Finset V) :
    score D (insert v M) v = score D M v := by
  classical
  by_cases h : v ∈ M
  · rw [Finset.insert_eq_of_mem h]
  · simp [score,Finset.sum_insert h,edge,loop]

theorem split_at (H : Finset V) (v : V) (hv : v ∈ H) (f : Finset V → ℕ)
    (ins : ∀ M, f (insert v M) = f M) :
    (∑ M ∈ H.powerset, f M) = 2 * ∑ M ∈ H.powerset, if v∈M then f M else 0 := by
  classical
  let A := H.erase v
  have out : v ∉ A := Finset.notMem_erase _ _
  have restore : insert v A = H := Finset.insert_erase hv
  rw [← restore,Finset.sum_powerset_insert out,Finset.sum_powerset_insert out]
  have empty : (∑ M ∈ A.powerset, if v∈M then f M else 0) = 0 :=
    Finset.sum_eq_zero fun M h => if_neg (fun inside => out (Finset.mem_powerset.mp h inside))
  simp only [empty,Finset.mem_insert_self,if_true,ins,zero_add]
  omega

theorem twice_marked (H : Finset V) (f : V → Finset V → ℕ)
    (ins : ∀ v M, f v (insert v M) = f v M) :
    (∑ M ∈ H.powerset, ∑ v ∈ H, f v M) = 2*(∑ M ∈ H.powerset, ∑ v ∈ M, f v M) := by
  classical
  calc
    _ = ∑ v ∈ H, ∑ M ∈ H.powerset, f v M := Finset.sum_comm
    _ = ∑ v ∈ H, 2*(∑ M ∈ H.powerset, if v ∈ M then f v M else 0) :=
      Finset.sum_congr rfl (fun v hv => split_at H v hv _ (ins v))
    _ = 2*(∑ M ∈ H.powerset, ∑ v ∈ H, if v ∈ M then f v M else 0) := by
      rw [← Finset.mul_sum,Finset.sum_comm]
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro M h
      rw [← Finset.sum_filter]
      have eq : H.filter (fun v => v ∈ M) = M := by
        ext v
        exact ⟨fun h' => (Finset.mem_filter.mp h').2,fun h' => Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp h h',h'⟩⟩
      rw [eq]

end
end SensitivityTournamentRanks
namespace SensitivityTournamentRanks
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
variable {V : Type} [Fintype V]
omit [Fintype V] in
theorem agrees_sub {x y : Input V} {A B : Finset (Query V)} (H : agrees x y B) (sub : A ⊆ B) :
    agrees x y A := fun z hz => H z (sub hz)

omit [Fintype V] in
theorem score_card (G : Gate V) (M : Finset V) (v : V) :
    score G.arc M v = (M.filter (G.arc v)).card := by
  classical
  simp only [score,edge,Finset.card_filter]

end
end SensitivityTournamentRanks
namespace SensitivityTournamentRanks.MonotoneGuard
open SensitivityTournamentRanks
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
variable {V : Type} [Fintype V]

omit [Fintype V] in
theorem weighted_marking (D : V → V → Prop) (loop : ∀ v,¬D v v)
    (orient : ∀ v w,v≠w → (D v w ↔ ¬D w v)) (H : Finset V) (b : ℕ) :
    ∃ M ⊆ H,2*M.card+2*(∑ v∈H,(b-score D M v)) ≤ H.card+2*(b*(b+1)) := by
  classical
  have marks := twice_marked H (fun _ _ => 1) (by intros;rfl)
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at marks
  have deficits := twice_marked H (fun v M => b-score D M v)
    (fun v M => congrArg (fun n : ℕ => b-n) (score_insert_self D loop v M))
  have lower : 2*(∑ M∈H.powerset,∑ v∈M,(b-score D M v)) ≤ ∑ _M∈H.powerset,b*(b+1) := by
    rw [Finset.mul_sum];exact Finset.sum_le_sum (fun M _ => marked_deficit D loop orient M b)
  have av : (∑ M∈H.powerset,(2*M.card+2*(∑ v∈H,(b-score D M v)))) ≤
      ∑ _M∈H.powerset,(H.card+2*(b*(b+1))) := by
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,←marks,deficits,Finset.sum_const,smul_eq_mul]
    simp only [Finset.sum_const,smul_eq_mul] at lower
    nlinarith only [lower]
  obtain ⟨M,hm,h⟩ := Finset.exists_le_of_sum_le (Finset.powerset_nonempty H) av
  exact ⟨M,Finset.mem_powerset.mp hm,h⟩

def pins (x : Input V) (R : Finset V) (extra : ℕ) : Finset (Query V) :=
  (R ×ˢ (Finset.univ : Finset Bool)).image (fun p => (p.1,p.2,x p.1 p.2+extra))

omit [Fintype V] in
theorem pin_bound (x : Input V) (R : Finset V) (extra : ℕ) : (pins x R extra).card ≤ 2*R.card := by
  calc
    _ ≤ (R ×ˢ (Finset.univ : Finset Bool)).card := Finset.card_image_le
    _ = _ := by simp [Finset.card_product,Nat.mul_comm]

omit [Fintype V] in
theorem pin_member (x : Input V) (R : Finset V) (extra : ℕ) (w : V) (hw : w∈R) (b : Bool) :
    (w,b,x w b+extra)∈pins x R extra :=
  Finset.mem_image.mpr ⟨(w,b),Finset.mem_product.mpr ⟨hw,Finset.mem_univ _⟩,rfl⟩

end
end SensitivityTournamentRanks.MonotoneGuard
namespace Reach215WeightedTournament
open SensitivityTournamentRanks
open SensitivityTournamentRanks.MonotoneGuard (pins pin_bound pin_member weighted_marking)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
variable {V : Type} [Fintype V]

structure Rule (V : Type) extends Gate V where
  cost : V → V → (Bool → ℕ) → ℕ
  monotone_cost : ∀ v w a b, (∀ c, a c ≤ b c) → cost v w a ≤ cost v w b
  primary : ∀ v w a, g ≤ a (label v w) → 1 ≤ cost v w a

def outgoing (G : Rule V) (v : V) := Finset.univ.filter (G.arc v)
def total (G : Rule V) (v : V) (x : Input V) := ∑ w ∈ outgoing G v, G.cost v w (x w)
def wins (G : Rule V) (v : V) (x : Input V) : Prop :=
  total G v x ≤ G.q ∧ target G.toGate x v (total G v x)

omit [Fintype V] in
theorem select_residual (A : Finset V) (f : V → ℕ) (b : ℕ) :
    ∃ U ⊆ A, U.card ≤ b ∧ min b (∑ w∈A,f w) ≤ ∑ w∈U,f w := by
  classical
  let P := A.filter (fun w => 0<f w)
  have sub : P ⊆ A := Finset.filter_subset _ _
  by_cases h : b ≤ P.card
  · obtain ⟨U,hu,card⟩ := Finset.exists_subset_card_eq h
    refine ⟨U,hu.trans sub,card.le, (min_le_left _ _).trans ?_⟩
    calc
      b = ∑ _w∈U,1 := by simp [card]
      _ ≤ _ := Finset.sum_le_sum fun w hw => (Finset.mem_filter.mp (hu hw)).2
  · have eq : (∑ w∈P,f w) = ∑ w∈A,f w := by
      apply Finset.sum_subset sub
      intro w hw hn
      simpa [P,hw] using hn
    exact ⟨P,sub,(Nat.le_of_not_ge h),eq ▸ min_le_right _ _⟩

omit [Fintype V] in
theorem split_charge (A S : Finset V) (f : V → ℕ) (sub : S ⊆ A) (on : ∀ w∈S, 1 ≤ f w) :
    S.card + (∑ w∈A,(f w - (if w∈S then 1 else 0))) = ∑ w∈A,f w := by
  classical
  have eq : (∑ w∈A, if w∈S then 1 else 0) = S.card := by
    rw [← Finset.sum_filter]
    have hs : A.filter (fun w => w∈S) = S := by ext w; simp; exact fun hw => sub hw
    simp [hs]
  rw [←eq,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w hw
  by_cases h : w∈S
  · have := on w h
    simp [h];omega
  · simp [h]

theorem force_total (G : Rule V) (v : V) (x : Input V) (S : Finset V)
    (sub : S ⊆ outgoing G v) (on : ∀ w∈S, 1 ≤ G.cost v w (x w))
    (t : ℕ) (h : t ≤ total G v x) :
    ∃ Q : Finset (Query V), Q.card ≤ 2*(t-S.card) ∧
      ∀ y, (∀ w∈S,1 ≤ G.cost v w (y w)) → agrees x y Q → t ≤ total G v y := by
  classical
  let residual (z : Input V) (w : V) := G.cost v w (z w) - if w∈S then 1 else 0
  have split (z : Input V) (hz : ∀ w∈S, 1≤G.cost v w (z w)) :
      S.card + ∑ w∈outgoing G v, residual z w = total G v z := split_charge _ _ _ sub hz
  have hx := split x on
  have enough : t-S.card ≤ ∑ w∈outgoing G v, residual x w := by omega
  obtain ⟨U,hu,sz,pr⟩ := select_residual (outgoing G v) (residual x) (t-S.card)
  rw [min_eq_left enough] at pr
  refine ⟨pins x U 0,(pin_bound _ _ _).trans (by omega),?_⟩
  intro y hy a
  have keep : (∑ w∈U,residual x w) ≤ ∑ w∈U,residual y w := by
    apply Finset.sum_le_sum
    intro w hw
    apply Nat.sub_le_sub_right
    apply G.monotone_cost
    intro c
    exact (a _ (pin_member x U 0 w hw c)).mp (by simp)
  have bigger : (∑ w∈U,residual y w) ≤ ∑ w∈outgoing G v,residual y w :=
    Finset.sum_le_sum_of_subset_of_nonneg hu (by intros;omega)
  have total_y := split y hy
  omega

omit [Fintype V] in
theorem failed_target (G : Gate V) (v : V) (x : Input V) (m : ℕ) (off : ¬target G x v m) :
    ∃ Q : Finset (Query V),Q.card≤2 ∧ ∀ y,agrees x y Q → ∀ t, m≤t → ¬target G y v t := by
  classical
  by_cases low : ∀ b,G.lo m ≤ x v b
  · have high (b : Bool) : ¬G.hi m ≤ x v b := fun h => off ⟨low,b,h⟩
    let Q : Finset (Query V) := {(v,false,G.hi m),(v,true,G.hi m)}
    refine ⟨Q,Finset.card_le_two,?_⟩
    rintro y agree t ht ⟨_,b,hb⟩
    exact high b ((agree (v,b,G.hi m) (by cases b <;> simp [Q])).mpr ((G.hi_mono ht).trans hb))
  · push Not at low
    obtain ⟨b,hb⟩ := low
    refine ⟨{(v,b,G.lo m)},by simp,?_⟩
    intro y a t ht yes
    exact (not_le_of_gt hb) ((a _ (Finset.mem_singleton_self _)).mpr ((G.lo_mono ht).trans (yes.1 b)))

theorem reject_row (G : Rule V) (v : V) (x : Input V) (S : Finset V)
    (sub : S ⊆ outgoing G v) (on : ∀ w∈S,1≤G.cost v w (x w)) (off : ¬wins G v x) :
    ∃ Q : Finset (Query V), Q.card ≤ 2*(G.q+1-S.card) ∧
      ∀ y,(∀ w∈S,1≤G.cost v w (y w)) → agrees x y Q → ¬wins G v y := by
  classical
  by_cases many : G.q < total G v x
  · obtain ⟨Q,sz,keep⟩ := force_total G v x S sub on (G.q+1) many
    exact ⟨Q,sz,fun y hy a win => (not_lt_of_ge win.1) (keep y hy a)⟩
  let m := total G v x
  have mcap : m≤G.q := Nat.le_of_not_gt many
  have lower := split_charge (outgoing G v) S (fun w => G.cost v w (x w)) sub on
  have base : S.card ≤ m := by change S.card ≤ ∑ w∈outgoing G v, G.cost v w (x w);omega
  obtain ⟨A,sa,hold⟩ := force_total G v x S sub on m (Nat.le_refl _)
  obtain ⟨B,sb,stop⟩ := failed_target G.toGate v x m (fun yes => off ⟨mcap,yes⟩)
  refine ⟨A∪B,(Finset.card_union_le _ _).trans (by omega),?_⟩
  intro y hy a yes
  exact stop y (agrees_sub a Finset.subset_union_right) _ (hold y hy (agrees_sub a Finset.subset_union_left)) yes.2

theorem reject_certificate (G : Rule V) (loop : ∀ v, ¬G.arc v v)
    (orient : ∀ v w, v ≠ w → (G.arc v w ↔ ¬G.arc w v)) (x : Input V)
    (off : ∀ v, ¬ wins G v x) :
    ∃ U : Finset (Query V), U.card ≤ Fintype.card V+2*((G.q+1)*(G.q+2)) ∧
      ∀ y, agrees x y U → ∀ v, ¬wins G v y := by
  classical
  let H := Finset.univ.filter (fun v => ∀ c, G.g ≤ x v c)
  let W := Finset.univ \ H
  obtain ⟨M,sub,budget⟩ := weighted_marking G.arc loop orient H (G.q+1)
  let S := fun v => M.filter (G.arc v)
  have marked (w : V) (hw : w ∈ M) (c : Bool) : G.g ≤ x w c :=
    (Finset.mem_filter.mp (sub hw)).2 c
  have inside (v : V) : S v ⊆ outgoing G v := by
    intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hw).2⟩
  have free (v : V) : ∀ w∈S v, 1≤G.cost v w (x w) := by
    intro w hw
    exact G.primary v w _ (marked w (Finset.mem_filter.mp hw).1 _)
  choose C size keep using fun v => reject_row G v x (S v) (inside v) (free v) (off v)
  have ch (v : V) (hv : v ∈ W) : ∃ c, ¬G.g ≤ x v c := by
    by_contra! no
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,no⟩)
  choose! pick hpick using ch
  let O : Finset (Query V) := W.image (fun v => (v,pick v,G.g))
  let B : Finset (Query V) := (M.image (fun v => (v,false,G.g))) ∪ (M.image (fun v => (v,true,G.g)))
  let D := H.biUnion C
  have boundO : O.card ≤ W.card := Finset.card_image_le
  have boundB : B.card ≤ 2*M.card := by
    apply (Finset.card_union_le _ _).trans
    have l : (M.image (fun v => ((v,false,G.g) : Query V))).card ≤ M.card := Finset.card_image_le
    have r : (M.image (fun v => ((v,true,G.g) : Query V))).card ≤ M.card := Finset.card_image_le
    omega
  have boundD : D.card ≤ ∑ v ∈ H, (2*(G.q+1-score G.arc M v)) := by
    exact (Finset.card_biUnion_le).trans (Finset.sum_le_sum (fun v _ => by simpa [score_card G.toGate,S] using size v))
  have partition : W.card+H.card = Fintype.card V := by
    simpa only [Finset.card_univ] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ H)
  refine ⟨(O ∪ B) ∪ D,?_,?_⟩
  · have a := Finset.card_union_le O B
    have b := Finset.card_union_le (O ∪ B) D
    rw [Finset.mul_sum,show G.q+1+1=G.q+2 by omega] at budget
    omega
  intro y agree v yes
  by_cases mem : v ∈ H
  · apply keep v y _ _ yes
    · intro w hw
      obtain ⟨hm,adj⟩ := Finset.mem_filter.mp hw
      suffices on : G.g ≤ y w (G.label v w) from G.primary v w (y w) on
      have pins (c : Bool) : (w,c,G.g) ∈ B := by
        cases c
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w,hm,rfl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w,hm,rfl⟩)
      exact (agree _ (Finset.mem_union_left _ (Finset.mem_union_right _ (pins _)))).mp (marked w hm _)
    · exact agrees_sub agree (fun z hz => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v,mem,hz⟩))
  · have vw : v ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,mem⟩
    apply hpick v vw
    have query : (v,pick v,G.g) ∈ O := Finset.mem_image.mpr ⟨v,vw,rfl⟩
    apply (agree _ (Finset.mem_union_left _ (Finset.mem_union_left _ query))).mpr
    exact (G.guard_le.trans (G.lo_mono (Nat.zero_le _))).trans (yes.2.1 (pick v))


theorem accept_certificate (G : Rule V) (x : Input V) (v : V) (on : wins G v x)
    (d : ℕ) (degree : (Finset.univ.filter (G.arc v)).card ≤ d) :
    ∃ U : Finset (Query V), U.card ≤ 2*d+3 ∧ ∀ y,agrees x y U → wins G v y := by
  classical
  let t := total G v x
  let R := Finset.univ.filter (G.arc v)
  let A := pins x R 1
  obtain ⟨c,strong⟩ := on.2.2
  let B : Finset (Query V) := {(v,false,G.lo t),(v,true,G.lo t),(v,c,G.hi t)}
  have a : A.card ≤ 2*d := (pin_bound x R 1).trans (Nat.mul_le_mul_left 2 degree)
  have b : B.card ≤ 3 := Finset.card_le_three
  refine ⟨A ∪ B,(Finset.card_union_le _ _).trans (Nat.add_le_add a b),?_⟩
  intro y agree
  have le : total G v y ≤ t := by
    apply Finset.sum_le_sum
    intro w hR
    apply G.monotone_cost
    intro b
    have z := agree _ (Finset.mem_union_left _ (pin_member x R 1 w hR b))
    change x w b+1 ≤ x w b ↔ x w b+1 ≤ y w b at z
    omega
  refine ⟨le.trans on.1,fun b => (G.lo_mono le).trans ?_,c,(G.hi_mono le).trans ?_⟩
  · exact (agree (v,b,G.lo t) (Finset.mem_union_right _ (by cases b <;> simp [B]))).mp (on.2.1 b)
  · exact (agree (v,c,G.hi t) (Finset.mem_union_right _ (by simp [B]))).mp strong

theorem certificate (G : Rule V) (loop : ∀ v,¬G.arc v v)
    (orient : ∀ v w,v≠w → (G.arc v w ↔ ¬G.arc w v)) (d : ℕ)
    (degree : ∀ v,(Finset.univ.filter (G.arc v)).card ≤ d) (cap : 2*d+1 ≤ Fintype.card V)
    (x : Input V) :
    ∃ U : Finset (Query V), U.card ≤ Fintype.card V+2*((G.q+1)*(G.q+2)) ∧
      ∀ y,agrees x y U → ((∃ v,wins G v x) ↔ ∃ v,wins G v y) := by
  classical
  by_cases yes : ∃ v,wins G v x
  · obtain ⟨v,hv⟩ := yes
    obtain ⟨U,sz,h⟩ := accept_certificate G x v hv d (degree v)
    refine ⟨U,sz.trans (by nlinarith),fun y a => ⟨fun _ => ⟨v,h y a⟩,fun _ => ⟨v,hv⟩⟩⟩
  · obtain ⟨U,sz,h⟩ := reject_certificate G loop orient x (fun v hv => yes ⟨v,hv⟩)
    exact ⟨U,sz,fun y a => ⟨fun h => (yes h).elim,fun ⟨v,hv⟩ => (h y a v hv).elim⟩⟩

end
end Reach215WeightedTournament

open SensitivityTournamentRanks
open scoped Classical

theorem solution {V : Type} [Fintype V] (G : Gate V)
    (cost : V → V → (Bool → ℕ) → ℕ)
    (mono : ∀ v w a b, (∀ c, a c ≤ b c) → cost v w a ≤ cost v w b)
    (primary : ∀ v w a, G.g ≤ a (G.label v w) → 1 ≤ cost v w a)
    (loop : ∀ v, ¬G.arc v v) (orient : ∀ v w, v ≠ w → (G.arc v w ↔ ¬G.arc w v))
    (d : ℕ) (degree : ∀ v, (Finset.univ.filter (G.arc v)).card ≤ d)
    (regular : 2*d+1 ≤ Fintype.card V) (x : Input V) :
    let totalCost := fun (y : Input V) (v : V) =>
      ∑ w ∈ Finset.univ.filter (G.arc v), cost v w (y w)
    let accepts := fun (y : Input V) => ∃ v,
      totalCost y v ≤ G.q ∧ target G y v (totalCost y v)
    ∃ U : Finset (Query V), U.card ≤ Fintype.card V+2*((G.q+1)*(G.q+2)) ∧
      ∀ y, agrees x y U → (accepts x ↔ accepts y) := by
  let W : Reach215WeightedTournament.Rule V := ⟨G,cost,mono,primary⟩
  exact Reach215WeightedTournament.certificate W loop orient d degree regular x
