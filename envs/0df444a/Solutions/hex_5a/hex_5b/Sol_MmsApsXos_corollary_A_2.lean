-- Prove2me | solution 1 for MmsApsXos.corollary_A_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:48:51.590639+00:00
-- url     : https://prove2.me/submissions/922fd85c-3303-4722-b9e8-afcdf5ad1dfe

import Definitions.hex_36.hex_ab.Def_MmsApsXos_Algorithm2
open Finset MmsApsXos

private lemma three_parts {m : ℕ} (T : Finset (Fin m)) (w : Fin m → ℝ) (a : ℝ)
    (hw : ∀ e, 0≤w e) (ha : 0<a) (hsmall : ∀ e ∈ T, w e<a) (hbig : 2*a ≤ ∑ e ∈ T,w e) :
    ∃ P Q R : Finset (Fin m), Disjoint P Q ∧ Disjoint P R ∧ Disjoint Q R ∧
      P ∪ Q ∪ R = T ∧ ∀ X ∈ [P,Q,R], (∑ e ∈ X,w e) ≤ (∑ e ∈ T,w e)/2 := by
  classical
  let h := (∑ e ∈ T,w e)/2
  let F := T.powerset.filter (fun X => (∑ e ∈ X,w e) ≤ h)
  have hF : ∅ ∈ F := by simp [F,h]; linarith
  obtain ⟨P,hP,hmax⟩ := exists_max_image F card ⟨∅,hF⟩
  obtain ⟨hp,hval⟩ := mem_filter.mp hP
  have hPT := mem_powerset.mp hp
  have hne : T \ P ≠ ∅ := by
    intro he
    have := sdiff_eq_empty_iff_subset.mp he
    have hh := le_antisymm hPT this
    subst T
    dsimp [h] at hval
    linarith
  obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr hne
  have heT := (mem_sdiff.mp he).1
  have heP := (mem_sdiff.mp he).2
  have hlarge : h < ∑ j ∈ insert e P,w j := by
    by_contra! hc
    have hi : insert e P ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (insert_subset heT hPT),hc⟩
    simpa [heP] using hmax _ hi
  let Q := ({e} : Finset (Fin m))
  let R := T \ insert e P
  have hdis : Disjoint (insert e P) R := by rw [disjoint_left]; simp [R]; tauto
  have hcov : insert e P ∪ R = T := union_sdiff_of_subset (insert_subset heT hPT)
  have hsum := sum_union (f:=w) hdis
  rw [hcov] at hsum
  have hQR : P ∪ Q = insert e P := by ext; simp [Q]
  refine ⟨P,Q,R,by simp [Q,heP],hdis.mono_left (subset_insert _ _),
    hdis.mono_left (by simp [Q]),by rw [hQR,hcov],?_⟩
  intro X hX
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hX
  rcases hX with rfl|rfl|rfl
  · exact hval
  · simp [Q]; linarith [hsmall e heT]
  · dsimp [h] at hlarge
    linarith

private lemma split_ready {m : ℕ} (S T : Finset (Fin m)) (v : Finset (Fin m) → ℝ)
    (a : ℝ) (ha : 0<a) (hs : SmallItems univ v a) (hTS : T ⊆ S) (w : Fin m → ℝ)
    (hw : ∀ e,0≤w e) (hval : ∀ U, U ⊆ S → v U = ∑ e ∈ U,w e) :
    ∃ Bs, IsA3Split v a T Bs := by
  classical
  by_cases h2 : 2*a ≤ v T
  · obtain ⟨P,Q,R,hPQ,hPR,hQR,hcov,hpart⟩ := three_parts T w a hw ha (fun e he => by
      have hh := hval {e} (singleton_subset_iff.mpr (hTS he))
      simpa [hh] using hs e (mem_univ _)) (by simpa [hval T hTS] using h2)
    have hPT : P⊆T := hcov ▸ (subset_union_left.trans subset_union_left)
    have hQT : Q⊆T := hcov ▸ (subset_union_right.trans subset_union_left)
    have hRT : R⊆T := hcov ▸ subset_union_right
    have hd (X : Finset (Fin m)) (hX : X⊆T) (hm : X ∈ [P,Q,R]) : a ≤ v (T\X) := by
      have hh := sum_sdiff (f:=w) hX
      rw [hval _ (sdiff_subset.trans hTS)]
      rw [hval _ hTS] at h2
      linarith [hpart X hm]
    by_cases h3 : 3*a ≤ v T
    · have hsum : v T = v P + v Q + v R := by
        rw [hval _ hTS,hval _ (hPT.trans hTS),hval _ (hQT.trans hTS),hval _ (hRT.trans hTS),← hcov,
          sum_union (Finset.disjoint_union_left.mpr ⟨hPR,hQR⟩),sum_union hPQ]
      obtain ⟨X,hX,hXT,hv⟩ : ∃ X ∈ [P,Q,R], X ⊆ T ∧ a ≤ v X := by
        by_cases hp : a≤v P
        · exact ⟨P,by simp,hPT,hp⟩
        by_cases hq : a≤v Q
        · exact ⟨Q,by simp,hQT,hq⟩
        exact ⟨R,by simp,hRT,by linarith⟩
      refine ⟨[X,T\X],fun _ h => by linarith,fun _ => ⟨rfl,?_,?_⟩⟩
      · intro B hB
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hB
        rcases hB with rfl|rfl
        · exact ⟨hXT,hv⟩
        · exact ⟨sdiff_subset,hd _ hXT hX⟩
      · simp [Finset.disjoint_left]; tauto
    · refine ⟨[T\P,T\Q,T\R],fun _ _ => ⟨rfl,?_,?_⟩,fun h => (h3 h).elim⟩
      · intro B hB
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hB
        rcases hB with rfl|rfl|rfl
        · exact ⟨sdiff_subset,hd _ hPT (by simp)⟩
        · exact ⟨sdiff_subset,hd _ hQT (by simp)⟩
        · exact ⟨sdiff_subset,hd _ hRT (by simp)⟩
      · intro e
        have hmem : e∈T ↔ e∈P ∨ e∈Q ∨ e∈R := by rw [← hcov]; simp [or_assoc]
        by_cases h : e∈T <;> by_cases hp : e∈P <;> by_cases hq : e∈Q <;>
          by_cases hr : e∈R <;> simp_all
  · exact ⟨[],fun h _ => (h2 h).elim,fun h => (h2 (by linarith)).elim⟩

private noncomputable def valAt {m : ℕ} (p : Fin m → ℝ) (B : Finset (Fin m)) (e : Fin m) :=
  if e ∈ B then p e else 0
private noncomputable def price {m : ℕ} (p : Fin m → ℝ) (B : Finset (Fin m)) := ∑ e, valAt p B e
private noncomputable def countWeight (a x : ℝ) : ℝ :=
  if x < a then 0 else if x < 2*a then 1 else if x < 3*a then 3/2 else 2

private lemma pack_two {m : ℕ} {p : Fin m → ℝ} (hp : ∀ e, 0≤p e) {B C T : Finset (Fin m)}
    (hB : B⊆T) (hC : C⊆T) (hd : Disjoint B C) : price p B + price p C ≤ price p T := by
  unfold price
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro e _
  have h : e∈B → e∉C := fun he => disjoint_left.mp hd he
  by_cases hb : e ∈ B <;> by_cases hc : e ∈ C <;> by_cases ht : e ∈ T <;>
    simp_all [valAt] <;> grind

private lemma pack_three {m : ℕ} {p : Fin m → ℝ} (hp : ∀ e, 0≤p e) {B C D T : Finset (Fin m)}
    (hB : B⊆T) (hC : C⊆T) (hD : D⊆T)
    (hd : ∀ e, ([B,C,D].filter (fun X => decide (e∈X))).length ≤ 2) :
    price p B + price p C + price p D ≤ 2*price p T := by
  unfold price
  rw [← sum_add_distrib,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro e _
  specialize hd e
  by_cases hb : e ∈ B <;> by_cases hc : e ∈ C <;> by_cases hh : e ∈ D <;> by_cases ht : e ∈ T <;>
    simp_all [valAt] <;> first | linarith [hp e] | grind

private lemma local_cost {m : ℕ} {p : Fin m → ℝ} (hp : ∀ e,0≤p e) {S T : Finset (Fin m)}
    {v : Finset (Fin m) → ℝ} {a d : ℝ} (ha : 0<a) (hTS : T ⊆ S) (Bs : List (Finset (Fin m)))
    (hsp : IsA3Split v a T Bs)
    (hmid : a ≤ v T → v T < 2*a → d ≤ price p T)
    (hhi : 2*a ≤ v T → ∀ B ∈ Bs, a ≤ v B → d ≤ price p B) :
    countWeight a (v T) * d ≤ price p T := by
  unfold countWeight
  split
  next => simp only [zero_mul]; exact sum_nonneg fun e _ => by unfold valAt; split <;> first | exact hp e | exact le_rfl
  next h1 =>
    split
    next h2 => simpa using hmid (le_of_not_gt h1) h2
    next h2 =>
      have h2' := le_of_not_gt h2
      split
      next h3 =>
        obtain ⟨hn,hm,hd⟩ := hsp.1 h2' h3
        match Bs with
        | [B,C,D] =>
          have hb := hm B (by simp)
          have hc := hm C (by simp)
          have hh := hm D (by simp)
          linarith [pack_three hp hb.1 hc.1 hh.1 hd, hhi h2' B (by simp) hb.2,
            hhi h2' C (by simp) hc.2,hhi h2' D (by simp) hh.2]
        | [] | [_] | [_,_] | _::_::_::_::_ => simp at hn
      next h3 =>
        obtain ⟨hn,hm,hd⟩ := hsp.2 (le_of_not_gt h3)
        match Bs with
        | [B,C] =>
          have hb := hm B (by simp)
          have hc := hm C (by simp)
          have hdis : Disjoint B C := (List.pairwise_cons.mp hd).1 C (by simp)
          linarith [pack_two hp hb.1 hc.1 hdis,hhi h2' B (by simp) hb.2,hhi h2' C (by simp) hc.2]
        | [] | [_] | _::_::_::_ => simp at hn

private lemma price_id {m : ℕ} (v : Finset (Fin m) → ℝ) (w : Finset (Fin m) → ℝ)
    (W : Finset (Fin m) → Fin m → ℝ) (hw : ∀ S, 0≤w S)
    (hv : ∀ S, 0<w S → ∀ T⊆S, v T = ∑ e ∈ T,W S e)
    (M A : Finset (Fin m)) :
    price (fun e => ∑ S, w S * valAt (W S) (S∩M) e) A =
      ∑ S, w S * v (S ∩ (M ∩ A)) := by
  classical
  unfold price valAt
  calc
    _ = ∑ e, ∑ S, if e∈S ∩ (M ∩ A) then w S * W S e else 0 := by
      apply sum_congr rfl
      intro e _
      by_cases he : e∈A <;> simp [he,Finset.mem_inter, mul_ite]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro S _
      rcases (hw S).eq_or_lt with h|h
      · simp [← h]
      · rw [hv _ h _ inter_subset_left,mul_sum,← sum_filter]
        congr 1
        ext e; simp

private lemma packing {m : ℕ} (p : Fin m → ℝ) (hp : ∀ e,0≤p e) (lam : Finset (Fin m) → ℝ)
    (r : ℝ) (hl : ∀ e, ∑ S ∈ univ.filter (fun S : Finset (Fin m) => e ∈ S), lam S ≤ r) :
    ∑ S, lam S * price p S ≤ r * price p univ := by
  unfold price valAt
  simp only [mem_univ,if_true,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  apply sum_le_sum
  intro e _
  have hh := mul_le_mul_of_nonneg_right (hl e) (hp e)
  simpa [sum_mul,sum_filter] using hh

private lemma affine (a x : ℝ) (ha : 0<a) (ha' : a≤1/3) (hx : x≤1) :
    (a≤3/11 → 2*(x-a) ≤ (1-a)*countWeight a x) ∧
    (3/11≤a → x-12*a+3 ≤ 2*(1-3*a)*countWeight a x) ∧
    (3/11≤a → 3*(x-a) ≤ 4*a*countWeight a x) := by
  unfold countWeight
  split_ifs <;> refine ⟨fun _ => ?_, fun _ => ?_,fun _ => ?_⟩ <;> linarith

private lemma weighted_affine {ι : Type*} [Fintype ι] (w x y : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i,w i = 1) (A B C : ℝ) (h : ∀ i, 0 < w i → A*x i+B ≤ C*y i) :
    A*(∑ i,w i*x i)+B ≤ C*(∑ i,w i*y i) := by
  have lh : ∑ i,w i*(A*x i+B) = A*(∑ i,w i*x i) + B := by
    simp only [mul_add,sum_add_distrib]
    rw [← sum_mul,hw1,one_mul,mul_sum]
    congr 1; apply sum_congr rfl; intros; ring
  have rh : ∑ i,w i*(C*y i) = C*(∑ i,w i*y i) := by
    rw [mul_sum]; apply sum_congr rfl; intros; ring
  rw [← lh,← rh]
  apply sum_le_sum
  intro i _
  rcases (hw i).eq_or_lt with he|hp
  · simp [← he]
  · exact mul_le_mul_of_nonneg_left (h i hp) hp.le

private lemma convert_loss {d Z b n A L : ℝ} (hd : 0≤d) (hn : 0<n) (hA : 0<A)
    (hL : 0<L) (h : Z*d ≤ 1/n*b) (hl : L ≤ A*Z) :
    (1-A/(L*n))*b ≤ b-d := by
  have hh := mul_le_mul_of_nonneg_right hl hd
  have h' := mul_le_mul_of_nonneg_left h hA.le
  have h'' : L*d ≤ A*(1/n*b) := by linarith only [hh,h', show (A*Z)*d = A*(Z*d) by ring]
  have hs := mul_le_mul_of_nonneg_right h'' hn.le
  have he : A*(1/n*b)*n = A*b := by field_simp
  rw [he] at hs
  have hbound : d ≤ A*b/(L*n) := (le_div_iff₀ (mul_pos hL hn)).mpr (by nlinarith)
  convert (sub_le_sub_left hbound b) using 1 <;> ring

theorem solution {n m : ℕ} (hn : 1 ≤ n) (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1 / 3)
    (v : Finset (Fin m) → ℝ) (hv : DSICHardRev.IsXOS v) (lam : Finset (Fin m) → ℝ)
    (hlam : IsNormalAPSPartition Finset.univ v (1 / (n : ℝ)) lam)
    (hsmall : SmallItems Finset.univ v α)
    (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n) (Ms : ℕ → Finset (Fin m))
    (hrun : IsAlg2Run v lam α i Ms) (β : ℝ) (hβα : α < β)
    (hβ : β ≤ alg2Beta v lam (Ms (i - 1))) :
    (α ≤ 3 / 11 →
      (1 - (1 - α) / (2 * (β - α) * n)) * alg2Beta v lam (Ms (i - 1)) ≤
        alg2Beta v lam (Ms i)) ∧
    (3 / 11 ≤ α → α < 1 / 3 → 3 * α ≤ β →
      (1 - 2 * (1 - 3 * α) / ((β - 12 * α + 3) * n)) * alg2Beta v lam (Ms (i - 1)) ≤
        alg2Beta v lam (Ms i)) ∧
    (3 / 11 ≤ α → β < 3 * α →
      (1 - 4 * α / (3 * (β - α) * n)) * alg2Beta v lam (Ms (i - 1)) ≤
        alg2Beta v lam (Ms i)) := by
  classical
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
  simp only [Nat.add_one_sub_one] at *
  obtain ⟨split,hsp,B,hBc,hBv,hbest,hMs⟩ := hrun.2 k (by omega)
  let M := Ms k
  have hw := hlam.1.1.1
  have hw1 := hlam.1.1.2.2.1
  choose W hW hval using fun S (h : 0<lam S) => (hlam.2.2.1 S h).2
  let ws := fun S => if h : 0<lam S then W S h else fun _ => 0
  have hws (S e) : 0 ≤ ws S e := by dsimp [ws]; split <;> simp_all
  have hvs (S) (h : 0<lam S) : ∀ T⊆S, v T = ∑ e ∈ T,ws S e := by simpa [ws,h] using hval S h
  let p := fun e => ∑ S,lam S*valAt (ws S) (S∩M) e
  have hp (e) : 0 ≤ p e := sum_nonneg fun S _ => mul_nonneg (hw S)
    (by unfold valAt; split <;> first | exact hws _ _ | exact le_rfl)
  let x := fun S => v (S∩M)
  let b := alg2Beta v lam M
  let d := price p B
  let Z := ∑ S,lam S * countWeight α (x S)
  have hd : 0 ≤ d := sum_nonneg fun e _ => by unfold valAt; split <;> first | exact hp e | exact le_rfl
  have htot : price p univ = b := by simpa [b,alg2Beta,p] using price_id v lam ws hw hvs M univ
  have hres (A : Finset (Fin m)) : alg2Beta v lam (M\A) = b-price p A := by
    have h1 := price_id v lam ws hw hvs M (univ\A)
    have h2 : M ∩ (univ\A) = M\A := by ext; simp
    rw [h2] at h1
    change price p (univ\A) = alg2Beta v lam (M\A) at h1
    rw [← h1,← htot]
    unfold price
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro e _
    by_cases h : e∈A <;> simp [valAt,h]
  have cheap (A : Finset (Fin m)) (hA : IsA3Candidate v α lam (fun S => S∩M) split A)
      (hvA : α≤v A) : d ≤ price p A := by
    have hh := hbest A hA hvA
    change alg2Beta v lam (M\A) ≤ alg2Beta v lam (M\B) at hh
    rw [hres,hres] at hh
    dsimp [d]; linarith
  have hlocal (S) (hs : 0<lam S) : countWeight α (x S)*d ≤ price p S := by
    apply le_trans (local_cost hp hα0 (inter_subset_left : S∩M ⊆ S) (split S)
      (hsp _ hs (split_ready S (S∩M) v α hα0 hsmall inter_subset_left _ (hws S) (hvs S hs))) ?_ ?_)
    · apply sum_le_sum
      intro e _
      by_cases he : e∈S <;> by_cases he' : e∈M <;> simp_all [valAt]
    · exact fun h1 h2 => cheap _ ⟨S,hs,Or.inl ⟨h1,h2,rfl⟩⟩ h1
    · exact fun h2 B hm hv => cheap _ ⟨S,hs,Or.inr ⟨h2,hm⟩⟩ hv
  have hz : Z*d ≤ 1/(n:ℝ)*b := by
    rw [← htot]
    apply le_trans _ (packing p hp lam _ (fun e => hlam.1.1.2.2.2 e (mem_univ e)))
    dsimp only [Z]
    rw [sum_mul]
    apply sum_le_sum
    intro S _
    rcases (hw S).eq_or_lt with h|h
    · simp [← h]
    · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hlocal S h) h.le
  have h1 (S) (hs : 0<lam S) : x S ≤ 1 := by
    have hh := hvs S hs
    rw [show (1:ℝ)=v S from (hlam.2.2.1 S hs).1.symm,hh _ le_rfl]
    dsimp [x]; rw [hh _ inter_subset_left]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_left (fun e _ _ => hws _ _)
  have hnext : alg2Beta v lam (Ms (k+1)) = b-d := by rw [hMs]; exact hres _
  rw [hnext]
  change β ≤ b at hβ
  constructor
  · intro ha
    have h := weighted_affine lam x (fun S => countWeight α (x S)) hw hw1 2 (-2*α) (1-α)
      (fun S hs => by linarith [(affine α _ hα0 hα1 (h1 S hs)).1 ha])
    change 2*b + _ ≤ _*Z at h
    exact convert_loss hd (by exact_mod_cast hn : 0<(n:ℝ)) (by linarith) (by linarith) hz
      (by linarith : 2*(β-α) ≤ (1-α)*Z)
  constructor
  · intro ha ha' hβ'
    have h := weighted_affine lam x (fun S => countWeight α (x S)) hw hw1 1 (3-12*α) (2*(1-3*α))
      (fun S hs => by linarith [(affine α _ hα0 hα1 (h1 S hs)).2.1 ha])
    change 1*b + _ ≤ _*Z at h
    exact convert_loss hd (by exact_mod_cast hn : 0<(n:ℝ)) (by linarith) (by linarith) hz
      (by linarith : β-12*α+3 ≤ 2*(1-3*α)*Z)
  · intro ha _
    have h := weighted_affine lam x (fun S => countWeight α (x S)) hw hw1 3 (-3*α) (4*α)
      (fun S hs => by linarith [(affine α _ hα0 hα1 (h1 S hs)).2.2 ha])
    change 3*b + _ ≤ _*Z at h
    exact convert_loss hd (by exact_mod_cast hn : 0<(n:ℝ)) (by linarith) (by linarith) hz
      (by linarith : 3*(β-α) ≤ 4*α*Z)
