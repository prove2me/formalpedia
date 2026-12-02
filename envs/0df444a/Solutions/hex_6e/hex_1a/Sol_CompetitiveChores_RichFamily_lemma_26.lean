-- Prove2me | solution 1 for CompetitiveChores.RichFamily.lemma_26
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-01T19:30:36.505411+00:00
-- url     : https://prove2.me/submissions/7e2b8f51-63ef-4bd3-b497-19995d368cac

import Definitions.hex_4d.hex_83.Def_CompetitiveChores_RichFamily_Graphs

open Finset CompetitiveChores.RichFamily
variable {n m : ℕ}

-- The support-price argument adapts the independent proof for indivisible rounding.
private theorem priceData (v : Fin n → Fin m → ℝ) (hv : ∀ i j, v i j < 0) (b : Fin n → ℝ)
    (hb : ∀ i, b i < 0) (z : Fin n → Fin m → ℝ) (p : Fin m → ℝ) (hc : IsCompetitiveWith v b z p) :
    ∃ τ : Fin n → ℝ, (∀ i, 0 < τ i) ∧ (∀ i, τ i * utilityProfile v z i = b i) ∧
      ∀ i j, 0 < z i j → τ i * v i j = p j := by
  classical
  let u := utilityProfile v z
  have hu (i) : u i < 0 := by
    have pos : ∃ j, 0 < z i j := by
      by_contra! hn
      have eq (j) := le_antisymm (hn j) (hc.1.1 i j)
      have := (hc.2.2 i).1; simp [bundlePrice,eq] at this; linarith [hb i]
    obtain ⟨j,hj⟩ := pos
    exact sum_neg' (fun k _ => mul_nonpos_of_nonpos_of_nonneg (hv i k).le (hc.1.1 i k))
      ⟨j,mem_univ _,mul_neg_of_neg_of_pos (hv i j) hj⟩
  let τ i := b i / u i
  have upper (i j) : τ i * v i j ≤ p j := by
    let x (k : Fin m) := if j = k then b i / p j else 0
    have hn (k) : 0 ≤ x k := by dsimp [x]; split_ifs; exact (div_pos_of_neg_of_neg (hb i) (hc.2.1 j)).le; rfl
    have price : bundlePrice p x = b i := by simp [bundlePrice,x,mul_ite]; field_simp [(hc.2.1 j).ne]
    have opt := (hc.2.2 i).2 x hn price.le
    change bundleUtility v i x ≤ u i at opt
    simp [bundleUtility,x,mul_ite] at opt
    have h : v i j * b i / p j ≤ u i := by simpa [mul_div_assoc] using opt
    have hh := (div_le_iff_of_neg (hc.2.1 j)).mp h
    have hh' : b i * v i j / u i ≤ p j := (div_le_iff_of_neg (hu i)).mpr (by linarith)
    simpa [τ,div_mul_eq_mul_div] using hh'
  have hτu (i) : τ i * u i = b i := div_mul_cancel₀ _ (hu i).ne
  refine ⟨τ,fun i => div_pos_of_neg_of_neg (hb i) (hu i),hτu,?_⟩; intro i j he
  have gap (k) : 0 ≤ (p k - τ i * v i k) * z i k := mul_nonneg (sub_nonneg.mpr (upper i k)) (hc.1.1 i k)
  have ident : ∑ k, (p k - τ i * v i k) * z i k = bundlePrice p (z i) - b i := by
    simp only [sub_mul,sum_sub_distrib,mul_assoc,← mul_sum,bundlePrice]
    change _ - τ i * u i = _; rw [hτu]
  have zero := le_antisymm (((single_le_sum (fun k _ => gap k) (mem_univ j)).trans_eq ident).trans (sub_nonpos.mpr (hc.2.2 i).1)) (gap j)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right he.ne')).symm

private theorem pathPrice {v : Fin n → Fin m → ℝ} (hv : ∀ a j, v a j < 0)
    {G : Finset (Fin n × Fin m)} {p : Fin m → ℝ} {τ : Fin n → ℝ} (hτ : ∀ a, 0 < τ a)
    (tight : ∀ a j, (a,j) ∈ G → τ a * v a j = p j) (Q : BPath n m) (hq : Q.InGraph G) :
    pathProd v Q = τ (Q.agent (Fin.last Q.L)) / τ (Q.agent 0) := by
  classical
  let f (k : Fin (Q.L+1)) := τ (Q.agent k)
  have step (k : Fin Q.L) :
      |v (Q.agent k.castSucc) (Q.chore k)| / |v (Q.agent k.succ) (Q.chore k)| = f k.succ / f k.castSucc := by
    rw [abs_of_neg (hv _ _),abs_of_neg (hv _ _),neg_div_neg_eq]
    apply (div_eq_div_iff (hv _ _).ne (hτ _).ne').mpr
    dsimp [f]; rw [mul_comm (v _ _)]
    exact (tight _ _ (hq k).1).trans (tight _ _ (hq k).2).symm
  simp only [pathProd,step,prod_div_distrib]
  change (∏ k : Fin Q.L, f k.succ) / (∏ k : Fin Q.L, f k.castSucc) = f (Fin.last _) / f 0
  apply (div_eq_div_iff (prod_ne_zero_iff.mpr fun k _ => (hτ _).ne') (hτ _).ne').mpr
  simpa only [mul_comm] using (Fin.prod_univ_succ f).symm.trans (Fin.prod_univ_castSucc f)

private theorem memOwn (G : Finset (Fin n × Fin m)) (i : Fin n) : i ∈ component G i := by
  classical
  simp only [component,mem_filter,mem_univ,true_and]
  exact ⟨⟨0,fun _ => i,Fin.elim0⟩,fun k => Fin.elim0 k,rfl,rfl⟩

private theorem closeComponent (G : Finset (Fin n × Fin m)) {i a a' : Fin n} {j : Fin m}
    (ha : a ∈ component G i) (hae : (a,j) ∈ G) (he : (a',j) ∈ G) : a' ∈ component G i := by
  classical
  simp only [component,mem_filter,mem_univ,true_and] at ha ⊢
  obtain ⟨Q,hQ,hfirst,hlast⟩ := ha
  let R : BPath n m := ⟨Q.L+1,Fin.lastCases a' Q.agent,Fin.lastCases j Q.chore⟩
  refine ⟨R,?_,?_,?_⟩
  · intro k
    change Fin (Q.L+1) at k
    induction k using Fin.lastCases with
    | last => simpa [R,hlast] using And.intro hae he
    | cast k =>
      change (Fin.lastCases a' Q.agent (Fin.castSucc (Fin.castSucc k)), Fin.lastCases j Q.chore k.castSucc) ∈ G ∧
        (Fin.lastCases a' Q.agent (Fin.castSucc k.succ), Fin.lastCases j Q.chore k.castSucc) ∈ G
      simp only [Fin.lastCases_castSucc]; exact hQ k
  · change Fin.lastCases a' Q.agent (Fin.castSucc 0) = i; rw [Fin.lastCases_castSucc]; exact hfirst
  · simp [R]

private theorem splitAll (G : Finset (Fin n × Fin m)) (j : Fin m) (h : ∃ a, (a,j) ∈ G) :
    ∑ a, equalSplit G a j = 1 := by
  classical
  obtain ⟨a,ha⟩ := h
  have hn : (univ.filter (fun a : Fin n => (a,j) ∈ G)).Nonempty := ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  simp only [equalSplit,← sum_filter,sum_const,nsmul_eq_mul]
  field_simp [(Nat.cast_ne_zero.mpr (card_pos.mpr hn).ne' : ((univ.filter (fun a : Fin n => (a,j) ∈ G)).card : ℝ) ≠ 0)]

theorem solution (v : Fin n → Fin m → ℝ) (hv : ∀ i j, v i j < 0) (b : Fin n → ℝ)
    (hb : ∀ i, b i < 0) (G : Finset (Fin n × Fin m))
    (hG : (∀ i, ∃ j, (i, j) ∈ G) ∧ ∀ j, ∃ i, (i, j) ∈ G)
    (z : Fin n → Fin m → ℝ) (hz : IsCompetitive v b z) (hzG : consumptionGraph z = G)
    (i : Fin n) (P : Fin n → BPath n m)
    (hP : ∀ i' ∈ component G i, (P i').InGraph G ∧ (P i').agent 0 = i ∧
      (P i').agent (Fin.last (P i').L) = i') :
    utilityProfile v z i =
      (b i / ∑ i' ∈ component G i, b i') *
        ∑ i' ∈ component G i, pathProd v (P i') * utilityProfile v (equalSplit G) i' := by
  classical
  obtain ⟨p,hc⟩ := hz
  obtain ⟨τ,hτ,hu,htight⟩ := priceData v hv b hb z p hc
  have edge (a j) : (a,j) ∈ G ↔ 0 < z a j := by simp [← hzG,consumptionGraph]
  have tight (a j) (he : (a,j) ∈ G) := htight a j ((edge a j).1 he)
  let S := component G i
  have path (a) (ha : a ∈ S) : pathProd v (P a) = τ a / τ i := by
    obtain ⟨hg,h₀,hL⟩ := hP a ha
    simpa only [h₀,hL] using pathPrice hv hτ tight (P a) hg
  have offZ (a j) (h : (a,j) ∉ G) : z a j = 0 := le_antisymm (le_of_not_gt (mt (edge a j).2 h)) (hc.1.1 a j)
  have offE (a j) (h : (a,j) ∉ G) : equalSplit G a j = 0 := by simp [equalSplit,h]
  have cols (j) : ∑ a ∈ S, equalSplit G a j = ∑ a ∈ S, z a j := by
    by_cases h : ∃ a ∈ S, (a,j) ∈ G
    · obtain ⟨a,ha,haj⟩ := h
      have outside (k) (hk : k ∉ S) : (k,j) ∉ G := fun e => hk (closeComponent G ha haj e)
      calc ∑ k ∈ S, equalSplit G k j = ∑ k, equalSplit G k j :=
              sum_subset (subset_univ _) (fun k _ hk => offE k j (outside k hk))
           _ = 1 := splitAll G j (hG.2 j)
           _ = ∑ k, z k j := (hc.1.2 j).symm
           _ = ∑ k ∈ S, z k j := (sum_subset (subset_univ _) (fun k _ hk => offZ k j (outside k hk))).symm
    · push Not at h
      simp [sum_eq_zero (fun a ha => offE a j (h a ha)),sum_eq_zero (fun a ha => offZ a j (h a ha))]
  have valPrice (x : Fin n → Fin m → ℝ) (off : ∀ a j, (a,j) ∉ G → x a j = 0) (a) :
      τ a * utilityProfile v x a = bundlePrice p (x a) := by
    simp only [utilityProfile,bundleUtility,bundlePrice,mul_sum,← mul_assoc]; apply sum_congr rfl; intro j _
    by_cases he : (a,j) ∈ G
    · rw [tight a j he]
    · simp [off a j he]
  have balance : (∑ a ∈ S, τ a * utilityProfile v (equalSplit G) a) = ∑ a ∈ S, b a := by
    calc _ = ∑ a ∈ S, bundlePrice p (equalSplit G a) := sum_congr rfl fun a _ => valPrice _ offE a
         _ = ∑ a ∈ S, bundlePrice p (z a) := by
             simp only [bundlePrice]; rw [sum_comm, sum_comm (s := S) (f := fun a j => p j * z a j)]
             simp only [← mul_sum,cols]
         _ = _ := sum_congr rfl fun a _ => (valPrice z offZ a).symm.trans (hu a)
  have weighted : (∑ a ∈ S, pathProd v (P a) * utilityProfile v (equalSplit G) a) = (∑ a ∈ S, b a) / τ i := by
    rw [← balance, sum_div]; apply sum_congr rfl; intro a ha; rw [path a ha]; ring
  have nonzero : (∑ a ∈ S, b a) ≠ 0 := (sum_neg' (fun a _ => (hb a).le) ⟨i,memOwn G i,hb i⟩).ne
  change _ = (b i / ∑ a ∈ S, b a) * _
  rw [weighted]; field_simp [nonzero,(hτ i).ne']; linarith [hu i]
