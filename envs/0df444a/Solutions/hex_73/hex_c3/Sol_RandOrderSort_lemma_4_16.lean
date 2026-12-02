-- Prove2me | solution 1 for RandOrderSort.lemma_4_16
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:44:25.241152+00:00
-- url     : https://prove2.me/submissions/8a314dd8-718e-4c27-aa0e-f4c42861910a

import Mathlib
import Definitions.hex_44.hex_6f.Def_RandOrderSort_OnlineCmpAlg
import Definitions.hex_12.hex_92.Def_RandOrderSort_iidUnif

section
namespace RandOrderSort.Dev.L416
open RandOrderSort

/-- rank of coordinate `i` of `Y`: number of strictly smaller coordinates -/
noncomputable def rk {n : ℕ} (Y : Fin n → ℝ) (i : Fin n) : ℕ :=
  by classical exact (Finset.univ.filter (fun j => Y j < Y i)).card

lemma rk_lt {n : ℕ} (Y : Fin n → ℝ) (hY : Function.Injective Y) (i : Fin n) : rk Y i < n := by
  classical
  unfold rk
  have : (Finset.univ.filter (fun j => Y j < Y i)).card < (Finset.univ : Finset (Fin n)).card := by
    apply Finset.card_lt_card
    refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
    have := h (Finset.mem_univ i)
    simp at this
  simpa using this

lemma rk_lt_iff {n : ℕ} (Y : Fin n → ℝ) (hY : Function.Injective Y) (i j : Fin n) :
    rk Y i < rk Y j ↔ Y i < Y j := by
  classical
  unfold rk
  constructor
  · intro h
    by_contra hn
    push_neg at hn
    have hsub : Finset.univ.filter (fun l => Y l < Y j) ⊆ Finset.univ.filter (fun l => Y l < Y i) := by
      intro l hl; simp at hl ⊢; linarith
    have := Finset.card_le_card hsub
    omega
  · intro h
    have hsub : Finset.univ.filter (fun l => Y l < Y i) ⊂ Finset.univ.filter (fun l => Y l < Y j) := by
      refine ⟨?_, fun hh => ?_⟩
      · intro l hl; simp at hl ⊢; linarith
      · have := hh (show i ∈ Finset.univ.filter (fun l => Y l < Y j) by simp [h])
        simp at this
    exact Finset.card_lt_card hsub

lemma rk_inj {n : ℕ} (Y : Fin n → ℝ) (hY : Function.Injective Y) : Function.Injective (rk Y) := by
  intro i j h
  by_contra hne
  rcases lt_or_gt_of_ne (fun e => hne (hY e)) with hl | hl
  · have := (rk_lt_iff Y hY i j).mpr hl; omega
  · have := (rk_lt_iff Y hY j i).mpr hl; omega

/-- rank permutation of an injective vector -/
noncomputable def rkPerm {n : ℕ} (Y : Fin n → ℝ) (hY : Function.Injective Y) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun i => ⟨rk Y i, rk_lt Y hY i⟩) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j h => rk_inj Y hY (by simpa using congrArg Fin.val h), rfl⟩)

lemma rkPerm_val {n : ℕ} (Y : Fin n → ℝ) (hY : Function.Injective Y) (i : Fin n) :
    ((rkPerm Y hY i : Fin n) : ℕ) = rk Y i := rfl

lemma rkPerm_lt_iff {n : ℕ} (Y : Fin n → ℝ) (hY : Function.Injective Y) (i j : Fin n) :
    rkPerm Y hY i < rkPerm Y hY j ↔ Y i < Y j := by
  rw [Fin.lt_def, rkPerm_val, rkPerm_val]; exact rk_lt_iff Y hY i j


lemma cellOf_congr (A : OnlineCmpAlg) {n : ℕ} (x x' : Fin n → ℝ) (π σ π' σ' : Equiv.Perm (Fin n))
    (hlt : ∀ a b, ltOf x π σ a b = ltOf x' π' σ' a b) :
    cellOf A x π σ = cellOf A x' π' σ' := by
  funext t
  unfold cellOf cmpTable
  congr 1
  funext a b
  exact hlt a.1 b.1

lemma crossings_congr (A : OnlineCmpAlg) {n : ℕ} (x x' : Fin n → ℝ) (π σ π' σ' : Equiv.Perm (Fin n))
    (hlt : ∀ a b, ltOf x π σ a b = ltOf x' π' σ' a b) (up : Fin n → Prop) :
    crossings A x π σ up = crossings A x' π' σ' up := by
  have hc := cellOf_congr A x x' π σ π' σ' hlt
  unfold crossings occupant
  rw [hc]

lemma keyLt_one_inj {n : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x) (π : Equiv.Perm (Fin n))
    (s t : Fin n) : keyLt x π 1 s t ↔ x (π s) < x (π t) := by
  unfold keyLt
  constructor
  · rintro (h | ⟨h, h2⟩)
    · exact h
    · exfalso
      have := π.injective (hx h)
      subst this
      simp at h2
  · intro h; exact Or.inl h

lemma keyRank_one {n : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x) (π : Equiv.Perm (Fin n))
    (t : Fin n) : keyRank x π 1 t = rk x (π t) + 1 := by
  classical
  unfold keyRank rk
  congr 1
  have : (Finset.univ.filter (fun s => keyLt x π 1 s t)) =
      (Finset.univ.filter (fun j => x j < x (π t))).map π.symm.toEmbedding := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Equiv.coe_toEmbedding]
    rw [keyLt_one_inj x hx π]
    constructor
    · intro h; exact ⟨π s, h, by simp⟩
    · rintro ⟨j, hj, rfl⟩; simpa using hj
  rw [this, Finset.card_map]

/-- the permutation matching the order pattern of an injective vector `X` inside the order pattern of
the fixed injective `x` -/
noncomputable def matchPerm {n : ℕ} (x X : Fin n → ℝ) (hx : Function.Injective x)
    (hX : Function.Injective X) : Equiv.Perm (Fin n) :=
  (rkPerm X hX).trans (rkPerm x hx).symm

lemma rkPerm_matchPerm {n : ℕ} (x X : Fin n → ℝ) (hx : Function.Injective x)
    (hX : Function.Injective X) (t : Fin n) :
    rkPerm x hx (matchPerm x X hx hX t) = rkPerm X hX t := by
  unfold matchPerm; simp

lemma ltOf_match {n : ℕ} (x X : Fin n → ℝ) (hx : Function.Injective x)
    (hX : Function.Injective X) (a b : ℕ) :
    ltOf x (matchPerm x X hx hX) 1 a b = ltOf X 1 1 a b := by
  unfold ltOf
  by_cases h : a < n ∧ b < n
  · rw [dif_pos h, dif_pos h]
    have h1 := keyLt_one_inj x hx (matchPerm x X hx hX) ⟨a, h.1⟩ ⟨b, h.2⟩
    have h2 := keyLt_one_inj X hX 1 ⟨a, h.1⟩ ⟨b, h.2⟩
    have h3 := rkPerm_lt_iff x hx (matchPerm x X hx hX ⟨a, h.1⟩) (matchPerm x X hx hX ⟨b, h.2⟩)
    have h4 := rkPerm_lt_iff X hX ⟨a, h.1⟩ ⟨b, h.2⟩
    rw [rkPerm_matchPerm, rkPerm_matchPerm] at h3
    have : keyLt x (matchPerm x X hx hX) 1 ⟨a, h.1⟩ ⟨b, h.2⟩ ↔ keyLt X 1 1 ⟨a, h.1⟩ ⟨b, h.2⟩ := by
      rw [h1, h2]; simp only [Equiv.Perm.coe_one, id_eq]; rw [← h3, h4]
    simp [this]
  · rw [dif_neg h, dif_neg h]


lemma up_iff {n : ℕ} (X : Fin n → ℝ) (q : ℝ) (a : ℕ)
    (hc : (Finset.univ.filter (fun j => X j ≤ q)).card = a) (t : Fin n) :
    q < X t ↔ a ≤ rk X t := by
  classical
  unfold rk
  constructor
  · intro h
    rw [← hc]
    apply Finset.card_le_card
    intro j hj; simp at hj ⊢; linarith
  · intro h
    by_contra hn
    push_neg at hn
    have hsub : Finset.univ.filter (fun j => X j < X t) ⊂ Finset.univ.filter (fun j => X j ≤ q) := by
      refine ⟨?_, fun hh => ?_⟩
      · intro j hj; simp at hj ⊢; linarith
      · have := hh (show t ∈ Finset.univ.filter (fun j => X j ≤ q) by simp [hn])
        simp at this
    have := Finset.card_lt_card hsub
    omega

theorem value_eq_rank {n : ℕ} (A : OnlineCmpAlg) (x X : Fin n → ℝ) (hx : Function.Injective x)
    (hX : Function.Injective X) (q : ℝ) (a : ℕ)
    (hc : (Finset.univ.filter (fun j => X j ≤ q)).card = a) :
    valueCrossings A X 1 1 q = rankCrossings A x (matchPerm x X hx hX) 1 a := by
  unfold valueCrossings rankCrossings
  have hlt : ∀ a b, ltOf X 1 1 a b = ltOf x (matchPerm x X hx hX) 1 a b :=
    fun a b => (ltOf_match x X hx hX a b).symm
  rw [crossings_congr A X x 1 1 (matchPerm x X hx hX) 1 hlt]
  congr 1
  funext t
  apply propext
  rw [keyRank_one x hx, up_iff X q a hc]
  have h1 : rk x (matchPerm x X hx hX t) = rk X t := by
    have := rkPerm_matchPerm x X hx hX t
    have := congrArg Fin.val this
    simpa [rkPerm_val] using this
  rw [h1]
  simp

end RandOrderSort.Dev.L416
end

section
namespace RandOrderSort.Dev.L416
open RandOrderSort MeasureTheory

lemma diag_null {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    iidUnif n {X | X i = X j} = 0 := by
  classical
  set ν : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0:ℝ) 1) with hν
  have hνp : IsProbabilityMeasure ν := by
    rw [hν]; constructor; simp
  have hν0 : ∀ c : ℝ, ν {c} = 0 := by
    intro c
    rw [hν]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) bot_le
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => ν) (fun k => k = i)
  have hset : {X : Fin n → ℝ | X i = X j} =
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => ℝ) (fun k => k = i)) ⁻¹'
        {p | p.1 ⟨i, rfl⟩ = p.2 ⟨j, fun h => hij h.symm⟩} := by
    ext X; simp [MeasurableEquiv.piEquivPiSubtypeProd]
  unfold iidUnif
  rw [hset, hmp.measure_preimage]
  · rw [Measure.measure_prod_null]
    · apply Filter.Eventually.of_forall
      intro a
      show (Measure.pi fun k : {k // ¬ k = i} => ν) ((Prod.mk a) ⁻¹' {p | p.1 ⟨i, rfl⟩ = p.2 ⟨j, fun h => hij h.symm⟩}) = 0
      have : (Prod.mk a) ⁻¹' {p : (({k // k = i} → ℝ) × ({k // ¬ k = i} → ℝ)) | p.1 ⟨i, rfl⟩ = p.2 ⟨j, fun h => hij h.symm⟩}
          = (fun r : {k // ¬ k = i} → ℝ => r ⟨j, fun h => hij h.symm⟩) ⁻¹' {a ⟨i, rfl⟩} := by
        ext r; simp [eq_comm]
      rw [this]
      rw [(measurePreserving_eval (fun _ : {k // ¬ k = i} => ν) ⟨j, fun h => hij h.symm⟩).measure_preimage
        (measurableSet_singleton _).nullMeasurableSet]
      exact hν0 _
    · exact measurableSet_eq_fun ((measurable_pi_apply _).comp measurable_fst)
        ((measurable_pi_apply _).comp measurable_snd)
  · exact (measurableSet_eq_fun ((measurable_pi_apply (⟨i, rfl⟩ : {k // k = i})).comp measurable_fst)
        ((measurable_pi_apply (⟨j, fun h => hij h.symm⟩ : {k // ¬ k = i})).comp measurable_snd)).nullMeasurableSet


lemma nu_Iic (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    ((volume : Measure ℝ).restrict (Set.Icc (0:ℝ) 1)) (Set.Iic q) = ENNReal.ofReal q := by
  rw [Measure.restrict_apply measurableSet_Iic]
  have : Set.Iic q ∩ Set.Icc (0:ℝ) 1 = Set.Icc 0 q := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]; constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
  rw [this, Real.volume_Icc]; simp

lemma nu_Ioi (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    ((volume : Measure ℝ).restrict (Set.Icc (0:ℝ) 1)) (Set.Ioi q) = ENNReal.ofReal (1 - q) := by
  rw [Measure.restrict_apply measurableSet_Ioi]
  have : Set.Ioi q ∩ Set.Icc (0:ℝ) 1 = Set.Ioc q 1 := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]; constructor
    · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith, h2⟩
  rw [this, Real.volume_Ioc]

/-- the box where exactly the coordinates in `S` are `≤ q` -/
def box {n : ℕ} (q : ℝ) (S : Finset (Fin n)) : Set (Fin n → ℝ) :=
  Set.pi Set.univ (fun i => if i ∈ S then Set.Iic q else Set.Ioi q)

lemma box_measure {n : ℕ} (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (S : Finset (Fin n)) :
    iidUnif n (box q S) = ENNReal.ofReal (q ^ S.card * (1 - q) ^ (n - S.card)) := by
  classical
  unfold iidUnif box
  rw [Measure.pi_pi]
  have : ∀ i : Fin n, ((volume : Measure ℝ).restrict (Set.Icc (0:ℝ) 1))
      (if i ∈ S then Set.Iic q else Set.Ioi q) =
      if i ∈ S then ENNReal.ofReal q else ENNReal.ofReal (1 - q) := by
    intro i; split_ifs
    · exact nu_Iic q hq0 hq1
    · exact nu_Ioi q hq0 hq1
  simp_rw [this]
  rw [Finset.prod_ite]
  simp only [Finset.prod_const]
  have h1 : (Finset.univ.filter (fun i => i ∈ S)).card = S.card := by
    simp
  have h2 : (Finset.univ.filter (fun i => i ∉ S)).card = n - S.card := by
    rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]; simp
  rw [h1, h2, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hq0.le,
    ENNReal.ofReal_pow (by linarith)]


lemma mem_box {n : ℕ} (q : ℝ) (S : Finset (Fin n)) (X : Fin n → ℝ) :
    X ∈ box q S ↔ Finset.univ.filter (fun j => X j ≤ q) = S := by
  classical
  unfold box
  simp only [Set.mem_pi, Set.mem_univ, true_implies]
  constructor
  · intro h
    ext i
    have := h i
    by_cases hi : i ∈ S
    · simp only [hi, if_true, Set.mem_Iic] at this; simp [hi, this]
    · simp only [hi, if_false, Set.mem_Ioi] at this; simp [hi, not_le.mpr this]
  · intro h i
    have := congrArg (fun T => i ∈ T) h
    by_cases hi : i ∈ S
    · simp only [hi, if_true, Set.mem_Iic]
      simpa [hi] using this
    · simp only [hi, if_false, Set.mem_Ioi]
      simpa [hi] using this

lemma measurableSet_box {n : ℕ} (q : ℝ) (S : Finset (Fin n)) : MeasurableSet (box q S) := by
  classical
  unfold box
  apply MeasurableSet.univ_pi
  intro i; split_ifs
  · exact measurableSet_Iic
  · exact measurableSet_Ioi

lemma cnt_measure {n : ℕ} (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (a : ℕ) :
    iidUnif n {X | (Finset.univ.filter (fun j => X j ≤ q)).card = a} =
      ENNReal.ofReal ((n.choose a : ℝ) * (q ^ a * (1 - q) ^ (n - a))) := by
  classical
  have hset : {X : Fin n → ℝ | (Finset.univ.filter (fun j => X j ≤ q)).card = a} =
      ⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a, box q S := by
    ext X
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      mem_box, exists_prop]
    constructor
    · intro h; exact ⟨_, h, rfl⟩
    · rintro ⟨S, hS, hX⟩; rw [hX]; exact hS
  rw [hset, measure_biUnion_finset]
  · rw [Finset.sum_congr rfl (fun S hS => by
      rw [box_measure q hq0 hq1 S, (Finset.mem_powersetCard.mp hS).2])]
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  · intro S _ T _ hST
    rw [Function.onFun, Set.disjoint_left]
    intro X hS hT
    exact hST (((mem_box q S X).mp hS).symm.trans ((mem_box q T X).mp hT))
  · intro S _; exact measurableSet_box q S

end RandOrderSort.Dev.L416
end

section
namespace RandOrderSort.Dev.L416

noncomputable def fk (n a d k : ℕ) : ℝ := (n.choose k : ℝ) * (a : ℝ) ^ k * (d : ℝ) ^ (n - k)

lemma fk_succ (n a d k : ℕ) (hk : k < n) :
    ((k : ℝ) + 1) * fk n a d (k + 1) =
      (n.choose k : ℝ) * (n - k : ℝ) * (a : ℝ) ^ (k + 1) * (d : ℝ) ^ (n - k - 1) := by
  unfold fk
  have h1 : ((n.choose (k+1) : ℕ) : ℝ) * ((k : ℝ) + 1) = (n.choose k : ℝ) * ((n : ℝ) - k) := by
    have := Nat.choose_succ_right_eq n k
    have h2 : ((n.choose (k+1) * (k+1) : ℕ) : ℝ) = ((n.choose k * (n - k) : ℕ) : ℝ) := by rw [this]
    push_cast [Nat.cast_sub hk.le] at h2
    linarith
  have : n - (k + 1) = n - k - 1 := by omega
  rw [this]
  calc ((k:ℝ) + 1) * ((n.choose (k+1) : ℝ) * (a:ℝ) ^ (k+1) * (d:ℝ) ^ (n - k - 1))
      = (((n.choose (k+1) : ℝ)) * ((k : ℝ) + 1)) * (a:ℝ) ^ (k+1) * (d:ℝ) ^ (n - k - 1) := by ring
    _ = _ := by rw [h1]

lemma fk_self (n a d k : ℕ) (hk : k < n) :
    ((k : ℝ) + 1) * fk n a d k = (n.choose k : ℝ) * ((k:ℝ) + 1) * d * (a : ℝ) ^ k * (d : ℝ) ^ (n - k - 1) := by
  unfold fk
  obtain ⟨e, he⟩ : ∃ e, n - k = e + 1 := ⟨n - k - 1, by omega⟩
  have h3 : n - k - 1 = e := by omega
  rw [h3, he, pow_succ]
  ring

lemma fk_up (n a d k : ℕ) (hn : n = a + d) (hk : k < a) : fk n a d k ≤ fk n a d (k + 1) := by
  have hkn : k < n := by omega
  have hpos : (0:ℝ) < (k:ℝ) + 1 := by positivity
  rw [← mul_le_mul_iff_of_pos_left hpos, fk_succ n a d k hkn, fk_self n a d k hkn]
  have hc : (0:ℝ) ≤ (n.choose k : ℝ) * (a:ℝ) ^ k * (d:ℝ) ^ (n - k - 1) := by positivity
  have key : ((k:ℝ) + 1) * d ≤ ((n:ℝ) - k) * a := by
    have : (k:ℝ) + 1 ≤ a := by exact_mod_cast hk
    have hn' : (n:ℝ) = a + d := by exact_mod_cast hn
    rw [hn']
    nlinarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) k]
  calc (n.choose k : ℝ) * ((k:ℝ) + 1) * d * (a : ℝ) ^ k * (d : ℝ) ^ (n - k - 1)
      = ((n.choose k : ℝ) * (a:ℝ) ^ k * (d:ℝ) ^ (n - k - 1)) * (((k:ℝ) + 1) * d) := by ring
    _ ≤ ((n.choose k : ℝ) * (a:ℝ) ^ k * (d:ℝ) ^ (n - k - 1)) * (((n:ℝ) - k) * a) :=
        mul_le_mul_of_nonneg_left key hc
    _ = _ := by ring

lemma fk_down (n a d k : ℕ) (hn : n = a + d) (hk : a ≤ k) (hkn : k < n) :
    fk n a d (k + 1) ≤ fk n a d k := by
  have hpos : (0:ℝ) < (k:ℝ) + 1 := by positivity
  rw [← mul_le_mul_iff_of_pos_left hpos, fk_succ n a d k hkn, fk_self n a d k hkn]
  have hc : (0:ℝ) ≤ (n.choose k : ℝ) * (a:ℝ) ^ k * (d:ℝ) ^ (n - k - 1) := by positivity
  have key : ((n:ℝ) - k) * a ≤ ((k:ℝ) + 1) * d := by
    have : (a:ℝ) ≤ k := by exact_mod_cast hk
    have hn' : (n:ℝ) = a + d := by exact_mod_cast hn
    rw [hn']
    nlinarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) k]
  calc (n.choose k : ℝ) * ((n:ℝ) - k) * (a : ℝ) ^ (k + 1) * (d : ℝ) ^ (n - k - 1)
      = ((n.choose k : ℝ) * (a:ℝ) ^ k * (d:ℝ) ^ (n - k - 1)) * (((n:ℝ) - k) * a) := by ring
    _ ≤ ((n.choose k : ℝ) * (a:ℝ) ^ k * (d:ℝ) ^ (n - k - 1)) * (((k:ℝ) + 1) * d) :=
        mul_le_mul_of_nonneg_left key hc
    _ = _ := by ring

lemma fk_le_fa (n a d : ℕ) (hn : n = a + d) (k : ℕ) (hk : k ≤ n) : fk n a d k ≤ fk n a d a := by
  have up : ∀ j, j ≤ a → fk n a d (a - j) ≤ fk n a d a := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := fk_up n a d (a - (j+1)) hn (by omega)
      have h2 : a - (j+1) + 1 = a - j := by omega
      rw [h2] at h1
      exact h1.trans (ih (by omega))
  have down : ∀ j, a + j ≤ n → fk n a d (a + j) ≤ fk n a d a := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := fk_down n a d (a + j) hn (by omega) (by omega)
      have h2 : a + j + 1 = a + (j+1) := by omega
      rw [h2] at h1
      exact h1.trans (ih (by omega))
  rcases le_total k a with h | h
  · have := up (a - k) (by omega)
    have h2 : a - (a - k) = k := by omega
    rwa [h2] at this
  · have := down (k - a) (by omega)
    have h2 : a + (k - a) = k := by omega
    rwa [h2] at this

lemma sum_fk (n a d : ℕ) (hn : n = a + d) :
    ∑ k ∈ Finset.range (n + 1), fk n a d k = (n : ℝ) ^ n := by
  have := add_pow (a : ℝ) (d : ℝ) n
  have hn' : ((a:ℝ) + d) = n := by exact_mod_cast hn.symm
  rw [hn'] at this
  rw [this]
  apply Finset.sum_congr rfl
  intro k _
  unfold fk; ring

/-- the binomial mode bound at `q = a/n` -/
lemma mode_bound (n a : ℕ) (hn : 0 < n) (han : a ≤ n) :
    1 / ((n:ℝ) + 1) ≤ (n.choose a : ℝ) * (((a:ℝ) / n) ^ a * (1 - (a:ℝ) / n) ^ (n - a)) := by
  set d := n - a with hd
  have hnd : n = a + d := by omega
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : (n : ℝ) ^ n ≤ ((n:ℝ) + 1) * fk n a d a := by
    rw [← sum_fk n a d hnd]
    calc ∑ k ∈ Finset.range (n + 1), fk n a d k ≤ ∑ k ∈ Finset.range (n + 1), fk n a d a :=
          Finset.sum_le_sum (fun k hk => fk_le_fa n a d hnd k (by simp at hk; omega))
      _ = ((n:ℝ) + 1) * fk n a d a := by simp
  have h2 : (n.choose a : ℝ) * (((a:ℝ) / n) ^ a * (1 - (a:ℝ) / n) ^ (n - a)) = fk n a d a / (n:ℝ) ^ n := by
    unfold fk
    have : (1 - (a:ℝ) / n) = (d:ℝ) / n := by
      have hdd : (d:ℝ) = n - a := by rw [hd]; exact Nat.cast_sub han
      rw [hdd]; field_simp
    rw [this, div_pow, div_pow]
    have : (n:ℝ) ^ n = (n:ℝ) ^ a * (n:ℝ) ^ (n - a) := by rw [← pow_add]; congr 1
    rw [this]
    field_simp
  rw [h2, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

end RandOrderSort.Dev.L416
end

section
namespace RandOrderSort.Dev.L416
open RandOrderSort MeasureTheory

lemma mp_perm {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun X : Fin n → ℝ => X ∘ τ) (iidUnif n) (iidUnif n) := by
  have h := measurePreserving_piCongrLeft
    (fun _ : Fin n => (volume : Measure ℝ).restrict (Set.Icc (0:ℝ) 1)) τ.symm
  have heq : (fun X : Fin n → ℝ => X ∘ τ) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) τ.symm) := by
    funext X b
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
  rw [heq]
  exact h

lemma rk_comp {n : ℕ} (X : Fin n → ℝ) (τ : Equiv.Perm (Fin n)) (t : Fin n) :
    rk (X ∘ τ) t = rk X (τ t) := by
  classical
  unfold rk
  have : Finset.univ.filter (fun j => (X ∘ τ) j < (X ∘ τ) t) =
      (Finset.univ.filter (fun j => X j < X (τ t))).map τ.symm.toEmbedding := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Equiv.coe_toEmbedding,
      Function.comp]
    constructor
    · intro h; exact ⟨τ s, h, by simp⟩
    · rintro ⟨j, hj, rfl⟩; simpa using hj
  rw [this, Finset.card_map]

lemma cnt_comp {n : ℕ} (X : Fin n → ℝ) (τ : Equiv.Perm (Fin n)) (q : ℝ) :
    (Finset.univ.filter (fun j => (X ∘ τ) j ≤ q)).card = (Finset.univ.filter (fun j => X j ≤ q)).card := by
  classical
  have : Finset.univ.filter (fun j => (X ∘ τ) j ≤ q) =
      (Finset.univ.filter (fun j => X j ≤ q)).map τ.symm.toEmbedding := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Equiv.coe_toEmbedding,
      Function.comp]
    constructor
    · intro h; exact ⟨τ s, h, by simp⟩
    · rintro ⟨j, hj, rfl⟩; simpa using hj
  rw [this, Finset.card_map]

end RandOrderSort.Dev.L416
end

section
namespace RandOrderSort.Dev.L416
open RandOrderSort MeasureTheory

lemma measurable_rk {n : ℕ} (t : Fin n) : Measurable (fun X : Fin n → ℝ => rk X t) := by
  classical
  have : (fun X : Fin n → ℝ => rk X t) = fun X => ∑ j : Fin n, if X j < X t then 1 else 0 := by
    funext X; unfold rk; rw [Finset.card_filter]
  rw [this]
  refine Finset.measurable_sum _ (fun j _ => ?_)
  exact Measurable.ite (measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply t))
    measurable_const measurable_const

lemma measurable_cnt {n : ℕ} (q : ℝ) :
    Measurable (fun X : Fin n → ℝ => (Finset.univ.filter (fun j => X j ≤ q)).card) := by
  classical
  have : (fun X : Fin n → ℝ => (Finset.univ.filter (fun j => X j ≤ q)).card) =
      fun X => ∑ j : Fin n, if X j ≤ q then 1 else 0 := by
    funext X; rw [Finset.card_filter]
  rw [this]
  refine Finset.measurable_sum _ (fun j _ => ?_)
  exact Measurable.ite (measurableSet_le (measurable_pi_apply j) measurable_const)
    measurable_const measurable_const

lemma measurableSet_inj (n : ℕ) : MeasurableSet {X : Fin n → ℝ | Function.Injective X} := by
  have : {X : Fin n → ℝ | Function.Injective X} = ⋂ i : Fin n, ⋂ j : Fin n, {X | X i = X j → i = j} := by
    ext X; simp [Function.Injective]
  rw [this]
  refine MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun j => ?_))
  by_cases hij : i = j
  · simp [hij]
  · have : {X : Fin n → ℝ | X i = X j → i = j} = {X | X i = X j}ᶜ := by
      ext X; simp [hij]
    rw [this]
    exact (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl

/-- the set `E_π` -/
def Epi {n : ℕ} (x : Fin n → ℝ) (q : ℝ) (a : ℕ) (π : Equiv.Perm (Fin n)) : Set (Fin n → ℝ) :=
  {X | Function.Injective X ∧ (Finset.univ.filter (fun j => X j ≤ q)).card = a ∧
    ∀ t, rk X t = rk x (π t)}

lemma measurableSet_Epi {n : ℕ} (x : Fin n → ℝ) (q : ℝ) (a : ℕ) (π : Equiv.Perm (Fin n)) :
    MeasurableSet (Epi x q a π) := by
  unfold Epi
  have : {X : Fin n → ℝ | Function.Injective X ∧ (Finset.univ.filter (fun j => X j ≤ q)).card = a ∧
    ∀ t, rk X t = rk x (π t)} = {X | Function.Injective X} ∩
      ({X | (Finset.univ.filter (fun j => X j ≤ q)).card = a} ∩ ⋂ t : Fin n, {X | rk X t = rk x (π t)}) := by
    ext X; simp
  rw [this]
  refine (measurableSet_inj n).inter ((measurable_cnt q (measurableSet_singleton a)).inter ?_)
  exact MeasurableSet.iInter (fun t => measurable_rk t (measurableSet_singleton _))

lemma preimage_Epi {n : ℕ} (x : Fin n → ℝ) (q : ℝ) (a : ℕ) (π τ : Equiv.Perm (Fin n)) :
    (fun X : Fin n → ℝ => X ∘ τ) ⁻¹' Epi x q a π = Epi x q a (π * τ.symm) := by
  ext X
  simp only [Set.mem_preimage, Epi, Set.mem_setOf_eq]
  have hi : Function.Injective (X ∘ τ) ↔ Function.Injective X := by
    constructor
    · intro h i j hij
      have := h (a₁ := τ.symm i) (a₂ := τ.symm j) (by simpa using hij)
      simpa using this
    · intro h; exact h.comp τ.injective
  rw [hi, cnt_comp]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun t => ?_⟩
    have := h3 (τ.symm t)
    rw [rk_comp] at this
    simpa using this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun t => ?_⟩
    rw [rk_comp]
    have := h3 (τ t)
    simpa using this

end RandOrderSort.Dev.L416
end

section
namespace RandOrderSort.Dev.L416
open RandOrderSort MeasureTheory

noncomputable def sig {n : ℕ} (q : ℝ) (X : Fin n → ℝ) : (Fin n → Fin n → Bool) × (Fin n → Bool) :=
  by classical exact ((fun i j => decide (keyLt X 1 1 i j)), (fun i => decide (q < X i)))

lemma measurable_sig {n : ℕ} (q : ℝ) : Measurable (sig (n := n) q) := by
  classical
  unfold sig
  refine Measurable.prodMk ?_ ?_
  · refine measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun j => ?_))
    refine measurable_to_bool ?_
    have : (fun X : Fin n → ℝ => decide (keyLt X 1 1 i j)) ⁻¹' {true} = {X | keyLt X 1 1 i j} := by
      ext X; simp
    rw [this]
    unfold keyLt
    by_cases hij : i < j
    · have : {X : Fin n → ℝ | X ((1 : Equiv.Perm (Fin n)) i) < X ((1 : Equiv.Perm (Fin n)) j) ∨
          (X ((1 : Equiv.Perm (Fin n)) i) = X ((1 : Equiv.Perm (Fin n)) j) ∧
            (1 : Equiv.Perm (Fin n)) i < (1 : Equiv.Perm (Fin n)) j)} = {X | X i ≤ X j} := by
        ext X; simp [hij, le_iff_lt_or_eq]
      rw [this]
      exact measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)
    · have : {X : Fin n → ℝ | X ((1 : Equiv.Perm (Fin n)) i) < X ((1 : Equiv.Perm (Fin n)) j) ∨
          (X ((1 : Equiv.Perm (Fin n)) i) = X ((1 : Equiv.Perm (Fin n)) j) ∧
            (1 : Equiv.Perm (Fin n)) i < (1 : Equiv.Perm (Fin n)) j)} = {X | X i < X j} := by
        ext X; simp [hij]
      rw [this]
      exact measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  · refine measurable_pi_lambda _ (fun i => measurable_to_bool ?_)
    have : (fun X : Fin n → ℝ => decide (q < X i)) ⁻¹' {true} = {X | q < X i} := by
      ext X; simp
    rw [this]
    exact measurableSet_lt measurable_const (measurable_pi_apply i)

lemma V_congr (A : OnlineCmpAlg) {n : ℕ} (q : ℝ) (X X' : Fin n → ℝ) (h : sig q X = sig q X') :
    valueCrossings A X 1 1 q = valueCrossings A X' 1 1 q := by
  classical
  unfold sig at h
  have h1 : ∀ i j, keyLt X 1 1 i j ↔ keyLt X' 1 1 i j := by
    intro i j
    have := congrFun (congrFun (congrArg Prod.fst h) i) j
    simpa using this
  have h2 : ∀ i, q < X i ↔ q < X' i := by
    intro i
    have := congrFun (congrArg Prod.snd h) i
    simpa using this
  unfold valueCrossings
  rw [crossings_congr A X X' 1 1 1 1 (fun a b => ?_)]
  · congr 1
    funext t
    exact propext (h2 _)
  · unfold ltOf
    by_cases hab : a < n ∧ b < n
    · rw [dif_pos hab, dif_pos hab]
      simp [h1]
    · rw [dif_neg hab, dif_neg hab]

lemma measurable_V (A : OnlineCmpAlg) {n : ℕ} (q : ℝ) :
    Measurable (fun X : Fin n → ℝ => valueCrossings A X 1 1 q) := by
  classical
  refine measurable_to_countable' (fun v => ?_)
  have : (fun X : Fin n → ℝ => valueCrossings A X 1 1 q) ⁻¹' {v} =
      (sig q) ⁻¹' ((sig q) '' ((fun X : Fin n → ℝ => valueCrossings A X 1 1 q) ⁻¹' {v})) := by
    ext X
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image]
    constructor
    · intro h; exact ⟨X, h, rfl⟩
    · rintro ⟨Y, hY, hXY⟩
      rw [← hY]; exact V_congr A q X Y hXY.symm
  rw [this]
  exact (measurable_sig q) (MeasurableSet.of_discrete)

end RandOrderSort.Dev.L416
end

section
namespace RandOrderSort.Dev.L416
open RandOrderSort MeasureTheory

lemma Epi_disjoint {n : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x) (q : ℝ) (a : ℕ) :
    Pairwise (Function.onFun Disjoint (Epi x q a)) := by
  intro π π' hne
  rw [Function.onFun, Set.disjoint_left]
  intro X h1 h2
  apply hne
  ext t
  have := (h1.2.2 t).symm.trans (h2.2.2 t)
  have := rk_inj x hx this
  rw [this]

lemma Epi_measure_eq {n : ℕ} (x : Fin n → ℝ) (q : ℝ) (a : ℕ) (π : Equiv.Perm (Fin n)) :
    iidUnif n (Epi x q a π) = iidUnif n (Epi x q a 1) := by
  have h := (mp_perm π).measure_preimage (measurableSet_Epi x q a π).nullMeasurableSet
  rw [preimage_Epi, show π * π.symm = 1 from by ext; simp] at h
  exact h.symm

lemma Epi_union {n : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x) (q : ℝ) (a : ℕ) :
    (⋃ π, Epi x q a π) = {X | Function.Injective X ∧ (Finset.univ.filter (fun j => X j ≤ q)).card = a} := by
  ext X
  simp only [Set.mem_iUnion, Set.mem_setOf_eq]
  constructor
  · rintro ⟨π, h1, h2, _⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨matchPerm x X hx h1, h1, h2, fun t => ?_⟩
    have := congrArg Fin.val (rkPerm_matchPerm x X hx h1 t)
    simpa [rkPerm_val] using this.symm

lemma Epi_value {n : ℕ} (A : OnlineCmpAlg) (x : Fin n → ℝ) (hx : Function.Injective x) (q : ℝ) (a : ℕ)
    (π : Equiv.Perm (Fin n)) (X : Fin n → ℝ) (hX : X ∈ Epi x q a π) :
    valueCrossings A X 1 1 q = rankCrossings A x π 1 a := by
  rw [value_eq_rank A x X hx hX.1 q a hX.2.1]
  have hm : matchPerm x X hx hX.1 = π := by
    ext t
    have h1 := rkPerm_matchPerm x X hx hX.1 t
    have h2 : rkPerm x hx (π t) = rkPerm X hX.1 t := by
      apply Fin.ext; simp only [rkPerm_val]; exact (hX.2.2 t).symm
    exact congrArg Fin.val ((rkPerm x hx).injective (h1.trans h2.symm))
  rw [hm]

lemma nonInj_null {n : ℕ} : iidUnif n {X | ¬ Function.Injective X} = 0 := by
  have : {X : Fin n → ℝ | ¬ Function.Injective X} ⊆ ⋃ i : Fin n, ⋃ j ∈ ({i}ᶜ : Finset (Fin n)), {X | X i = X j} := by
    intro X hX
    simp only [Function.Injective, not_forall] at hX
    obtain ⟨i, j, hij, hne⟩ := hX
    simp only [Set.mem_iUnion]
    exact ⟨i, j, by simpa [eq_comm] using hne, hij⟩
  refine measure_mono_null this ?_
  refine (measure_iUnion_null (fun i => ?_))
  refine (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr (fun j hj => ?_)
  exact diag_null i j (by simpa [eq_comm] using hj)

end RandOrderSort.Dev.L416
end

section
namespace RandOrderSort.Dev.L416
open RandOrderSort MeasureTheory

lemma V_le {n : ℕ} (A : OnlineCmpAlg) (X : Fin n → ℝ) (q : ℝ) : valueCrossings A X 1 1 q ≤ n := by
  unfold valueCrossings crossings
  refine (Finset.card_filter_le _ _).trans ?_
  simp only [Finset.card_range]
  omega

lemma F_integrable {n : ℕ} (A : OnlineCmpAlg) (θ q : ℝ) :
    Integrable (fun X : Fin n → ℝ => Real.exp (θ * valueCrossings A X 1 1 q)) (iidUnif n) := by
  have hm : Measurable (fun X : Fin n → ℝ => Real.exp (θ * valueCrossings A X 1 1 q)) :=
    Real.measurable_exp.comp (measurable_const.mul (measurable_from_nat.comp (measurable_V A q)))
  refine Integrable.of_bound hm.aestronglyMeasurable (Real.exp (|θ| * n)) (Filter.Eventually.of_forall (fun X => ?_))
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  have h1 : (valueCrossings A X 1 1 q : ℝ) ≤ n := by exact_mod_cast V_le A X q
  calc θ * valueCrossings A X 1 1 q ≤ |θ| * valueCrossings A X 1 1 q :=
        mul_le_mul_of_nonneg_right (le_abs_self θ) (Nat.cast_nonneg _)
    _ ≤ |θ| * n := mul_le_mul_of_nonneg_left h1 (abs_nonneg θ)

lemma part_I {n : ℕ} (A : OnlineCmpAlg) (θ : ℝ) (x : Fin n → ℝ) (hx : Function.Injective x) (q : ℝ) (a : ℕ) :
    (iidUnif n (Epi x q a 1)).toReal * ∑ π : Equiv.Perm (Fin n), Real.exp (θ * rankCrossings A x π 1 a) ≤
      ∫ X, Real.exp (θ * valueCrossings A X 1 1 q) ∂(iidUnif n) := by
  set F : (Fin n → ℝ) → ℝ := fun X => Real.exp (θ * valueCrossings A X 1 1 q) with hF
  have hInt : Integrable F (iidUnif n) := F_integrable A θ q
  have h1 : ∫ X in ⋃ π, Epi x q a π, F X ∂(iidUnif n) = ∑ π, ∫ X in Epi x q a π, F X ∂(iidUnif n) :=
    integral_iUnion_fintype (fun π => measurableSet_Epi x q a π) (Epi_disjoint x hx q a)
      (fun π => hInt.integrableOn)
  have h2 : ∀ π, ∫ X in Epi x q a π, F X ∂(iidUnif n) =
      (iidUnif n (Epi x q a 1)).toReal * Real.exp (θ * rankCrossings A x π 1 a) := by
    intro π
    rw [setIntegral_congr_fun (measurableSet_Epi x q a π) (g := fun _ => Real.exp (θ * rankCrossings A x π 1 a))
      (fun X hX => by simp only [hF]; rw [Epi_value A x hx q a π X hX])]
    rw [setIntegral_const, Measure.real, Epi_measure_eq x q a π, smul_eq_mul]
  have h3 : ∫ X in ⋃ π, Epi x q a π, F X ∂(iidUnif n) ≤ ∫ X, F X ∂(iidUnif n) :=
    setIntegral_le_integral hInt (Filter.Eventually.of_forall (fun X => (Real.exp_pos _).le))
  rw [h1] at h3
  simp_rw [h2, ← Finset.mul_sum] at h3
  exact h3

end RandOrderSort.Dev.L416
end

section
namespace RandOrderSort.Dev.L416
open RandOrderSort MeasureTheory

lemma part_II {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (hx : Function.Injective x) (a : ℕ) (h1 : 1 ≤ a) (h2 : a < n) :
    1 / ((n:ℝ) + 1) ≤ (n.factorial : ℝ) * (iidUnif n (Epi x ((a:ℝ) / n) a 1)).toReal := by
  set q : ℝ := (a:ℝ) / n with hq
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  have hq0 : 0 < q := by rw [hq]; positivity
  have hq1 : q < 1 := by
    rw [hq, div_lt_one hnpos]; exact_mod_cast h2
  have hUnion : iidUnif n (⋃ π, Epi x q a π) = ∑ π : Equiv.Perm (Fin n), iidUnif n (Epi x q a π) := by
    rw [measure_iUnion (Epi_disjoint x hx q a) (fun π => measurableSet_Epi x q a π)]
    exact tsum_fintype _
  have hall : ∑ π : Equiv.Perm (Fin n), iidUnif n (Epi x q a π) =
      (n.factorial : ENNReal) * iidUnif n (Epi x q a 1) := by
    rw [Finset.sum_congr rfl (fun π _ => Epi_measure_eq x q a π)]
    simp [Finset.sum_const, Fintype.card_perm, Fintype.card_fin]
  have hcnt : iidUnif n {X | (Finset.univ.filter (fun j => X j ≤ q)).card = a} ≤
      iidUnif n (⋃ π, Epi x q a π) := by
    rw [Epi_union x hx]
    calc iidUnif n {X | (Finset.univ.filter (fun j => X j ≤ q)).card = a}
        ≤ iidUnif n ({X | Function.Injective X ∧ (Finset.univ.filter (fun j => X j ≤ q)).card = a} ∪
            {X | ¬ Function.Injective X}) := by
          apply measure_mono
          intro X hX
          by_cases hi : Function.Injective X
          · exact Or.inl ⟨hi, hX⟩
          · exact Or.inr hi
      _ ≤ _ + _ := measure_union_le _ _
      _ = _ := by rw [nonInj_null, add_zero]
  rw [cnt_measure q hq0 hq1 a, hUnion, hall] at hcnt
  have hmode := mode_bound n a hn h2.le
  have hfin : iidUnif n (Epi x q a 1) ≠ ⊤ := measure_ne_top _ _
  have := (ENNReal.ofReal_le_ofReal hmode).trans hcnt
  rw [ENNReal.ofReal_le_iff_le_toReal (by simp [ENNReal.mul_eq_top, hfin])] at this
  rw [ENNReal.toReal_mul] at this
  simpa using this

end RandOrderSort.Dev.L416
end

section
open MeasureTheory

namespace RandOrderSort
open RandOrderSort.Dev.L416

theorem chk_lemma_4_16 : ∀ (A : OnlineCmpAlg) (θ A₀ γ₀ : ℝ) (n : ℕ),
    (∀ q : ℝ, 0 < q → q < 1 →
      ∫ X, Real.exp (θ * valueCrossings A X 1 1 q) ∂(iidUnif n) ≤ A₀ * (n : ℝ) ^ γ₀) →
    ∀ x : Fin n → ℝ, Function.Injective x → ∀ a : ℕ, 1 ≤ a → a < n →
      uniformExp (fun π : Equiv.Perm (Fin n) => Real.exp (θ * rankCrossings A x π 1 a)) ≤
        2 * A₀ * (n : ℝ) ^ (γ₀ + 1) := by
  intro A θ A₀ γ₀ n hyp x hx a ha1 han
  have hn : 0 < n := by omega
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  set q : ℝ := (a:ℝ) / n with hq
  have hq0 : 0 < q := by rw [hq]; positivity
  have hq1 : q < 1 := by
    rw [hq, div_lt_one hnpos]; exact_mod_cast han
  have hI := hyp q hq0 hq1
  set I := ∫ X, Real.exp (θ * valueCrossings A X 1 1 q) ∂(iidUnif n) with hIdef
  have hI0 : 0 ≤ I := integral_nonneg (fun X => (Real.exp_pos _).le)
  have h1 := part_I A θ x hx q a
  have h2 := part_II hn x hx a ha1 han
  set p0 := (iidUnif n (Epi x q a 1)).toReal with hp0
  set S := ∑ π : Equiv.Perm (Fin n), Real.exp (θ * rankCrossings A x π 1 a) with hS
  have hfac : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hp0pos : 0 < p0 := by
    have : 0 < (n.factorial : ℝ) * p0 := lt_of_lt_of_le (by positivity) h2
    exact pos_of_mul_pos_right this hfac.le
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun π _ => (Real.exp_pos _).le)
  unfold uniformExp
  rw [Fintype.card_perm, Fintype.card_fin]
  have hbound : S / (n.factorial : ℝ) ≤ ((n:ℝ) + 1) * I := by
    rw [div_le_iff₀ hfac]
    -- p0 * S ≤ I and 1/(n+1) ≤ n! * p0
    have h3 : S * (1 / ((n:ℝ)+1)) ≤ S * ((n.factorial : ℝ) * p0) :=
      mul_le_mul_of_nonneg_left h2 hS0
    have h4 : S * ((n.factorial : ℝ) * p0) = (n.factorial : ℝ) * (p0 * S) := by ring
    have h5 : (n.factorial : ℝ) * (p0 * S) ≤ (n.factorial : ℝ) * I :=
      mul_le_mul_of_nonneg_left h1 hfac.le
    have : S / ((n:ℝ)+1) ≤ (n.factorial : ℝ) * I := by
      calc S / ((n:ℝ)+1) = S * (1 / ((n:ℝ)+1)) := by ring
        _ ≤ _ := h3.trans (h4 ▸ h5)
    have hn1 : (0:ℝ) < (n:ℝ) + 1 := by positivity
    rw [div_le_iff₀ hn1] at this
    nlinarith
  have hA0 : 0 ≤ A₀ * (n:ℝ) ^ γ₀ := hI0.trans hI
  have hrp : (n : ℝ) ^ (γ₀ + 1) = (n:ℝ) ^ γ₀ * n := by
    rw [Real.rpow_add hnpos, Real.rpow_one]
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  calc S / (n.factorial : ℝ) ≤ ((n:ℝ) + 1) * I := hbound
    _ ≤ ((n:ℝ) + 1) * (A₀ * (n:ℝ) ^ γ₀) := mul_le_mul_of_nonneg_left hI (by positivity)
    _ ≤ (2 * n) * (A₀ * (n:ℝ) ^ γ₀) := mul_le_mul_of_nonneg_right (by linarith) hA0
    _ = 2 * A₀ * (n : ℝ) ^ (γ₀ + 1) := by rw [hrp]; ring

end RandOrderSort
end

theorem solution : type_of% @RandOrderSort.chk_lemma_4_16 := @RandOrderSort.chk_lemma_4_16
