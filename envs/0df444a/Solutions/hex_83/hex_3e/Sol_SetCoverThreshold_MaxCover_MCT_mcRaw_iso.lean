-- Prove2me | solution 1 for SetCoverThreshold.MaxCover.MCT.mcRaw_iso
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:58:12.464359+00:00
-- url     : https://prove2.me/submissions/e5d34ccf-7334-44eb-9e4f-a91858ddbe90

import Definitions.hex_9d.hex_14.Def_SetCoverThreshold_MaxCover_Explicit


set_option autoImplicit false

namespace SetCoverThreshold.MaxCover.MCT.P_GEN

open CookPvsNP

theorem opt_le (I J : Instance) (e : Fin I.n ↪ Fin J.n) (hk : I.k ≤ J.k)
    (h : ∀ S ∈ I.sets, S = ∅ ∨ S.map e ∈ J.sets) : opt I ≤ opt J := by
  classical
  unfold opt
  refine Finset.sup_le fun T hT => ?_
  have hTk : T.card ≤ I.k := (Finset.mem_filter.mp hT).2
  have hc : ∀ t ∈ T.filter (fun t => ∃ j, J.sets.get j = (I.sets.get t).map e),
      ∃ j, J.sets.get j = (I.sets.get t).map e := fun t ht => (Finset.mem_filter.mp ht).2
  let T' : Finset (Fin J.sets.length) :=
    (T.filter (fun t => ∃ j, J.sets.get j = (I.sets.get t).map e)).attach.image
      (fun t => Classical.choose (hc t.1 t.2))
  have hT'card : T'.card ≤ J.k :=
    (Finset.card_image_le.trans (by rw [Finset.card_attach]; exact Finset.card_filter_le _ _)).trans
      (hTk.trans hk)
  have hsub : (coverOf I T).map e ⊆ coverOf J T' := by
    intro y hy
    rw [Finset.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    unfold coverOf at hx ⊢
    rw [Finset.mem_biUnion] at hx ⊢
    obtain ⟨t, htT, hxt⟩ := hx
    have hmem : I.sets.get t ∈ I.sets := List.get_mem _ _
    rcases h _ hmem with h0 | h1
    · rw [h0] at hxt; simp at hxt
    · obtain ⟨j, hj⟩ := List.mem_iff_get.mp h1
      have htf : t ∈ T.filter (fun t => ∃ j, J.sets.get j = (I.sets.get t).map e) :=
        Finset.mem_filter.mpr ⟨htT, j, hj⟩
      refine ⟨Classical.choose (hc t htf), ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨⟨t, htf⟩, Finset.mem_attach _ _, rfl⟩
      · rw [Classical.choose_spec (hc t htf)]
        exact Finset.mem_map_of_mem e hxt
  have h1 : (coverOf I T).card ≤ (coverOf J T').card := by
    rw [← Finset.card_map e]; exact Finset.card_le_card hsub
  refine h1.trans ?_
  exact Finset.le_sup (f := fun T => (coverOf J T).card)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT'card⟩)

end SetCoverThreshold.MaxCover.MCT.P_GEN

open SetCoverThreshold.MaxCover SetCoverThreshold.MaxCover.MCT.P_GEN in
theorem SetCoverThreshold.MaxCover.MCT.opt_eq_of_equiv_pf (I J : Instance) (e : Fin I.n ≃ Fin J.n)
    (hk : I.k = J.k)
    (h1 : ∀ S ∈ I.sets, S = ∅ ∨ S.map e.toEmbedding ∈ J.sets)
    (h2 : ∀ S ∈ J.sets, S = ∅ ∨ S.map e.symm.toEmbedding ∈ I.sets) : opt I = opt J :=
  le_antisymm (opt_le I J e.toEmbedding hk.le h1) (opt_le J I e.symm.toEmbedding hk.ge h2)

theorem SetCoverThreshold.MaxCover.MCT.equiv_of_list_pf {X Y : Type} [Fintype X] (l : List Y)
    (f : X → Y) (hf : Function.Injective f) (hnd : l.Nodup) (hmem : ∀ y, y ∈ l ↔ ∃ x, f x = y) :
    ∃ e : Fin l.length ≃ X, ∀ i, l.get i = f (e i) := by
  have hex : ∀ i : Fin l.length, ∃ x, f x = l.get i := fun i => (hmem _).mp (List.get_mem _ _)
  let g : Fin l.length → X := fun i => Classical.choose (hex i)
  have hg : ∀ i, f (g i) = l.get i := fun i => Classical.choose_spec (hex i)
  have hinj : Function.Injective g := by
    intro i j hij
    apply List.nodup_iff_injective_get.mp hnd
    rw [← hg i, ← hg j, hij]
  have hsurj : Function.Surjective g := by
    intro x
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp ((hmem (f x)).mpr ⟨x, rfl⟩)
    exact ⟨i, hf (by rw [hg i, hi])⟩
  exact ⟨Equiv.ofBijective g ⟨hinj, hsurj⟩, fun i => (hg i).symm⟩



set_option autoImplicit false

namespace SetCoverThreshold.MaxCover.MCT.P_PTS

open CookPvsNP

/-! ### Labels -/

theorem labBits_inj (ℓ : ℕ) : Function.Injective (fun t : Fin (2 ^ ℓ) => labBits ℓ t.val) := by
  intro t t' h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < ℓ
  · have := congrFun h ⟨j, hj⟩
    simpa [labBits] using this
  · have h1 : t.val < 2 ^ j := lt_of_lt_of_le t.2 (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h2 : t'.val < 2 ^ j := lt_of_lt_of_le t'.2 (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_eq_false_of_lt h1, Nat.testBit_eq_false_of_lt h2]

/-- The labels `Fin (2^ℓ) ≃ (Fin ℓ → Bool)`. -/
noncomputable def labEquiv (ℓ : ℕ) : Fin (2 ^ ℓ) ≃ (Fin ℓ → Bool) :=
  Equiv.ofBijective (fun t : Fin (2 ^ ℓ) => labBits ℓ t.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨labBits_inj ℓ, by simp⟩)

theorem labEquiv_apply (ℓ : ℕ) (t : Fin (2 ^ ℓ)) : labEquiv ℓ t = labBits ℓ t.val := rfl

/-- The digit vector of `b`. -/
def digits {k ℓ : ℕ} (b : (Fin ℓ → Bool) → Fin k) : Fin (2 ^ ℓ) → Fin k :=
  fun t => b (labBits ℓ t.val)

theorem bIdx_eq {k ℓ : ℕ} (b : (Fin ℓ → Bool) → Fin k) :
    bIdx b = (finFunctionFinEquiv (digits b) : ℕ) := by
  rw [finFunctionFinEquiv_apply]; rfl

theorem bIdx_lt {k ℓ : ℕ} (b : (Fin ℓ → Bool) → Fin k) : bIdx b < k ^ 2 ^ ℓ := by
  rw [bIdx_eq]; exact (finFunctionFinEquiv (digits b)).2

theorem bIdx_injective (k ℓ : ℕ) : Function.Injective (bIdx (k := k) (ℓ := ℓ)) := by
  intro b b' h
  rw [bIdx_eq, bIdx_eq] at h
  have hd : digits b = digits b' := finFunctionFinEquiv.injective (Fin.ext h)
  funext v
  obtain ⟨t, rfl⟩ := (labEquiv ℓ).surjective v
  exact congrFun hd t

theorem bIdx_surj (k ℓ y : ℕ) (hy : y < k ^ 2 ^ ℓ) :
    ∃ b : (Fin ℓ → Bool) → Fin k, bIdx b = y := by
  refine ⟨fun v => finFunctionFinEquiv.symm ⟨y, hy⟩ ((labEquiv ℓ).symm v), ?_⟩
  rw [bIdx_eq]
  have : digits (fun v => finFunctionFinEquiv.symm ⟨y, hy⟩ ((labEquiv ℓ).symm v)) =
      finFunctionFinEquiv.symm ⟨y, hy⟩ := by
    funext t
    simp only [digits]
    rw [← labEquiv_apply, Equiv.symm_apply_apply]
  rw [this, Equiv.apply_symm_apply]

/-! ### Random strings -/

theorem cpPairs_eq (M : ℕ) : cpPairs M = List.range M ×ˢ List.range 3 := rfl

theorem mem_cpPairs (M : ℕ) (x : ℕ × ℕ) : x ∈ cpPairs M ↔ x.1 < M ∧ x.2 < 3 := by
  rcases x with ⟨a, b⟩
  rw [cpPairs_eq, List.mem_product]; simp

theorem cpPairs_nodup (M : ℕ) : (cpPairs M).Nodup := by
  rw [cpPairs_eq]; exact (List.nodup_range).product List.nodup_range

theorem length_rsList (M ℓ : ℕ) : (rsList M ℓ).length = (3 * M) ^ ℓ := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih =>
    simp only [rsList, List.length_flatMap, List.length_map]
    have hc : (cpPairs M).length = 3 * M := by
      rw [cpPairs_eq, List.length_product]; simp [mul_comm]
    simp only [hc, List.map_const', List.sum_replicate, ih, smul_eq_mul, pow_succ]

theorem mem_rsList (M ℓ : ℕ) (r : List (ℕ × ℕ)) :
    r ∈ rsList M ℓ ↔ r.length = ℓ ∧ ∀ x ∈ r, x.1 < M ∧ x.2 < 3 := by
  induction ℓ generalizing r with
  | zero =>
    simp only [rsList, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨h, -⟩; exact List.eq_nil_of_length_eq_zero h
  | succ ℓ ih =>
    simp only [rsList, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨r0, hr0, x, hx, rfl⟩
      rw [ih] at hr0
      rw [mem_cpPairs] at hx
      refine ⟨by simp [hr0.1], fun y hy => ?_⟩
      rw [List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · exact hr0.2 y hy
      · exact hx
    · rintro ⟨hlen, hall⟩
      have hne : r ≠ [] := by rintro rfl; simp at hlen
      refine ⟨r.dropLast, (ih _).mpr ⟨by simp [hlen], fun y hy => hall y
        (List.mem_of_mem_dropLast hy)⟩, r.getLast hne, (mem_cpPairs _ _).mpr
        (hall _ (List.getLast_mem hne)), List.dropLast_append_getLast hne⟩

theorem rsList_nodup (M ℓ : ℕ) : (rsList M ℓ).Nodup := by
  induction ℓ with
  | zero => simp [rsList]
  | succ ℓ ih =>
    rw [rsList, List.nodup_flatMap]
    refine ⟨fun r _ => (cpPairs_nodup M).map (fun x y hxy => by simpa using hxy), ?_⟩
    refine ih.pairwise_of_forall_ne fun a _ b _ hab => ?_
    rw [Function.onFun, List.disjoint_left]
    intro z hza hzb
    rw [List.mem_map] at hza hzb
    obtain ⟨x, -, rfl⟩ := hza
    obtain ⟨y, -, hy⟩ := hzb
    have := List.append_inj' hy (by simp)
    exact hab this.1.symm

theorem encR_mem {M ℓ : ℕ} (r : Fin ℓ → Fin M × Fin 3) : encR r ∈ rsList M ℓ := by
  rw [mem_rsList]
  refine ⟨by simp [encR], fun x hx => ?_⟩
  simp only [encR, List.mem_ofFn] at hx
  obtain ⟨j, rfl⟩ := hx
  exact ⟨(r j).1.2, (r j).2.2⟩

theorem encR_surj {M ℓ : ℕ} (r : List (ℕ × ℕ)) (hr : r ∈ rsList M ℓ) :
    ∃ r' : Fin ℓ → Fin M × Fin 3, encR r' = r := by
  rw [mem_rsList] at hr
  obtain ⟨hlen, hall⟩ := hr
  refine ⟨fun j => (⟨(r.get ⟨j.val, by omega⟩).1, (hall _ (List.get_mem _ _)).1⟩,
    ⟨(r.get ⟨j.val, by omega⟩).2, (hall _ (List.get_mem _ _)).2⟩), ?_⟩
  apply List.ext_get
  · simp [encR, hlen]
  · intro n h1 h2
    simp [encR]

theorem encR_injective (M ℓ : ℕ) : Function.Injective (encR (M := M) (ℓ := ℓ)) := by
  intro r r' h
  have h' := List.ofFn_inj.mp h
  funext j
  have := congrFun h' j
  simp only [Prod.mk.injEq] at this
  exact Prod.ext (Fin.ext this.1) (Fin.ext this.2)

theorem rawPts_eq (cl : List (List (Bool × ℕ))) (ℓ m' : ℕ) :
    rawPts cl ℓ m' = rsList cl.length ℓ ×ˢ List.range m' := rfl

end SetCoverThreshold.MaxCover.MCT.P_PTS

open SetCoverThreshold.MaxCover.MCT.P_PTS

theorem SetCoverThreshold.MaxCover.MCT.encPt_injective_pf (M ℓ k : ℕ) :
    Function.Injective (encPt (M := M) (ℓ := ℓ) (k := k)) := by
  intro x y h
  simp only [encPt, Prod.mk.injEq] at h
  exact Prod.ext (encR_injective M ℓ h.1) (bIdx_injective k ℓ h.2)

theorem SetCoverThreshold.MaxCover.MCT.rawPts_spec_pf (cl : List (List (Bool × ℕ))) (ℓ k : ℕ) :
    (rawPts cl ℓ (k ^ 2 ^ ℓ)).Nodup ∧ ∀ y, y ∈ rawPts cl ℓ (k ^ 2 ^ ℓ) ↔
      ∃ x : (Fin ℓ → Fin cl.length × Fin 3) × ((Fin ℓ → Bool) → Fin k), encPt x = y := by
  rw [rawPts_eq]
  refine ⟨(rsList_nodup _ _).product List.nodup_range, fun y => ?_⟩
  rcases y with ⟨r, b⟩
  rw [List.mem_product, List.mem_range]
  constructor
  · rintro ⟨hr, hb⟩
    obtain ⟨r', rfl⟩ := encR_surj r hr
    obtain ⟨b', rfl⟩ := bIdx_surj k ℓ b hb
    exact ⟨(r', b'), rfl⟩
  · rintro ⟨⟨r', b'⟩, h⟩
    simp only [encPt, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨encR_mem r', bIdx_lt b'⟩

theorem SetCoverThreshold.MaxCover.MCT.mcRaw_n_pf (cl : List (List (Bool × ℕ))) (ℓ k : ℕ)
    (tab : List (List Bool)) :
    (mcRaw cl ℓ k tab).n = (3 * cl.length) ^ ℓ * k ^ 2 ^ ℓ := by
  show (rawPts cl ℓ (k ^ 2 ^ ℓ)).length = _
  rw [rawPts_eq, List.length_product, length_rsList, List.length_range]



set_option autoImplicit false

namespace SetCoverThreshold.MaxCover.MCT.P_BUDGET

open CookPvsNP SetCoverThreshold.MaxCover.MCT.P_PTS

/-- Raw encoding of a typed question. -/
def qEnc {N ℓ : ℕ} (q : Fin ℓ → Fin N ⊕ ℕ) : List (Bool × ℕ) :=
  List.ofFn fun j => Sum.elim (fun c => (true, c.val)) (fun v => (false, v)) (q j)

theorem qEnc_injective (N ℓ : ℕ) : Function.Injective (qEnc (N := N) (ℓ := ℓ)) := by
  intro q q' h
  have h' := List.ofFn_inj.mp h
  funext j
  have := congrFun h' j
  rcases hq : q j with c | v <;> rcases hq' : q' j with c' | v' <;>
    simp [hq, hq'] at this
  · exact congrArg Sum.inl (Fin.ext this)
  · exact congrArg Sum.inr this

theorem length_toCNF (φ : SetCoverThreshold.SetCover.Formula5) : φ.toCNF.length = φ.M := by
  simp [SetCoverThreshold.SetCover.Formula5.toCNF]

theorem litAt_toCNF (φ : SetCoverThreshold.SetCover.Formula5) (c : Fin φ.M) (p : Fin 3) :
    litAt φ.toCNF c p = ((φ.clause c p).1, ((φ.clause c p).2 : ℕ)) := by
  simp [litAt, SetCoverThreshold.SetCover.Formula5.toCNF, List.getD_eq_getElem?_getD]
  fin_cases p <;> rfl

theorem list_sum_range (g : ℕ → ℕ) (k : ℕ) : ((List.range k).map g).sum = ∑ i : Fin k, g i := by
  rw [Fin.sum_univ_eq_sum_range, Finset.sum, Finset.range_val, Multiset.range, Multiset.map_coe,
    Multiset.sum_coe]

theorem qRaw_encR (φ : SetCoverThreshold.SetCover.Formula5) (k ℓ : ℕ)
    (code : Fin k → Fin ℓ → Bool) (tab : List (List Bool))
    (htab : ∀ (i : Fin k) (j : Fin ℓ), code i j = codeOf tab i j) (i : Fin k)
    (r : RandString (ofSC φ) ℓ) :
    qRaw φ.toCNF (codeOf tab) i (encR r) = qEnc (question (ofSC φ) code r i) := by
  have hlen : (encR r).length = ℓ := by simp [encR]
  apply List.ext_get
  · simp [qRaw, qEnc, hlen]
  · intro n h1 h2
    have hn : n < ℓ := by simpa [qEnc] using h2
    have hget : (encR r).getD n (0, 0) = ((r ⟨n, hn⟩).1.val, (r ⟨n, hn⟩).2.val) := by
      simp [encR, List.getD_eq_getElem?_getD, hn]
    simp only [qRaw, List.get_eq_getElem, List.getElem_map, List.getElem_range, hget]
    simp only [qEnc, List.getElem_ofFn, question]
    rw [← htab i ⟨n, hn⟩]
    by_cases hc : code i ⟨n, hn⟩
    · simp [hc]
    · simp only [hc, Bool.false_eq_true, if_false, Sum.elim_inr]
      rw [litAt_toCNF φ (r ⟨n, hn⟩).1 (r ⟨n, hn⟩).2]
      rfl

end SetCoverThreshold.MaxCover.MCT.P_BUDGET

open SetCoverThreshold.MaxCover SetCoverThreshold.MaxCover.MCT SetCoverThreshold.MaxCover.MCT.P_PTS
  SetCoverThreshold.MaxCover.MCT.P_BUDGET

theorem SetCoverThreshold.MaxCover.MCT.budget_eq_pf (φ : SetCoverThreshold.SetCover.Formula5)
    (k ℓ : ℕ) (code : Fin k → Fin ℓ → Bool) (tab : List (List Bool))
    (htab : ∀ (i : Fin k) (j : Fin ℓ), code i j = codeOf tab i j) :
    budgetRaw φ.toCNF ℓ k (codeOf tab) = coverBudget (ofSC φ) code := by
  unfold budgetRaw coverBudget
  rw [list_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← List.card_toFinset]
  have hset : ((rsList φ.toCNF.length ℓ).map (qRaw φ.toCNF (codeOf tab) i)).toFinset =
      (possibleQuestions (ofSC φ) code i).image qEnc := by
    ext z
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, possibleQuestions,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨r', rfl⟩ := encR_surj r hr
      have hM : φ.toCNF.length = (ofSC φ).M := length_toCNF φ
      refine ⟨question (ofSC φ) code (fun j => ((Fin.cast hM (r' j).1), (r' j).2)) i,
        ⟨_, rfl⟩, ?_⟩
      rw [← qRaw_encR φ k ℓ code tab htab i]
      congr 1
    · rintro ⟨q, ⟨r, rfl⟩, rfl⟩
      refine ⟨encR r, ?_, qRaw_encR φ k ℓ code tab htab i r⟩
      have := encR_mem (M := φ.M) (ℓ := ℓ) r
      rwa [length_toCNF]
  rw [hset, Finset.card_image_of_injective _ (qEnc_injective _ _)]



set_option autoImplicit false

namespace SetCoverThreshold.MaxCover.MCT.P_SETS

open CookPvsNP

/-! ### Generic list enumerations -/

def gen {α : Type} (opts : ℕ → List α) : ℕ → List (List α)
  | 0 => [[]]
  | j + 1 => (gen opts j).flatMap fun q => (opts j).map fun x => q ++ [x]

theorem mem_gen {α : Type} (opts : ℕ → List α) (ℓ : ℕ) (x : List α) :
    x ∈ gen opts ℓ ↔ x.length = ℓ ∧ ∀ j (h : j < x.length), x[j] ∈ opts j := by
  induction ℓ generalizing x with
  | zero =>
    simp only [gen, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨h, -⟩; exact List.eq_nil_of_length_eq_zero h
  | succ ℓ ih =>
    simp only [gen, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨q, hq, y, hy, rfl⟩
      obtain ⟨hl, hq⟩ := (ih q).1 hq
      refine ⟨by simp [hl], fun j hj => ?_⟩
      by_cases hjl : j < q.length
      · rw [List.getElem_append_left hjl]; exact hq j hjl
      · have : j = q.length := by simp at hj; omega
        subst this
        simp only [List.getElem_concat_length]
        rw [hl]; exact hy
    · rintro ⟨hl, hx⟩
      have hne : x ≠ [] := by rintro rfl; simp at hl
      refine ⟨x.dropLast, (ih _).2 ⟨by simp [hl], fun j hj => ?_⟩, x.getLast hne, ?_,
        List.dropLast_append_getLast hne⟩
      · rw [List.getElem_dropLast]; exact hx j (by simp at hj; omega)
      · rw [List.getLast_eq_getElem]
        have := hx (x.length - 1) (by omega)
        have e : x.length - 1 = ℓ := by omega
        simpa only [e] using this

theorem qList_eq (M nv : ℕ) (code : ℕ → ℕ → Bool) (i ℓ : ℕ) :
    qList M nv code i ℓ = gen (qOpts M nv code i) ℓ := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih => simp only [qList, gen, ih]

theorem mem_qOpts (M nv : ℕ) (code : ℕ → ℕ → Bool) (i j : ℕ) (x : Bool × ℕ) :
    x ∈ qOpts M nv code i j ↔ x.1 = code i j ∧ x.2 < (if code i j then M else nv) := by
  obtain ⟨b, c⟩ := x
  unfold qOpts
  cases h : code i j <;> simp [eq_comm] <;> exact and_comm

theorem mem_aList (cl : List (List (Bool × ℕ))) (q : List (Bool × ℕ)) (a : List (List Bool)) :
    a ∈ aList cl q ↔ List.Forall₂ (fun b x => b ∈ aOpts cl x) a q := by
  induction q generalizing a with
  | nil =>
    simp only [aList, List.mem_singleton]
    constructor
    · rintro rfl; exact List.Forall₂.nil
    · intro h; cases h; rfl
  | cons x q ih =>
    simp only [aList, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨b, hb, a', ha', rfl⟩
      exact List.Forall₂.cons hb ((ih a').1 ha')
    · intro h
      cases h with
      | cons hb ht => exact ⟨_, hb, _, (ih _).2 ht, rfl⟩

theorem mem_setList (cl : List (List (Bool × ℕ))) (ℓ k : ℕ) (code : ℕ → ℕ → Bool)
    (s : ℕ × List (Bool × ℕ) × List (List Bool)) :
    s ∈ setList cl ℓ k code ↔ s.1 < k ∧ s.2.1 ∈ qList cl.length (3 * cl.length / 5) code s.1 ℓ ∧
      s.2.2 ∈ aList cl s.2.1 := by
  obtain ⟨i, q, a⟩ := s
  simp only [setList, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨i', hi', q', hq', a', ha', rfl, rfl, rfl⟩; exact ⟨hi', hq', ha'⟩
  · rintro ⟨hi, hq, ha⟩; exact ⟨i, hi, q, hq, a, ha, rfl, rfl, rfl⟩

theorem forall₂_ofFn {α β : Type} (R : α → β → Prop) : ∀ (n : ℕ) (f : Fin n → α) (g : Fin n → β),
    List.Forall₂ R (List.ofFn f) (List.ofFn g) ↔ ∀ j, R (f j) (g j)
  | 0, f, g => by simp
  | n + 1, f, g => by
    rw [List.ofFn_succ, List.ofFn_succ, List.forall₂_cons, forall₂_ofFn R n, Fin.forall_fin_succ]

theorem bits3_ofFn (b : Fin 3 → Bool) : List.ofFn b ∈ bits3 := by
  revert b; decide

/-! ### Counting -/

theorem count (φ : SetCoverThreshold.SetCover.Formula5) : 3 * φ.M = 5 * φ.n := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin φ.M × Fin 3)))
    (t := (Finset.univ : Finset (Fin φ.n))) (f := fun cp => (φ.clause cp.1 cp.2).2)
    (fun _ _ => Finset.mem_univ _)
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h
  rw [Finset.sum_congr rfl (fun v _ => φ.five v)] at h
  simp at h
  linarith

theorem cl_length (φ : SetCoverThreshold.SetCover.Formula5) : φ.toCNF.length = φ.M := by
  simp [SetCoverThreshold.SetCover.Formula5.toCNF]

theorem nv_eq (φ : SetCoverThreshold.SetCover.Formula5) : 3 * φ.toCNF.length / 5 = φ.n := by
  rw [cl_length]; have := count φ; omega

theorem litAt_toCNF (φ : SetCoverThreshold.SetCover.Formula5) (c : Fin φ.M) (p : Fin 3) :
    litAt φ.toCNF c p = ((φ.clause c p).1, ((φ.clause c p).2 : ℕ)) := by
  simp [litAt, SetCoverThreshold.SetCover.Formula5.toCNF, List.getD_eq_getElem?_getD]
  fin_cases p <;> rfl

/-! ### Digits and labels -/

theorem digit_sum (k : ℕ) (hk : 0 < k) (d : ℕ → ℕ) (hd : ∀ t, d t < k) : ∀ n : ℕ,
    (∑ t ∈ Finset.range n, d t * k ^ t) < k ^ n ∧
      ∀ t < n, (∑ t ∈ Finset.range n, d t * k ^ t) / k ^ t % k = d t
  | 0 => by simp
  | n + 1 => by
    obtain ⟨ih1, ih2⟩ := digit_sum k hk d hd n
    rw [Finset.sum_range_succ]
    set S := ∑ t ∈ Finset.range n, d t * k ^ t
    have hkn : 0 < k ^ n := Nat.pow_pos hk
    have hdn : d n + 1 ≤ k := hd n
    refine ⟨?_, fun t ht => ?_⟩
    · rw [pow_succ]
      nlinarith
    · rcases Nat.lt_or_ge t n with htn | htn
      · have hkt : 0 < k ^ t := Nat.pow_pos hk
        have e : S + d n * k ^ n = S + k ^ t * (k * (d n * k ^ (n - t - 1))) := by
          congr 1
          rw [show n = t + (n - t - 1) + 1 by omega, pow_succ, pow_add]
          rw [show t + (n - t - 1) + 1 - t - 1 = n - t - 1 by omega]
          ring
        rw [e, Nat.add_mul_div_left _ _ hkt, Nat.add_mul_mod_self_left]
        exact ih2 t htn
      · have htn' : t = n := by omega
        subst htn'
        rw [Nat.add_mul_div_right _ _ hkn, Nat.div_eq_of_lt ih1, zero_add,
          Nat.mod_eq_of_lt (hd t)]

theorem labelRaw_ofFn : ∀ (ℓ : ℕ) (f : Fin ℓ → Bool),
    labelRaw (List.ofFn f) < 2 ^ ℓ ∧ labBits ℓ (labelRaw (List.ofFn f)) = f
  | 0, f => by
    refine ⟨by simp [labelRaw], funext fun j => j.elim0⟩
  | ℓ + 1, f => by
    obtain ⟨ih1, ih2⟩ := labelRaw_ofFn ℓ (fun j => f j.succ)
    rw [List.ofFn_succ, labelRaw]
    set m := labelRaw (List.ofFn fun j => f j.succ)
    refine ⟨?_, ?_⟩
    · rw [pow_succ]; split <;> omega
    · funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp only [labBits, Fin.val_zero, Nat.testBit_zero]
        cases f 0 <;> simp
      · simp only [labBits, Fin.val_succ, Nat.testBit_succ]
        have : ((if f 0 = true then 1 else 0) + 2 * m) / 2 = m := by split <;> omega
        rw [this]
        exact congrFun ih2 j

theorem bIdx_lt_and_digit {k ℓ : ℕ} (b : (Fin ℓ → Bool) → Fin k) :
    bIdx b < k ^ 2 ^ ℓ ∧ ∀ t < 2 ^ ℓ, bIdx b / k ^ t % k = (b (labBits ℓ t)).val := by
  have hk : 0 < k := (b (fun _ => false)).pos
  have e : bIdx b = ∑ t ∈ Finset.range (2 ^ ℓ), (b (labBits ℓ t)).val * k ^ t := by
    unfold bIdx
    exact Fin.sum_univ_eq_sum_range (fun t => (b (labBits ℓ t)).val * k ^ t) (2 ^ ℓ)
  rw [e]
  exact digit_sum k hk (fun t => (b (labBits ℓ t)).val) (fun t => (b _).isLt) (2 ^ ℓ)

theorem cube_lookup {k ℓ : ℕ} (b : (Fin ℓ → Bool) → Fin k) (f : Fin ℓ → Bool) :
    ((cubeTable k ℓ).getD (bIdx b) []).getD (labelRaw (List.ofFn f)) 0 = (b f).val := by
  obtain ⟨h1, h2⟩ := bIdx_lt_and_digit b
  obtain ⟨g1, g2⟩ := labelRaw_ofFn ℓ f
  simp only [cubeTable, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h1,
    Option.map_some, Option.getD_some, List.getElem?_range g1]
  rw [h2 _ g1, g2]

/-! ### Typed ↔ raw set indices -/

def encQC {φ' : Formula5} : Fin φ'.M ⊕ ℕ → Bool × ℕ
  | Sum.inl c => (true, c.val)
  | Sum.inr v => (false, v)

theorem encQC_inj {φ' : Formula5} : Function.Injective (encQC (φ' := φ')) := by
  rintro (c | v) (c' | v') h <;> simp_all [encQC, Fin.ext_iff]

def encQ {φ' : Formula5} {ℓ : ℕ} (q : Question φ' ℓ) : List (Bool × ℕ) :=
  List.ofFn fun j => encQC (q j)

theorem encQ_inj {φ' : Formula5} {ℓ : ℕ} : Function.Injective (encQ (φ' := φ') (ℓ := ℓ)) := by
  intro q q' h
  have := List.ofFn_injective h
  funext j; exact encQC_inj (congrFun this j)

def encCA {φ' : Formula5} : (x : Fin φ'.M ⊕ ℕ) → CoordAnswer φ' x → List Bool
  | Sum.inl _, b => List.ofFn (b : {_x : Fin 3 → Bool // _}).1
  | Sum.inr _, b => [(b : Bool), false, false]

def encA {φ' : Formula5} {ℓ : ℕ} (q : Question φ' ℓ) (a : Answer φ' q) : List (List Bool) :=
  List.ofFn fun j => encCA (q j) (a j)

def encS {φ' : Formula5} {k ℓ : ℕ} {code : Fin k → Fin ℓ → Bool} (σ : SetIdx φ' code) :
    ℕ × List (Bool × ℕ) × List (List Bool) :=
  (σ.1.val, encQ σ.2.1.1, encA σ.2.1.1 σ.2.2)

theorem coord_bit {φ' : Formula5} (x : Fin φ'.M ⊕ ℕ) (b : CoordAnswer φ' x) (p : Fin 3) (c : Bool)
    (hc : c = x.isLeft) :
    (if c then (encCA x b).getD p false else (encCA x b).getD 0 false) = CoordAnswer.bit p x b := by
  rcases x with c' | v
  · simp only [Sum.isLeft_inl] at hc
    subst hc
    simp only [if_true, encCA, CoordAnswer.bit, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp
  · simp only [Sum.isLeft_inr] at hc
    subst hc
    simp only [Bool.false_eq_true, if_false, encCA, CoordAnswer.bit]
    rfl

theorem encR_getD {M ℓ : ℕ} (r : Fin ℓ → Fin M × Fin 3) (j : ℕ) (hj : j < ℓ) :
    (encR r).getD j (0, 0) = ((r ⟨j, hj⟩).1.val, (r ⟨j, hj⟩).2.val) := by
  simp [encR, List.getD_eq_getElem?_getD, hj]

theorem encR_length {M ℓ : ℕ} (r : Fin ℓ → Fin M × Fin 3) : (encR r).length = ℓ := by
  simp [encR]

section typed

variable (φ : SetCoverThreshold.SetCover.Formula5) {k ℓ : ℕ} (code : Fin k → Fin ℓ → Bool)
  (tab : List (List Bool)) (htab : ∀ (i : Fin k) (j : Fin ℓ), code i j = codeOf tab i j)

include htab in
theorem qRaw_enc (r : RandString (ofSC φ) ℓ) (i : Fin k) :
    qRaw φ.toCNF (codeOf tab) i (encR r) = encQ (question (ofSC φ) code r i) := by
  apply List.ext_getElem (by simp [qRaw, encQ, encR_length])
  intro j h1 h2
  have hj : j < ℓ := by simpa [encQ] using h2
  simp only [qRaw, encQ, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  rw [encR_getD r j hj]
  have hc := htab i ⟨j, hj⟩
  simp only [question]
  by_cases h : code i ⟨j, hj⟩ = true
  · rw [h] at hc
    simp [← hc, h, encQC]
  · have h' : code i ⟨j, hj⟩ = false := by simpa using h
    rw [h'] at hc
    simp only [← hc, h', Bool.false_eq_true, if_false, encQC]
    rw [litAt_toCNF φ (r ⟨j, hj⟩).1 (r ⟨j, hj⟩).2]
    rfl

include htab in
theorem indRaw_enc (r : RandString (ofSC φ) ℓ) (i : Fin k)
    (a : Answer (ofSC φ) (question (ofSC φ) code r i)) :
    indRaw (codeOf tab) i (encR r) (encA _ a) =
      List.ofFn (answerBits (fun j => (r j).2) a) := by
  apply List.ext_getElem (by simp [indRaw, encR_length])
  intro j h1 h2
  have hj : j < ℓ := by simpa using h2
  simp only [indRaw, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  rw [encR_getD r j hj]
  have e2 : (encA _ a).getD j [] = encCA _ (a ⟨j, hj⟩) := by
    simp [encA, List.getD_eq_getElem?_getD, hj]
  rw [e2, ← htab i ⟨j, hj⟩]
  simp only [answerBits]
  have hc : code i ⟨j, hj⟩ = (question (ofSC φ) code r i ⟨j, hj⟩).isLeft := by
    simp only [question]; split <;> simp_all
  exact coord_bit _ _ _ _ hc

theorem memRaw_iff (cl : List (List (Bool × ℕ))) (c : ℕ → ℕ → Bool) (T : List (List ℕ))
    (pt : List (ℕ × ℕ) × ℕ) (s : ℕ × List (Bool × ℕ) × List (List Bool)) :
    memRaw cl c T pt s = true ↔ qRaw cl c s.1 pt.1 = s.2.1 ∧
      (T.getD pt.2 []).getD (labelRaw (indRaw c s.1 pt.1 s.2.2)) 0 = s.1 := by
  simp [memRaw]

include htab in
theorem mem_enc (σ : SetIdx (ofSC φ) code) (x : RandString (ofSC φ) ℓ × ((Fin ℓ → Bool) → Fin k)) :
    memRaw φ.toCNF (codeOf tab) (cubeTable k ℓ) (encPt x) (encS σ) = true ↔
      x ∈ reductionSet (ofSC φ) code (cubeSystem k (Fin ℓ → Bool)) σ := by
  obtain ⟨r, b⟩ := x
  obtain ⟨i, ⟨q, hq⟩, a⟩ := σ
  rw [memRaw_iff]
  dsimp only [encPt, encS]
  simp only [reductionSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [qRaw_enc φ code tab htab r i]
  constructor
  · rintro ⟨h1, h2⟩
    have hq' := encQ_inj h1
    subst hq'
    rw [indRaw_enc φ code tab htab r i a, cube_lookup] at h2
    exact ⟨rfl, Fin.ext h2⟩
  · rintro ⟨h1, h2⟩
    subst h1
    rw [indRaw_enc φ code tab htab r i a, cube_lookup]
    refine ⟨rfl, ?_⟩
    simp only [cubeSystem] at h2
    rw [h2]

theorem len_bits3 (l : List Bool) (h : l ∈ bits3) : l.length = 3 := by
  revert h; revert l; decide

theorem encCA_mem (x : Fin (ofSC φ).M ⊕ ℕ) (b : CoordAnswer (ofSC φ) x) :
    encCA x b ∈ aOpts φ.toCNF (encQC x) := by
  rcases x with c | v
  · obtain ⟨b, hb⟩ := b
    simp only [encCA, encQC, aOpts, List.mem_filter]
    refine ⟨bits3_ofFn _, ?_⟩
    obtain ⟨p, hp⟩ := hb
    simp only [satRaw, List.any_eq_true, List.mem_range, beq_iff_eq]
    refine ⟨p.val, p.2, ?_⟩
    have e := litAt_toCNF φ c p
    rw [e]
    simp [List.getD_eq_getElem?_getD]
    fin_cases p <;> exact hp
  · have hb : ∀ bb : Bool, [bb, false, false] ∈ aOpts φ.toCNF (false, v) := by
      intro bb; cases bb <;> simp [aOpts]
    exact hb b

theorem encCA_surj (x : Fin (ofSC φ).M ⊕ ℕ) (l : List Bool)
    (hl : l ∈ aOpts φ.toCNF (encQC x)) : ∃ b : CoordAnswer (ofSC φ) x, encCA x b = l := by
  rcases x with c | v
  · simp only [encQC, aOpts, List.mem_filter] at hl
    obtain ⟨h3, hs⟩ := hl
    have hlen := len_bits3 l h3
    simp only [satRaw, List.any_eq_true, List.mem_range, beq_iff_eq] at hs
    obtain ⟨p, hp, hpe⟩ := hs
    have hsat : (ofSC φ).LocalSat c (fun p => l.getD p false) := by
      refine ⟨⟨p, hp⟩, ?_⟩
      show l.getD p false = (φ.clause c ⟨p, hp⟩).1
      rw [hpe, litAt_toCNF φ c ⟨p, hp⟩]
    refine ⟨⟨fun p => l.getD p false, hsat⟩, ?_⟩
    show List.ofFn (fun p : Fin 3 => l.getD p false) = l
    match l, hlen with
    | [x, y, z], _ => rfl
  · simp only [encQC, aOpts, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact ⟨(false : Bool), rfl⟩
    · exact ⟨(true : Bool), rfl⟩

include htab in
theorem encS_mem (σ : SetIdx (ofSC φ) code) : encS σ ∈ setList φ.toCNF ℓ k (codeOf tab) := by
  obtain ⟨i, ⟨q, hq⟩, a⟩ := σ
  rw [mem_setList]
  refine ⟨i.2, ?_, ?_⟩
  · simp only [encS]
    rw [qList_eq, mem_gen]
    refine ⟨by simp [encQ], fun j hj => ?_⟩
    have hj' : j < ℓ := by simpa [encQ] using hj
    simp only [encQ, List.getElem_ofFn]
    rw [mem_qOpts, nv_eq, cl_length]
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hq
    have hc := htab i ⟨j, hj'⟩
    simp only [question]
    by_cases h : code i ⟨j, hj'⟩ = true
    · rw [h] at hc
      simp [← hc, h, encQC]
      exact (r ⟨j, hj'⟩).1.isLt
    · have h' : code i ⟨j, hj'⟩ = false := by simpa using h
      rw [h'] at hc
      simp only [← hc, h', Bool.false_eq_true, if_false, encQC, true_and]
      exact ((φ.clause (r ⟨j, hj'⟩).1 (r ⟨j, hj'⟩).2).2).isLt
  · simp only [encS]
    rw [mem_aList, encA, encQ, forall₂_ofFn]
    intro j
    exact encCA_mem φ (q j) (a j)

end typed

theorem raw_to_typed (φ : SetCoverThreshold.SetCover.Formula5) (k ℓ : ℕ)
    (code : Fin k → Fin ℓ → Bool) (tab : List (List Bool))
    (htab : ∀ (i : Fin k) (j : Fin ℓ), code i j = codeOf tab i j) :
    ∀ s ∈ setList φ.toCNF ℓ k (codeOf tab),
      (∀ x : RandString (ofSC φ) ℓ × ((Fin ℓ → Bool) → Fin k),
          memRaw φ.toCNF (codeOf tab) (cubeTable k ℓ) (encPt x) s = false) ∨
      ∃ σ : SetIdx (ofSC φ) code, ∀ x : RandString (ofSC φ) ℓ × ((Fin ℓ → Bool) → Fin k),
        memRaw φ.toCNF (codeOf tab) (cubeTable k ℓ) (encPt x) s = true ↔
          x ∈ reductionSet (ofSC φ) code (cubeSystem k (Fin ℓ → Bool)) σ := by
  classical
  intro s hs
  by_cases hex : ∃ r : RandString (ofSC φ) ℓ, qRaw φ.toCNF (codeOf tab) s.1 (encR r) = s.2.1
  · right
    obtain ⟨r₀, hr₀⟩ := hex
    have hs' := (mem_setList _ _ _ _ s).1 hs
    obtain ⟨hi, -, ha⟩ := hs'
    let i : Fin k := ⟨s.1, hi⟩
    let q₀ : Question (ofSC φ) ℓ := question (ofSC φ) code r₀ i
    have hq₀ : s.2.1 = encQ q₀ := by rw [← hr₀]; exact qRaw_enc φ code tab htab r₀ i
    rw [hq₀, mem_aList] at ha
    have hlen : s.2.2.length = ℓ := by rw [ha.length_eq]; simp [encQ]
    have hex : ∀ j : Fin ℓ, ∃ b : CoordAnswer (ofSC φ) (q₀ j),
        encCA (q₀ j) b = s.2.2[j.val]'(by omega) := by
      intro j
      apply encCA_surj
      have := (List.forall₂_iff_get.1 ha).2 j.val (by omega) (by simp [encQ])
      simpa [encQ] using this
    choose a' ha' using hex
    have hmem : q₀ ∈ possibleQuestions (ofSC φ) code i :=
      Finset.mem_image.2 ⟨r₀, Finset.mem_univ _, rfl⟩
    let σ : SetIdx (ofSC φ) code := ⟨i, ⟨q₀, hmem⟩, a'⟩
    have hσ : encS σ = s := by
      obtain ⟨s1, s2, s3⟩ := s
      refine Prod.ext rfl (Prod.ext hq₀.symm ?_)
      show encA q₀ a' = s3
      apply List.ext_getElem (by simp [encA]; exact hlen.symm)
      intro j h1 h2
      simp only [encA, List.getElem_ofFn]
      exact ha' ⟨j, by simpa [encA] using h1⟩
    refine ⟨σ, fun x => ?_⟩
    rw [← hσ]
    exact mem_enc φ code tab htab σ x
  · left
    intro x
    rw [Bool.eq_false_iff]
    intro h
    simp only [memRaw, encPt, Bool.and_eq_true] at h
    exact hex ⟨x.1, of_decide_eq_true h.1⟩

theorem typed_to_raw (φ : SetCoverThreshold.SetCover.Formula5) (k ℓ : ℕ)
    (code : Fin k → Fin ℓ → Bool) (tab : List (List Bool))
    (htab : ∀ (i : Fin k) (j : Fin ℓ), code i j = codeOf tab i j) :
    ∀ σ : SetIdx (ofSC φ) code, ∃ s ∈ setList φ.toCNF ℓ k (codeOf tab),
      ∀ x : RandString (ofSC φ) ℓ × ((Fin ℓ → Bool) → Fin k),
        memRaw φ.toCNF (codeOf tab) (cubeTable k ℓ) (encPt x) s = true ↔
          x ∈ reductionSet (ofSC φ) code (cubeSystem k (Fin ℓ → Bool)) σ :=
  fun σ => ⟨encS σ, encS_mem φ code tab htab σ, mem_enc φ code tab htab σ⟩

end SetCoverThreshold.MaxCover.MCT.P_SETS

namespace SetCoverThreshold.MaxCover.MCT

open CookPvsNP

theorem sets_raw_to_typed_pf (φ : SetCoverThreshold.SetCover.Formula5) (k ℓ : ℕ)
    (code : Fin k → Fin ℓ → Bool) (tab : List (List Bool))
    (htab : ∀ (i : Fin k) (j : Fin ℓ), code i j = codeOf tab i j) :
    ∀ s ∈ setList φ.toCNF ℓ k (codeOf tab),
      (∀ x : RandString (ofSC φ) ℓ × ((Fin ℓ → Bool) → Fin k),
          memRaw φ.toCNF (codeOf tab) (cubeTable k ℓ) (encPt x) s = false) ∨
      ∃ σ : SetIdx (ofSC φ) code, ∀ x : RandString (ofSC φ) ℓ × ((Fin ℓ → Bool) → Fin k),
        memRaw φ.toCNF (codeOf tab) (cubeTable k ℓ) (encPt x) s = true ↔
          x ∈ reductionSet (ofSC φ) code (cubeSystem k (Fin ℓ → Bool)) σ :=
  P_SETS.raw_to_typed φ k ℓ code tab htab

theorem sets_typed_to_raw_pf (φ : SetCoverThreshold.SetCover.Formula5) (k ℓ : ℕ)
    (code : Fin k → Fin ℓ → Bool) (tab : List (List Bool))
    (htab : ∀ (i : Fin k) (j : Fin ℓ), code i j = codeOf tab i j) :
    ∀ σ : SetIdx (ofSC φ) code, ∃ s ∈ setList φ.toCNF ℓ k (codeOf tab),
      ∀ x : RandString (ofSC φ) ℓ × ((Fin ℓ → Bool) → Fin k),
        memRaw φ.toCNF (codeOf tab) (cubeTable k ℓ) (encPt x) s = true ↔
          x ∈ reductionSet (ofSC φ) code (cubeSystem k (Fin ℓ → Bool)) σ :=
  P_SETS.typed_to_raw φ k ℓ code tab htab

end SetCoverThreshold.MaxCover.MCT



set_option autoImplicit false

namespace SetCoverThreshold.MaxCover.MCT.P_ASM

open CookPvsNP

theorem transport_M {ℓ k : ℕ} (M M' : ℕ) (h : M = M') (y : List (ℕ × ℕ) × ℕ) :
    (∃ x : (Fin ℓ → Fin M × Fin 3) × ((Fin ℓ → Bool) → Fin k), encPt x = y) ↔
      ∃ x : (Fin ℓ → Fin M' × Fin 3) × ((Fin ℓ → Bool) → Fin k), encPt x = y := by
  subst h; exact Iff.rfl

theorem map_filter_eq {a b : ℕ} {Y : Type} (g : Fin a ≃ Y) (F : Y ≃ Fin b) (p : Fin a → Prop)
    [DecidablePred p] (T : Finset Y) (h : ∀ i, p i ↔ g i ∈ T) :
    (Finset.univ.filter p).map (g.trans F).toEmbedding = T.map F.toEmbedding := by
  ext y
  rw [Finset.mem_map_equiv, Finset.mem_map_equiv, Finset.mem_filter, h]
  simp [Equiv.symm_trans_apply]

theorem map_symm_eq {a b : ℕ} {Y : Type} (g : Fin a ≃ Y) (F : Y ≃ Fin b) (p : Fin a → Prop)
    [DecidablePred p] (T : Finset Y) (h : ∀ i, p i ↔ g i ∈ T) :
    (T.map F.toEmbedding).map (g.trans F).symm.toEmbedding = Finset.univ.filter p := by
  rw [← map_filter_eq g F p T h, Finset.map_map]
  ext y
  simp

theorem filter_empty {a : ℕ} (p : Fin a → Prop) [DecidablePred p] (h : ∀ i, ¬ p i) :
    Finset.univ.filter p = ∅ := by
  ext i; simp [h i]

end SetCoverThreshold.MaxCover.MCT.P_ASM

open SetCoverThreshold.MaxCover SetCoverThreshold.MaxCover.MCT in
theorem SetCoverThreshold.MaxCover.MCT.mcRaw_iso_pf (φ : SetCoverThreshold.SetCover.Formula5) (k ℓ : ℕ)
    (code : Fin k → Fin ℓ → Bool) (tab : List (List Bool))
    (htab : ∀ (i : Fin k) (j : Fin ℓ), code i j = codeOf tab i j) :
    (mcRaw φ.toCNF ℓ k tab).n = (maxCoverInst (ofSC φ) code).n ∧
      opt (mcRaw φ.toCNF ℓ k tab) = opt (maxCoverInst (ofSC φ) code) := by
  classical
  obtain ⟨hnd, hmem⟩ := rawPts_spec_pf φ.toCNF ℓ k
  have hlen : φ.toCNF.length = φ.M := by simp [SetCoverThreshold.SetCover.Formula5.toCNF]
  have hmem' : ∀ y, y ∈ rawPts φ.toCNF ℓ (k ^ 2 ^ ℓ) ↔
      ∃ x : RandString (ofSC φ) ℓ × ((Fin ℓ → Bool) → Fin k), encPt x = y := by
    intro y
    rw [hmem y]
    exact P_ASM.transport_M _ _ hlen y
  obtain ⟨e0, he0⟩ := equiv_of_list_pf (rawPts φ.toCNF ℓ (k ^ 2 ^ ℓ))
    (encPt : RandString (ofSC φ) ℓ × ((Fin ℓ → Bool) → Fin k) → List (ℕ × ℕ) × ℕ)
    (encPt_injective_pf _ _ _) hnd hmem'
  let F := Fintype.equivFin (RandString (ofSC φ) ℓ × ((Fin ℓ → Bool) → Fin k))
  let e : Fin (mcRaw φ.toCNF ℓ k tab).n ≃ Fin (maxCoverInst (ofSC φ) code).n := e0.trans F
  have hn : (mcRaw φ.toCNF ℓ k tab).n = (maxCoverInst (ofSC φ) code).n := by
    have := Fintype.card_congr e
    simpa using this
  refine ⟨hn, ?_⟩
  have hk : (mcRaw φ.toCNF ℓ k tab).k = (maxCoverInst (ofSC φ) code).k := by
    show budgetRaw φ.toCNF ℓ k (codeOf tab) = coverBudget (ofSC φ) code
    exact budget_eq_pf φ k ℓ code tab htab
  refine opt_eq_of_equiv_pf _ _ e hk ?_ ?_
  · intro S hS
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hS
    rcases sets_raw_to_typed_pf φ k ℓ code tab htab s hs with hnone | ⟨σ, hσ⟩
    · left
      refine P_ASM.filter_empty _ (fun i => ?_)
      rw [he0 i, hnone (e0 i)]
      simp
    · right
      have hmemI : (reductionSet (ofSC φ) code (cubeSystem k (Fin ℓ → Bool)) σ).map F.toEmbedding ∈
          (maxCoverInst (ofSC φ) code).sets := by
        simp only [maxCoverInst, List.mem_ofFn]
        exact ⟨Fintype.equivFin _ σ, by simp [F]⟩
      have heq := P_ASM.map_filter_eq e0 F
        (fun i => memRaw φ.toCNF (codeOf tab) (cubeTable k ℓ)
          ((rawPts φ.toCNF ℓ (k ^ 2 ^ ℓ)).get i) s = true) _
        (fun i => by rw [he0 i]; exact hσ (e0 i))
      exact heq ▸ hmemI
  · intro S hS
    right
    simp only [maxCoverInst, List.mem_ofFn] at hS
    obtain ⟨i, rfl⟩ := hS
    obtain ⟨s, hs, hσ⟩ := sets_typed_to_raw_pf φ k ℓ code tab htab
      ((Fintype.equivFin (SetIdx (ofSC φ) code)).symm i)
    refine List.mem_map.mpr ⟨s, hs, ?_⟩
    exact (P_ASM.map_symm_eq e0 F
        (fun i => memRaw φ.toCNF (codeOf tab) (cubeTable k ℓ)
          ((rawPts φ.toCNF ℓ (k ^ 2 ^ ℓ)).get i) s = true) _
        (fun i => by rw [he0 i]; exact hσ (e0 i))).symm

open SetCoverThreshold.MaxCover SetCoverThreshold.MaxCover.MCT in
theorem solution (φ : SetCoverThreshold.SetCover.Formula5) (k ℓ : ℕ)
    (code : Fin k → Fin ℓ → Bool) (tab : List (List Bool))
    (htab : ∀ (i : Fin k) (j : Fin ℓ), code i j = codeOf tab i j) :
    (mcRaw φ.toCNF ℓ k tab).n = (maxCoverInst (ofSC φ) code).n ∧
      opt (mcRaw φ.toCNF ℓ k tab) = opt (maxCoverInst (ofSC φ) code) :=
  SetCoverThreshold.MaxCover.MCT.mcRaw_iso_pf φ k ℓ code tab htab
